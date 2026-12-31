namespace Fuaran.Core

// The codec envelope and the scalar set as a table (Phase 514, DECISIONS.md D178): the refusal every
// columnar reader and builder returns, the per-type rows, the two dispatches that hand one over, and the
// one fill. Divided from `Column.fs` at its module boundary (DECISIONS.md D141) when a new scalar type took
// that file past the source-length ceiling; `Column` reads every row through `TypeOps`.

/// THE CODEC ENVELOPE — the closed set of refusals of the columnar codec, of `Table.validate` and of
/// `Column.ofCells`, the substrate's recoverable error discipline (GP4/GP5): every failure *names
/// what went wrong* and, where a closed set is expected, *enumerates the alternatives*. Its size is
/// stated nowhere but in this type: a new case is a breaking-source change for every exhaustive
/// match (FS0025), and is classed as one in STABILITY.md.
type ColumnError =
    /// The input was not valid JSON at all — the parser's structured failure (`Json.read`'s
    /// `Malformed`, and its nesting cap as kind `MaxDepthExceeded`): its classified kind, its message
    /// and its position (Phase 299; it carried the string form, already prefixed, before).
    | NotJson of error: JsonError
    /// A required field was absent from an object (`schema` / `values` / `validity` / `name` / `type`).
    | MissingField of field: string
    /// A value had the wrong JSON shape for its position (expected object/array/string where another
    /// kind appeared), or a cell's TEXT is not its type's canonical form — decimal text, or an
    /// ISO-8601 date or timestamp (`DecimalText`, `TemporalText`).
    | MalformedShape of detail: string
    /// A `type` tag was not one of the fixed scalar set; `expected` lists the valid types, in
    /// `ColumnType.all`'s order (`ColumnType` since Phase 391; their tags before `0.37.0`).
    | UnknownType of got: string * expected: ColumnType list
    /// A present cell's type does not widen into its column's declared type — its JSON kind on
    /// decode, its `Cell` case in `Column.ofCells` (Phase 417; `Table.validate` until then, which
    /// now cannot meet one) — or a column's `Type` disagrees with its schema entry. `expected` is the
    /// declared type (`ColumnType` since Phase 391; its tag before `0.37.0`); `got` is what was found
    /// — a JSON value's kind on decode, a `Cell`'s or a column's type tag otherwise.
    | TypeMismatch of column: string * expected: ColumnType * got: string
    /// A column's `values` and `validity` arrays had different lengths (they must co-index) — on the
    /// wire, or in a `ColumnData` built by hand (Phase 417).
    | LengthMismatch of column: string * values: int * validity: int
    /// A present `Float` cell was non-finite (`NaN` / `Infinity` / `-Infinity`); the Fuaran wire has no
    /// non-finite float (the same posture as the tree wire's `Json.tryRender`, Phase 12) — `encode`
    /// would otherwise emit the JSON *string* `"NaN"`, which fails to decode back to a `FloatType` cell.
    | NonFiniteFloat of column: string * value: string
    /// The `Table` was structurally malformed (a duplicate schema or column name, or a schema/column
    /// name disagreement) — `Table.validate` names the fault.
    | Malformed of detail: string
    /// The table's columns are not one length (Phase 299): `column` has `got` rows where the first
    /// column has `expected`. Distinct from `LengthMismatch`, which is ONE column's `values` and
    /// `validity` arrays disagreeing on the wire.
    | RaggedColumns of column: string * expected: int * got: int

/// The storage of a type held across vectors while `TypeOps.fill` writes it (Phase 608): the
/// element of a row stored where the type keeps it, and the storage over the filled rows.
[<AbstractClass>]
type internal RowStorage<'T>() =
    /// Store the element of row `i`.
    abstract Set: i: int * value: 'T -> unit
    /// The storage over the rows set, under `validity`.
    abstract Build: validity: Validity -> ColumnData

/// How a column type's storage is allocated and built by the fill (Phase 608).
[<NoComparison; NoEquality>]
type internal RowStore<'T> =
    /// One vector: storage for `n` rows holding the type's zero, allocated at the row's own element
    /// type (so a Fable build keeps its typed array), and the storage over the filled array and its
    /// validity.
    | OneVector of alloc: (int -> 'T[]) * build: ('T[] -> Validity -> ColumnData)
    /// Storage across vectors for `n` rows, written row by row: the timestamp's two, so its pairs are
    /// stored straight into them and no array of pairs is built and copied out.
    | Split of (int -> RowStorage<'T>)

/// THE SCALAR SET AS A TABLE (Phase 514, DECISIONS.md D178): what one column type does with one
/// value, as one row per type — the storage element it holds, how a cell becomes one and one
/// becomes a cell, how a JSON value is read into one and written from one, the slot an absent row
/// carries, and the refusal of a value the canonical form cannot carry. The walks every type
/// shares — `Column.ofCells` and decode filling the storage, `ColumnCodec` writing it,
/// `Table.validate` scanning it, and the one-cell reader and writer — are written ONCE over a row,
/// so a new scalar type is one row here and one arm in each of the two dispatches below.
///
/// The row holds SCALAR functions only, never an element loop (DECISIONS.md D145.5): the loops a
/// row is handed to are the few per-column walks named above, and the aggregate loops are not rows
/// at all — they keep their monomorphic typed arms, as does `Column.cell`, the per-row read. A
/// timestamp row's element is the PAIR its two vectors hold at one row (the floor epoch second and
/// the fraction at the row's unit), a struct so a .NET walk allocates nothing per row; it is the one
/// row whose storage is not a single vector, so its storage and its view are written as its own.
[<NoComparison; NoEquality>]
type internal TypeOps<'T> =
    {
        /// The storage the fill writes the rows into.
        Store: RowStore<'T>
        /// A cell as the element a column of the type holds (`ValueNone` for `Null`), widened as
        /// `ColumnType.widens` allows; a cell of another type is the `TypeMismatch` naming it, and a
        /// date or timestamp whose text is not canonical the `MalformedShape` naming the form. The
        /// string is the column's name.
        OfCell: string -> Cell -> Result<'T voption, ColumnError>
        /// One PRESENT JSON value as an element, or the refusal naming the column.
        ReadJson: string -> JVal -> Result<'T, ColumnError>
        /// The JSON value a present element is written as.
        WriteJson: 'T -> JVal
        /// The value an absent row's slot carries in the `values` array: a wire placeholder of the
        /// column's JSON kind, never a cell (Phase 299) — a reader skips a masked slot without
        /// decoding it, so the `""` a date or timestamp column carries is never read as one.
        AbsentSlot: JVal
        /// The cell an element is read back as.
        ToCell: 'T -> Cell
        /// For a type with elements the codec cannot carry: the test a present element passes when
        /// it can, and the refusal naming one that fails it, for the named column at a row. `None`
        /// for a type whose every element is carriable. The test is the one call a scan makes per
        /// row; the refusal is built only for a row that fails it.
        Uncarriable: (('T -> bool) * (string -> int -> 'T -> ColumnError)) option
    }

/// A computation over the row of a type whose element type the caller cannot name (F# has no
/// existential type): `TypeOps.ofType` hands it the row.
type internal TypeOpsUser<'R> =
    /// Run over the row.
    abstract Use<'T> : TypeOps<'T> -> 'R

/// A computation over a column's storage: `TypeOps.ofData` hands it the row of the storage's type
/// and the element at each row.
type internal ColumnDataUser<'R> =
    /// Run over the row and the element reader.
    abstract Use<'T> : TypeOps<'T> * (int -> 'T) -> 'R

/// The rows of the scalar set, the two dispatches that hand one over, and the one fill.
module internal TypeOps =

    /// The refusal of a cell outside the type `ty`, as the `TypeMismatch` naming the cell's type;
    /// `Null` is the absent row.
    let private outside (name: string) (ty: ColumnType) (c: Cell) : Result<'T voption, ColumnError> =
        match Cell.typeOf c with
        | Some t -> Error(TypeMismatch(name, ty, ColumnType.tag t))
        | None -> Ok ValueNone

    /// The refusal of a `Date` cell whose text is not canonical (Phase 422: the integer storage
    /// cannot hold it) — the `MalformedShape` `Table.validate` named for it before.
    let private notCanonicalDate (name: string) : ColumnError =
        MalformedShape(
            name
            + ": a date cell must carry a canonical ISO-8601 date, YYYY-MM-DD, naming a day that exists"
        )

    /// As `notCanonicalDate`, for an instant.
    let private notCanonicalInstant (name: string) : ColumnError =
        MalformedShape(
            name
            + ": a timestamp cell must carry a canonical ISO-8601 UTC timestamp, YYYY-MM-DDThh:mm:ssZ or YYYY-MM-DDThh:mm:ss.FZ with one to nine fraction digits and no trailing zero, naming an instant that exists"
        )

    /// What a timestamp column at `unit` holds, as the sentence both of its range refusals open
    /// with — `Column.ofTimestamps`'s raise and `Table.validate`'s refusal (Phase 431, D145.6).
    let timestampRange (name: string) (unit: TimeUnit) : string =
        name
        + ": a "
        + ColumnType.tag (TimestampType unit)
        + " column holds whole epoch seconds from 0000-01-01T00:00:00Z to 9999-12-31T23:59:59Z and a fraction in [0, "
        + string (TimeUnit.scale unit)
        + "); "

    /// The fraction vector a timestamp column at `unit` keeps for `fraction`: `None` for a seconds
    /// column and wherever no PRESENT row has a fraction (Phase 422's normal form), else the vector.
    let normalFraction (unit: TimeUnit) (fraction: int[]) (validity: Validity) : Vector<int> option =
        let mutable any = false
        let mutable i = 0

        while not any && i < fraction.Length do
            if fraction[i] <> 0 && Validity.isPresent i validity then
                any <- true

            i <- i + 1

        match unit with
        | TimeUnit.Seconds -> None
        | _ when not any -> None
        | _ -> Some(Vector.adopt fraction)

    // ---- reading one JSON value: each row's `ReadJson` (Phase 417; `ColumnCodec`'s seven private
    // readers until Phase 514) ----
    // Each reads one present value as an element of its column type's storage, or refuses it: a
    // float column accepts an integer JSON token (lossless widening); a timestamp column accepts an
    // epoch number (`epochInstant`); every other type requires its exact JSON kind, as a
    // `TypeMismatch` naming the kind found.
    //
    // A decimal column (`0.33.0`) reads a STRING of decimal text and canonicalises it, so `12.50`
    // decodes to `Decimal "12.5"`; it reads an integer token, which is exact — whichever
    // constructor the parser chose for it (Phase 299): a token past int32 arrives as a whole-valued
    // `JFloat`, and within the int53 guard its value IS its digits, so `3000000000` decodes as `12`
    // always did. It REFUSES a fractional number token, and a whole-valued one past 2^53, as a
    // `TypeMismatch`: that value has been through a float by the time it arrives here, and a type
    // whose purpose is exactness cannot accept a value it cannot vouch for. An emitter writes a
    // decimal as a string.
    //
    // A date or timestamp column (Phase 299) reads only its canonical ISO-8601 text
    // (`TemporalText`), and an epoch number only where the instant it names falls in the years the
    // canonical form spells (`0000`–`9999`); anything else is a `MalformedShape`. Since Phase 422 it
    // reads them into integers: a date's day count, an instant's epoch second and its fraction at the
    // column's unit. An instant whose fraction is finer than the unit is a `MalformedShape` naming the
    // coarsest unit that holds it — text the column cannot read, as the corpus has pinned since Phase
    // 299 (`timestamp-fractional-second`). An epoch number is exact in every unit: the parser refuses
    // an integer token past 2^53 before any column reads it, and one at or past 9e15 is a `TypeMismatch`.

    /// The largest magnitude a whole-valued float token carries exactly: 2^53, the parser's int53
    /// guard. A decimal column reads a whole-valued `JFloat` up to it and no further.
    let private int53Max = 9007199254740992.0

    /// A present value of the wrong JSON kind for the column `colName` of type `ty`.
    let private mismatch (colName: string) (ty: ColumnType) (v: JVal) : Result<'T, ColumnError> =
        Error(TypeMismatch(colName, ty, JVal.kindName v))

    /// A present value of the right kind whose text or number the column cannot hold.
    let private notCanonical (colName: string) (what: string) : Result<'T, ColumnError> =
        Error(MalformedShape(colName + ": " + what))

    /// The refusal of a date or timestamp text that is not canonical, naming the form.
    let private notCanonicalText (colName: string) (ty: ColumnType) (form: string) : Result<'T, ColumnError> =
        notCanonical
            colName
            ("a "
             + ColumnType.tag ty
             + " value must be canonical ISO-8601 text, "
             + form
             + ", naming a moment that exists")

    /// An epoch number as the instant it names in a column at `unit` (DECISIONS.md D143.5), as its
    /// epoch second and its fraction scaled to the unit. A `timestamp` (seconds) column keeps Phase 94's
    /// reading — models emit epoch instants against their own correct `"timestamp"` schema; unit by
    /// magnitude: ≥ 1e11 ⇒ milliseconds, truncated to the second, else seconds (epoch-seconds stay below
    /// 1e11 until year 5138). A sub-second column reads the number IN ITS OWN UNIT, with no magnitude
    /// guess. Refused where the instant falls outside the years the canonical form spells (Phase 299).
    let private epochInstant (colName: string) (unit: TimeUnit) (i: int64) : Result<struct (float * int), ColumnError> =
        let second, fraction =
            match unit with
            | TimeUnit.Seconds -> (if abs i >= 100_000_000_000L then i / 1000L else i), 0L
            | _ ->
                let scale = int64 (TimeUnit.scale unit)
                let s = (if i < 0L then i - scale + 1L else i) / scale
                s, i - s * scale

        if TemporalText.isInstantInRange unit (float second) (int fraction) then
            Ok(struct (float second, int fraction))
        else
            notCanonical
                colName
                ("the epoch "
                 + string i
                 + " names an instant outside the years 0000-9999 the canonical timestamp spells")

    // ---- the rows ----

    let private ints: TypeOps<int> =
        { Store = OneVector(Array.zeroCreate, (fun xs v -> Ints(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Int i -> Ok(ValueSome i)
                | other -> outside name IntType other
          ReadJson =
            fun name v ->
                match v with
                | JInt i -> Ok i
                | _ -> mismatch name IntType v
          WriteJson = JInt
          AbsentSlot = JInt 0
          ToCell = Int
          Uncarriable = None }

    let private floats: TypeOps<float> =
        { Store = OneVector(Array.zeroCreate, (fun xs v -> Floats(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Float f -> Ok(ValueSome f)
                | Int i -> Ok(ValueSome(float i))
                | other -> outside name FloatType other
          ReadJson =
            fun name v ->
                match v with
                | JFloat f -> Ok f
                | JInt i -> Ok(float i)
                | _ -> mismatch name FloatType v
          WriteJson = JFloat
          AbsentSlot = JFloat 0.0
          ToCell = Float
          // The wire has no non-finite float. The test admits exactly the floats `JVal.nonFiniteToken`
          // names no token for, so the refusal always has one.
          Uncarriable =
            Some(
                (fun f -> not (System.Double.IsNaN f || System.Double.IsInfinity f)),
                fun name _ f -> NonFiniteFloat(name, JVal.nonFiniteToken f |> Option.defaultValue (string f))
            ) }

    let private bools: TypeOps<bool> =
        { Store = OneVector(Array.zeroCreate, (fun xs v -> Bools(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Bool b -> Ok(ValueSome b)
                | other -> outside name BoolType other
          ReadJson =
            fun name v ->
                match v with
                | JBool b -> Ok b
                | _ -> mismatch name BoolType v
          WriteJson = JBool
          AbsentSlot = JBool false
          ToCell = Bool
          Uncarriable = None }

    let private strs: TypeOps<string> =
        { Store = OneVector((fun n -> Array.create n ""), (fun xs v -> Strs(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Str s -> Ok(ValueSome s)
                | other -> outside name StringType other
          ReadJson =
            fun name v ->
                match v with
                | JStr s -> Ok s
                | _ -> mismatch name StringType v
          WriteJson = JStr
          AbsentSlot = JStr ""
          ToCell = Str
          Uncarriable = None }

    let private dates: TypeOps<int> =
        { Store = OneVector(Array.zeroCreate, (fun xs v -> Dates(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Date s ->
                    match TemporalText.tryDays s with
                    | Some d -> Ok(ValueSome d)
                    | None -> Error(notCanonicalDate name)
                | other -> outside name DateType other
          ReadJson =
            fun name v ->
                match v with
                | JStr s ->
                    match TemporalText.tryDays s with
                    | Some d -> Ok d
                    | None -> notCanonicalText name DateType "YYYY-MM-DD"
                | _ -> mismatch name DateType v
          WriteJson = fun d -> JStr(TemporalText.dateText d)
          AbsentSlot = JStr ""
          ToCell = fun d -> Date(TemporalText.dateText d)
          Uncarriable =
            Some(
                TemporalText.isDayInRange,
                fun name _ d ->
                    MalformedShape(
                        name
                        + ": a date column holds days since 1970-01-01 from "
                        + string TemporalText.MinDay
                        + " (0000-01-01) to "
                        + string TemporalText.MaxDay
                        + " (9999-12-31); "
                        + string d
                        + " names no day the canonical form spells"
                    )
            ) }

    let private timestamps (unit: TimeUnit) : TypeOps<struct (float * int)> =
        let ty = TimestampType unit

        { Store =
            Split(fun n ->
                let seconds = Array.zeroCreate<float> n
                let fraction = Array.zeroCreate<int> n

                { new RowStorage<struct (float * int)>() with
                    member _.Set(i, struct (second, f)) =
                        seconds[i] <- second
                        fraction[i] <- f

                    member _.Build v =
                        Timestamps(unit, Vector.adopt seconds, normalFraction unit fraction v, v) })
          OfCell =
            fun name c ->
                match c with
                | Timestamp s when not (TemporalText.isCanonicalTimestamp s) -> Error(notCanonicalInstant name)
                | Timestamp s ->
                    match TemporalText.tryInstant unit s with
                    | Some(second, fraction) -> Ok(ValueSome(struct (second, fraction)))
                    // An instant finer than the unit: the `TypeMismatch` naming the coarsest unit
                    // that holds it, which does not widen into this one.
                    | None -> outside name ty c
                | other -> outside name ty other
          ReadJson =
            fun name v ->
                match v with
                | JStr s ->
                    match TemporalText.tryInstant unit s with
                    | Some(second, fraction) -> Ok(struct (second, fraction))
                    | None when TemporalText.isCanonicalTimestamp s ->
                        notCanonical
                            name
                            ("a "
                             + ColumnType.tag ty
                             + " value's fraction is finer than the column's unit holds: "
                             + ColumnType.tag (TimestampType(TemporalText.unitOf s))
                             + " or finer is needed")
                    | None -> notCanonicalText name ty "YYYY-MM-DDThh:mm:ssZ or YYYY-MM-DDThh:mm:ss.FZ"
                // Epoch-seconds fit Int32 (so arrive as JInt); epoch-milliseconds overflow the
                // parser's Int32 path and arrive as a whole-valued JFloat.
                | JInt i -> epochInstant name unit (int64 i)
                | JFloat f when f = floor f && abs f < 9e15 -> epochInstant name unit (int64 f)
                | _ -> mismatch name ty v
          WriteJson = fun (struct (second, fraction)) -> JStr(TemporalText.instantText unit second fraction)
          AbsentSlot = JStr ""
          ToCell = fun (struct (second, fraction)) -> Timestamp(TemporalText.instantText unit second fraction)
          Uncarriable =
            Some(
                (fun (struct (second, fraction)) -> TemporalText.isInstantInRange unit second fraction),
                fun name i _ ->
                    MalformedShape(
                        timestampRange name unit
                        + "row "
                        + string i
                        + " holds an instant the canonical form cannot spell"
                    )
            ) }

    /// The refusal of a decimal value: `form`, the canonical form it does not have, or the digit limit it is
    /// past (Phase 827) — then the text is counted and not repeated, for it can be of any length.
    let private notDecimal (form: string) (text: string) : string =
        if DecimalText.isPastDigitLimit text then
            "a decimal value holds at most " + string DecimalText.maxDigits + " digits"
        else
            form

    let private decimals: TypeOps<string> =
        { Store = OneVector((fun n -> Array.create n DecimalText.zero), (fun xs v -> Decimals(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Decimal s -> Ok(ValueSome s)
                | Int i -> Ok(ValueSome(string i))
                | Int64 i -> Ok(ValueSome(string i))
                | other -> outside name DecimalType other
          ReadJson =
            fun name v ->
                match v with
                | JInt i -> Ok(string i)
                | JFloat f when f = floor f && abs f <= int53Max -> Ok(string (int64 f))
                | JStr s ->
                    match DecimalText.tryCanonical s with
                    | Some canonical -> Ok canonical
                    | None ->
                        notCanonical
                            name
                            (notDecimal
                                "a decimal value must be decimal text — an optional '-', digits, and an optional '.' followed by digits, with no exponent, sign '+', separator or white space"
                                s)
                | _ -> mismatch name DecimalType v
          WriteJson = JStr
          AbsentSlot = JStr DecimalText.zero
          ToCell = Decimal
          Uncarriable =
            Some(
                DecimalText.isCanonical,
                fun name _ text ->
                    MalformedShape(
                        name
                        + ": "
                        + notDecimal
                            "a decimal cell must carry canonical decimal text — an optional '-', integer digits with no leading zero, and a '.' with fraction digits only where the fraction is non-zero, with no trailing zero (build the cell with Cell.decimal)"
                            text
                    )
            ) }

    /// The `int64` row (Phase 893): a value is a JSON STRING of its canonical digits (`Int64Text`) and
    /// nothing else — a JSON number of any kind is the `TypeMismatch` naming its kind, never read, for
    /// one spelling per value and because a number read by a JavaScript host has already been through
    /// a double. A string that is not the canonical shape, and a shaped one outside the range, are each
    /// the `MalformedShape` naming what it must be. Every `int64` is carriable, so the row has no scan.
    let private int64s: TypeOps<int64> =
        { Store = OneVector(Array.zeroCreate, (fun xs v -> Int64s(Vector.adopt xs, v)))
          OfCell =
            fun name c ->
                match c with
                | Int64 i -> Ok(ValueSome i)
                | Int i -> Ok(ValueSome(int64 i))
                | other -> outside name Int64Type other
          ReadJson =
            fun name v ->
                match v with
                | JStr s ->
                    match Int64Text.tryParse s with
                    | Some i -> Ok i
                    | None when Int64Text.isShaped s ->
                        notCanonical
                            name
                            ("an int64 value must lie in [-9223372036854775808, 9223372036854775807]; "
                             + s
                             + " is outside it")
                    | None ->
                        notCanonical
                            name
                            "an int64 value must be the canonical decimal text of a signed 64-bit integer, as a JSON string — an optional '-', digits with no leading zero, and no '-0'; no '+', point, exponent, separator or white space"
                | _ -> mismatch name Int64Type v
          WriteJson = fun i -> JStr(string i)
          AbsentSlot = JStr "0"
          ToCell = Int64
          Uncarriable = None }

    // ---- the two dispatches: the only matches over the scalar set a shared walk needs ----

    /// Run `u` over the row of the type `t`.
    let ofType (t: ColumnType) (u: TypeOpsUser<'R>) : 'R =
        match t with
        | IntType -> u.Use ints
        | FloatType -> u.Use floats
        | BoolType -> u.Use bools
        | StringType -> u.Use strs
        | DateType -> u.Use dates
        | TimestampType unit -> u.Use(timestamps unit)
        | DecimalType -> u.Use decimals
        | Int64Type -> u.Use int64s

    /// Run `u` over the row of the storage's type and the element at each row of it (a row past the
    /// end is the vector's range error, as an indexed read always was).
    let ofData (d: ColumnData) (u: ColumnDataUser<'R>) : 'R =
        match d with
        | Ints(xs, _) -> u.Use(ints, (fun i -> xs[i]))
        | Floats(xs, _) -> u.Use(floats, (fun i -> xs[i]))
        | Bools(xs, _) -> u.Use(bools, (fun i -> xs[i]))
        | Strs(xs, _) -> u.Use(strs, (fun i -> xs[i]))
        | Dates(xs, _) -> u.Use(dates, (fun i -> xs[i]))
        | Timestamps(unit, xs, f, _) -> u.Use(timestamps unit, (fun i -> struct (xs[i], ColumnStorage.fractionAt f i)))
        | Decimals(xs, _) -> u.Use(decimals, (fun i -> xs[i]))
        | Int64s(xs, _) -> u.Use(int64s, (fun i -> xs[i]))

    /// The walk of the fill: row `i` of `source` read by `read i` and, when present, stored by
    /// `set i`, and the rows' validity. The mask is allocated at the first absent row, with the rows
    /// before it present (Phase 608), so a column with no absent row allocates none and is `AllValid`.
    let inline walk
        (n: int)
        (source: 'S list)
        ([<InlineIfLambda>] read: int -> 'S -> Result<'T voption, ColumnError>)
        ([<InlineIfLambda>] set: int -> 'T -> unit)
        : Result<Validity, ColumnError> =
        let mutable mask = Array.empty<bool>
        let mutable masked = false
        let mutable fault = None
        let mutable i = 0
        let mutable rest = source

        while fault.IsNone && not rest.IsEmpty do
            match read i rest.Head with
            | Ok(ValueSome v) ->
                set i v

                if masked then
                    mask[i] <- true
            | Ok ValueNone ->
                if not masked then
                    mask <- Array.zeroCreate n
                    Array.fill mask 0 i true
                    masked <- true
            | Error e -> fault <- Some e

            i <- i + 1
            rest <- rest.Tail

        match fault with
        | Some e -> Error e
        | None -> Ok(if masked then Mask(Vector.adopt mask) else AllValid)

    /// THE FILL — the typed storage of the rows of `source`, row `i` read by `read i` in row order
    /// (an element, `ValueNone` for an absent row, or the refusal that stops the walk): the type's
    /// zero at every absent row, and `AllValid` where no row is absent (Phase 420). `Column.ofCells`
    /// and the codec's decode are this one walk, over a cell list and over the `values` array beside
    /// its `validity`; until Phase 514 each was a walk of its own with a seven-arm match beside it.
    let inline fill
        (ops: TypeOps<'T>)
        (source: 'S list)
        ([<InlineIfLambda>] read: int -> 'S -> Result<'T voption, ColumnError>)
        : Result<ColumnData, ColumnError> =
        let n = List.length source

        match ops.Store with
        | OneVector(alloc, build) ->
            let out = alloc n

            match walk n source read (fun i v -> out[i] <- v) with
            | Ok validity -> Ok(build out validity)
            | Error e -> Error e
        | Split storage ->
            let out = storage n

            match walk n source read (fun i v -> out.Set(i, v)) with
            | Ok validity -> Ok(out.Build validity)
            | Error e -> Error e
