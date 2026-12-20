namespace Fuaran.Core

/// A data source: embedded columns, or a host-resolved named `Ref` (spec §1 — the
/// `Binding.Query` by-reference precedent). The evaluator resolves a `Ref` through a caller
/// supplied resolver; the wire carries the name, never the rows — and no schema: the encoder
/// writes the empty `"schema":[]` a reader of the embedded form expects, and the decoder reads a
/// `ref` source with or without one and keeps none (Phase 299 dropped the rule that a `ref` had to
/// carry a schema the decoder then discarded).
type DataSource =
    /// The rows travel inline. `ColumnCodec.tryEncode` validates the table first; `encode` assumes
    /// it is valid.
    | Embedded of Table
    /// A name the host resolves to rows; the codec carries it uninterpreted and always encodes it.
    | Ref of string

/// The canonical wire codec for the columnar strand. Column-oriented (a `values` array + a
/// `validity` mask per column, the Arrow layout), reusing the `Fuaran.Core.Wire` canonical rules
/// so numeric columns are byte-identical across hosts. Decode is `Result`-typed with the codec
/// envelope (`ColumnError`), over the `Wire.Decode` combinators. Fable-clean (only `Json` / `Canon` /
/// `Decode`).
module ColumnCodec =

    // ---- encode (Fable-clean `JVal` construction → `Canonical.write Rendering.CrossHost`) ----

    /// One column's `values` and `validity` arrays, walked off the typed storage (Phase 417): the
    /// element at a present row as its JSON value, the absent slot at an absent one — never what
    /// the vector happens to hold there — so the bytes are those the `Cell list` column wrote. A
    /// widened cell was normalised at construction, so a float column writes floats and a decimal
    /// column its texts, as the cell encoder wrote them before. An `AllValid` column (Phase 420)
    /// holds no mask and writes its all-true validity array directly, without materialising one.
    /// What a value and an absent slot are written as is the type's row (`TypeOps`, Phase 514).
    let private columnJson (c: Column) : JVal =
        let n = Column.length c
        let rows = Column.validity c
        let present (i: int) = Validity.isPresent i rows

        let values =
            TypeOps.ofData
                c.Data
                { new ColumnDataUser<JVal list> with
                    member _.Use(ops, get) =
                        List.init n (fun i -> if present i then ops.WriteJson(get i) else ops.AbsentSlot) }

        let validity = List.init n (fun i -> JBool(present i))
        JObj [ "values", JArr values; "validity", JArr validity ]

    /// One schema entry as the wire carries it (Phase 427): `name` and `type` always, then the
    /// metadata members a field states and no other — `unit` (the unit's canonical text), `label`,
    /// `description`, and `ext` (an object of the extension members, each a string) — so a field
    /// with no metadata writes exactly the `{name, type}` entry it wrote before this phase, and
    /// every existing column's bytes stand. Shared with the schema-delta codec, whose `added` and
    /// `removed` entries are these.
    let fieldJson (f: Field) : JVal =
        let stated (name: string) (v: string option) =
            match v with
            | Some s -> [ name, JStr s ]
            | None -> []

        JObj(
            [ "name", JStr f.Name; "type", JStr(ColumnType.tag f.Type) ]
            @ stated "unit" (f.Unit |> Option.map Unit.render)
            @ stated "label" f.Label
            @ stated "description" f.Description
            @ (if f.Ext.IsEmpty then
                   []
               else
                   [ "ext", JObj(f.Ext |> Map.toList |> List.map (fun (k, v) -> k, JStr v)) ])
        )

    let private schemaJson (schema: Schema) : JVal = schema |> List.map fieldJson |> JArr

#if !FABLE_COMPILER
    let private writeFixedDigits (buf: char[]) (at: int) (width: int) (n: int) : unit =
        let mutable v = n
        let mutable k = width - 1

        while k >= 0 do
            buf[at + k] <- char (48 + (v % 10))
            v <- v / 10
            k <- k - 1

    let private appendInt32 (sb: System.Text.StringBuilder) (buf: char[]) (x: int) : unit =
        if x = 0 then
            sb.Append('0') |> ignore
        else
            let neg = x < 0
            let mutable u = if neg then uint32 (-(int64 x)) else uint32 x
            let mutable p = 32

            while u > 0u do
                p <- p - 1
                buf[p] <- char (48u + (u % 10u))
                u <- u / 10u

            if neg then
                p <- p - 1
                buf[p] <- '-'

            sb.Append(buf, p, 32 - p) |> ignore

    let private appendQuotedInt64 (sb: System.Text.StringBuilder) (buf: char[]) (x: int64) : unit =
        if x = 0L then
            sb.Append("\"0\"") |> ignore
        else
            let neg = x < 0L

            let mutable u =
                if x = System.Int64.MinValue then 9223372036854775808UL
                elif neg then uint64 (-x)
                else uint64 x

            buf[31] <- '"'
            let mutable p = 31

            while u > 0UL do
                p <- p - 1
                buf[p] <- char (48UL + (u % 10UL))
                u <- u / 10UL

            if neg then
                p <- p - 1
                buf[p] <- '-'

            p <- p - 1
            buf[p] <- '"'
            sb.Append(buf, p, 32 - p) |> ignore

    let private appendQuotedDate (sb: System.Text.StringBuilder) (buf: char[]) (days: int) : unit =
        if TemporalText.isDayInRange days then
            buf[0] <- '"'
            writeFixedDigits buf 1 4 (TemporalText.yearOfDays days)
            buf[5] <- '-'
            writeFixedDigits buf 6 2 (TemporalText.monthOfDays days)
            buf[8] <- '-'
            writeFixedDigits buf 9 2 (TemporalText.dayOfDays days)
            buf[11] <- '"'
            sb.Append(buf, 0, 12) |> ignore
        else
            sb.Append('"') |> ignore
            Json.escapeInto sb (TemporalText.dateText days)
            sb.Append('"') |> ignore

    let private appendQuotedInstant
        (sb: System.Text.StringBuilder)
        (buf: char[])
        (unit: TimeUnit)
        (second: float)
        (fraction: int)
        : unit =
        if not (System.Double.IsNaN second || System.Double.IsInfinity second) then
            let day = floor (second / 86400.0)
            let sod = int (second - day * 86400.0)
            let days = int day

            if
                TemporalText.isDayInRange days
                && sod >= 0
                && sod < 86400
                && fraction >= 0
                && fraction < TimeUnit.scale unit
            then
                let mutable digits = 0
                let mutable f = fraction

                if fraction <> 0 then
                    digits <- TimeUnit.digits unit

                    while f % 10 = 0 do
                        f <- f / 10
                        digits <- digits - 1

                buf[0] <- '"'
                writeFixedDigits buf 1 4 (TemporalText.yearOfDays days)
                buf[5] <- '-'
                writeFixedDigits buf 6 2 (TemporalText.monthOfDays days)
                buf[8] <- '-'
                writeFixedDigits buf 9 2 (TemporalText.dayOfDays days)
                buf[11] <- 'T'
                writeFixedDigits buf 12 2 (sod / 3600)
                buf[14] <- ':'
                writeFixedDigits buf 15 2 (sod % 3600 / 60)
                buf[17] <- ':'
                writeFixedDigits buf 18 2 (sod % 60)

                let totalLen =
                    if digits > 0 then
                        buf[20] <- '.'
                        writeFixedDigits buf 21 digits f
                        buf[21 + digits] <- 'Z'
                        buf[22 + digits] <- '"'
                        23 + digits
                    else
                        buf[20] <- 'Z'
                        buf[21] <- '"'
                        22

                sb.Append(buf, 0, totalLen) |> ignore
            else
                sb.Append('"') |> ignore
                Json.escapeInto sb (TemporalText.instantText unit second fraction)
                sb.Append('"') |> ignore
        else
            sb.Append('"') |> ignore
            Json.escapeInto sb (TemporalText.instantText unit second fraction)
            sb.Append('"') |> ignore
#endif

    let private appendQuotedString (sb: System.Text.StringBuilder) (s: string) : unit =
        sb.Append('"') |> ignore
        Json.escapeInto sb s
        sb.Append('"') |> ignore

    let private appendColumnStream
        (sb: System.Text.StringBuilder)
#if !FABLE_COMPILER
        (numBuf: char[])
#endif
        (c: Column)
        : unit =
        let n = Column.length c
        let validity = Column.validity c
        let rows = ColumnStorage.presentRows n validity
        let limit = rows.Count

        let inline isPresent (i: int) : bool = i < limit && ColumnStorage.isSet rows i

        sb.Append("{\"validity\":[") |> ignore

        match validity with
        | AllValid ->
            if n > 0 then
                sb.Append("true") |> ignore
                let mutable i = 1

                while i < n do
                    sb.Append(",true") |> ignore
                    i <- i + 1
        | Mask _ ->
            if n > 0 then
                sb.Append(if isPresent 0 then "true" else "false") |> ignore
                let mutable i = 1

                while i < n do
                    sb.Append(if isPresent i then ",true" else ",false") |> ignore
                    i <- i + 1

        sb.Append("],\"values\":[") |> ignore

        match c.Data with
        | Ints(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    sb.Append(string (PackedBools.raw ax (ox + i))) |> ignore
#else
                    appendInt32 sb numBuf ax[ox + i]
#endif
                else
                    sb.Append('0') |> ignore

                i <- i + 1
        | Floats(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    sb.Append(FloatLayout.canonical (PackedBools.raw ax (ox + i))) |> ignore
#else
                    sb.Append(FloatLayout.canonical ax[ox + i]) |> ignore
#endif
                else
                    sb.Append('0') |> ignore

                i <- i + 1
        | Bools(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
#if FABLE_COMPILER
            let packed = xs.Packed
#endif
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                let b =
                    if isPresent i then
#if FABLE_COMPILER
                        if packed then
                            PackedBools.get (box ax) (ox + i)
                        else
                            PackedBools.raw ax (ox + i)
#else
                        ax[ox + i]
#endif
                    else
                        false

                sb.Append(if b then "true" else "false") |> ignore
                i <- i + 1
        | Strs(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    appendQuotedString sb (PackedBools.raw ax (ox + i))
#else
                    appendQuotedString sb ax[ox + i]
#endif
                else
                    sb.Append("\"\"") |> ignore

                i <- i + 1
        | Dates(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    appendQuotedString sb (TemporalText.dateText (PackedBools.raw ax (ox + i)))
#else
                    appendQuotedDate sb numBuf ax[ox + i]
#endif
                else
                    sb.Append("\"\"") |> ignore

                i <- i + 1
        | Timestamps(unit, xs, fOpt, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
                    let frac = ColumnStorage.fractionAt fOpt i
#if FABLE_COMPILER
                    appendQuotedString sb (TemporalText.instantText unit (PackedBools.raw ax (ox + i)) frac)
#else
                    appendQuotedInstant sb numBuf unit ax[ox + i] frac
#endif
                else
                    sb.Append("\"\"") |> ignore

                i <- i + 1
        | Decimals(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    appendQuotedString sb (PackedBools.raw ax (ox + i))
#else
                    appendQuotedString sb ax[ox + i]
#endif
                else
                    sb.Append("\"0\"") |> ignore

                i <- i + 1
        | Int64s(xs, _) ->
            let ax = xs.Items
            let ox = xs.Offset
            let mutable i = 0

            while i < n do
                if i > 0 then
                    sb.Append(',') |> ignore

                if isPresent i then
#if FABLE_COMPILER
                    appendQuotedString sb (string (PackedBools.raw ax (ox + i)))
#else
                    appendQuotedInt64 sb numBuf ax[ox + i]
#endif
                else
                    sb.Append("\"0\"") |> ignore

                i <- i + 1

        sb.Append("]}") |> ignore

    /// Encode a `DataSource` to a `JVal` — embedded columns keyed by name (type comes from the
    /// schema, so it is not repeated), or a `ref` string beside an empty `schema`. The members are
    /// built in author order; `encode` renders them under `Canon`, which sorts keys, so the BYTES
    /// are canonical whatever the order here.
    let encodeJson (src: DataSource) : JVal =
        match src with
        | Embedded t ->
            let columns =
                t.Schema
                |> List.map (fun f ->
                    let col =
                        t.Columns
                        |> List.tryFind (fun c -> c.Name = f.Name)
                        |> Option.defaultValue (Column.ofStrs f.Name Vector.empty AllValid)

                    f.Name, columnJson col)

            JObj [ "schema", schemaJson t.Schema; "columns", JObj columns ]
        | Ref r -> JObj [ "schema", JArr []; "ref", JStr r ]

    /// The canonical wire string for a `DataSource` — rendered under the shared `$type` discipline
    /// (`Canon`): Ordinal-sorted keys + the cross-host float layout, streamed directly into a
    /// `StringBuilder` without allocating intermediate per-row `JVal` values or list cells, so a
    /// columnar payload is byte-identical across the .NET, Fable, TS and Python hosts. **Assumes a
    /// source `Table.validate` accepts** — use `tryEncode` for the guarded, total entry point on
    /// untrusted/derived data.
    let encode (src: DataSource) : string =
        match src with
        | Ref r ->
            let sb = System.Text.StringBuilder(r.Length + 24)
            sb.Append("{\"ref\":\"") |> ignore
            Json.escapeInto sb r
            sb.Append("\",\"schema\":[]}") |> ignore
            string sb
        | Embedded t ->
            let orderedColumns =
                t.Schema
                |> List.map (fun f ->
                    let col =
                        t.Columns
                        |> List.tryFind (fun c -> c.Name = f.Name)
                        |> Option.defaultValue (Column.ofStrs f.Name Vector.empty AllValid)

                    f.Name, col)
                |> List.sortWith (fun (a, _) (b, _) -> System.String.CompareOrdinal(a, b))

            let rowEst =
                match orderedColumns with
                | (_, c) :: _ -> Column.length c
                | [] -> 0

            let perCol = if rowEst > 1000000 then 16000000 else 32 + rowEst * 14
            let capEst = min 67108864 (64 + max 1 orderedColumns.Length * perCol)
            let sb = System.Text.StringBuilder(capEst)
#if !FABLE_COMPILER
            let numBuf = Array.zeroCreate<char> 32
#endif
            sb.Append("{\"columns\":{") |> ignore
            let mutable first = true

            for colName, col in orderedColumns do
                if not first then
                    sb.Append(',') |> ignore

                first <- false
                appendQuotedString sb colName
                sb.Append(':') |> ignore
#if FABLE_COMPILER
                appendColumnStream sb col
#else
                appendColumnStream sb numBuf col
#endif

            sb.Append("},\"schema\":") |> ignore
            sb.Append(Canonical.write Rendering.CrossHost (schemaJson t.Schema)) |> ignore
            sb.Append('}') |> ignore
            string sb

    /// Total, guarded encode (Phases 38 + 43 + 299): `Table.validate`, then `encode`. So over what
    /// `validate` accepts it is EXACTLY `Ok (encode src)` — a law in the suite pins it — and
    /// everything it refuses is refused by `validate`, with `validate`'s error: a structurally
    /// malformed table, a cell outside its column's type, a non-finite float, and decimal, date or
    /// timestamp text that is not canonical. A `ref` source carries no table and always encodes.
    let tryEncode (src: DataSource) : Result<string, ColumnError> =
        match src with
        | Ref _ -> Ok(encode src)
        | Embedded t -> Table.validate t |> Result.map (fun () -> encode src)

    // ---- decode (`Json.read` → the codec envelope `ColumnError`) ----

    /// THE CODEC'S PROJECTION OF A DECODE REFUSAL (Phase 519; `SchemaDeltaCodec` reads through it
    /// too): the codec reads with the `Decoder` combinators and spells their refusal in its own
    /// envelope. An absent member is `MissingField`, naming it (the last step of the refusal's
    /// path); any other refusal is `MalformedShape`, its sentence prefixed with where it was met when
    /// there is a where. A wrong JSON kind reads `expected <kind>, got <kind>`, as it did when the
    /// codec read through the string-error twin's `Fault` (deleted with it): no refusal moved.
    let internal ofDecodeError (ctx: string) (e: DecodeError) : ColumnError =
        match e.Code, List.tryLast e.Path with
        | DecodeCode.MissingField, Some(PathSegment.Key name) -> MissingField name
        | _ -> MalformedShape((if ctx = "" then "" else ctx + ": ") + e.Message)

    /// The codec's projection of a read's refusal (Phase 519): malformed text is `NotJson`, carrying
    /// the parser's classified error. The depth cap — the one breach `ReadOptions.strict` admits —
    /// keeps the spelling it had before every reader reported it as a breach: `NotJson` with kind
    /// `MaxDepthExceeded` at the container's position, in the scanner's sentence, so no column
    /// refusal moved. Another bound's breach, which a strict read never meets, is `MalformedShape`
    /// naming the limit.
    let internal ofJsonRefusal (r: JsonRefusal) : ColumnError =
        match r with
        | JsonRefusal.Malformed e -> NotJson e
        | JsonRefusal.LimitExceeded b when b.Limit = JsonLimit.Depth ->
            NotJson
                { Kind = MaxDepthExceeded
                  Position = b.Position
                  Message = "max nesting depth " + string b.Declared + " exceeded" }
        | JsonRefusal.LimitExceeded _ -> MalformedShape((DecodeError.ofJsonRefusal r).Message)

    let private getField (name: string) (el: JVal) : Result<JVal, ColumnError> =
        Decoder.field name Decoder.json el |> Result.mapError (ofDecodeError "")

    let private asArr (ctx: string) (el: JVal) : Result<JVal list, ColumnError> =
        Decoder.items el |> Result.mapError (ofDecodeError ctx)

    let private asStr (ctx: string) (el: JVal) : Result<string, ColumnError> =
        Decoder.str el |> Result.mapError (ofDecodeError ctx)

    /// The sentence a unit refusal is reported in, naming the token (or the shape fault) and its
    /// zero-based position in the text, as `Unit.parse` classifies it.
    let private unitRefusalText (r: UnitRefusal) : string =
        let at (what: string) (token: string) (position: int) =
            what + " '" + token + "' at position " + string position

        match r with
        | UnitRefusal.Empty -> "the text is empty"
        | UnitRefusal.Malformed(found, position, expected) ->
            "expected "
            + expected
            + " at position "
            + string position
            + ", found '"
            + found
            + "'"
        | UnitRefusal.UnknownAtom(token, position) -> at "unknown unit symbol" token position
        | UnitRefusal.Annotation(token, position) -> at "annotation" token position
        | UnitRefusal.ArbitraryUnit(token, position) -> at "arbitrary unit" token position
        | UnitRefusal.NonRatioUnit(token, position) -> at "non-ratio unit" token position
        | UnitRefusal.PrefixNotAllowed(token, position) -> at "prefix not allowed on" token position
        | UnitRefusal.NumericFactor(token, position) -> at "numeric factor" token position

    /// An optional string member of a schema entry: absent is `None`; present and not a string is
    /// refused naming the column and the member.
    let private optionalText (column: string) (name: string) (el: JVal) : Result<string option, ColumnError> =
        match Decoder.tryMember name el with
        | None -> Ok None
        | Some(JStr s) -> Ok(Some s)
        | Some other ->
            Error(
                MalformedShape(
                    column
                    + ": schema entry member '"
                    + name
                    + "' must be a string, got "
                    + JVal.kindName other
                )
            )

    /// A schema entry from the wire (Phase 427): `name` and `type` as before, then the metadata
    /// members when present — `unit` is parsed by `Unit.parse` and REFUSED, naming the column, when
    /// it is not a unit the kit parses (a parseable spelling is read to the unit and re-encodes as
    /// its canonical text); `label` and `description` must be strings; `ext` must be an object whose
    /// every member is a string. A member this codec does not know is read past, as a member of
    /// the source object is. The reader the schema-delta codec's entries share.
    let decodeField (el: JVal) : Result<Field, ColumnError> =
        getField "name" el
        |> Result.bind (asStr "schema.name")
        |> Result.bind (fun name ->
            getField "type" el
            |> Result.bind (asStr "schema.type")
            |> Result.bind (fun tag ->
                match ColumnType.ofTag tag with
                | Some ty -> Ok(Field.create name ty)
                | None -> Error(UnknownType(tag, ColumnType.all)))
            |> Result.bind (fun f ->
                optionalText name "unit" el
                |> Result.bind (fun unit ->
                    match unit with
                    | None -> Ok f
                    | Some text ->
                        match Unit.parse text with
                        | Ok u -> Ok(Field.withUnit u f)
                        | Error r ->
                            Error(
                                MalformedShape(
                                    name
                                    + ": unit '"
                                    + text
                                    + "' is not a unit the kit parses: "
                                    + unitRefusalText r
                                )
                            )))
            |> Result.bind (fun f ->
                optionalText name "label" el
                |> Result.map (fun label ->
                    match label with
                    | Some l -> Field.withLabel l f
                    | None -> f))
            |> Result.bind (fun f ->
                optionalText name "description" el
                |> Result.map (fun description ->
                    match description with
                    | Some d -> Field.withDescription d f
                    | None -> f))
            |> Result.bind (fun f ->
                match Decoder.tryMember "ext" el with
                | None -> Ok f
                | Some(JObj members) ->
                    let rec go (f: Field) =
                        function
                        | [] -> Ok f
                        | (k, JStr v) :: rest -> go (Field.withExt k v f) rest
                        | (k, other) :: _ ->
                            Error(
                                MalformedShape(
                                    name
                                    + ": schema entry extension member '"
                                    + k
                                    + "' must be a string, got "
                                    + JVal.kindName other
                                )
                            )

                    go f members
                | Some other ->
                    Error(
                        MalformedShape(
                            name
                            + ": schema entry member 'ext' must be an object, got "
                            + JVal.kindName other
                        )
                    )))

    let private decodeSchema (el: JVal) : Result<Schema, ColumnError> =
        asArr "schema" el
        |> Result.bind (fun xs ->
            let rec go acc =
                function
                | [] -> Ok(List.rev acc)
                | x :: rest ->
                    match decodeField x with
                    | Ok e -> go (e :: acc) rest
                    | Error e -> Error e

            go [] xs)

    /// Phase 88 (lenient-ingest) — a column that rides as a BARE JSON array is
    /// the "just the data" shorthand: `values` is the array itself with an
    /// all-present validity mask. Unambiguous — the Fuaran wire has no JSON
    /// null (tree rule 4), so a bare array can only mean every cell present;
    /// absent cells require the wrapped `{values, validity}` form, which
    /// stays canonical (the encoder always emits it).
    let private columnParts (name: string) (colEl: JVal) : Result<JVal list * JVal list, ColumnError> =
        match colEl with
        | JArr xs -> Ok(xs, xs |> List.map (fun _ -> JBool true))
        | _ ->
            getField "values" colEl
            |> Result.bind (asArr (name + ".values"))
            |> Result.bind (fun values ->
                // Phase 94 (lenient-ingest, pilot-5 census) — a wrapped column object
                // carrying `values` but NO `validity` mask is the same all-present
                // statement as the Phase-88 bare array (the wire has no JSON null, so
                // omission cannot mean absent cells): models reproduce the canonical
                // object shape minus the mask. Synthesize all-present; absent cells
                // still require the full wrapped form, which stays canonical.
                match Decoder.tryMember "validity" colEl with
                | None -> Ok(values, values |> List.map (fun _ -> JBool true))
                | Some validityEl ->
                    asArr (name + ".validity") validityEl
                    |> Result.map (fun validity -> values, validity))

    /// Decode a single named column against its declared type from the `columns` object, straight
    /// into its typed storage (Phase 417): the `values` and `validity` arrays are walked once in
    /// lockstep — `TypeOps.fill` over the type's row, the walk `Column.ofCells` runs too (Phase 514)
    /// — a present value read by the row's reader into the vector and an absent one left as the
    /// type's zero with its mask bit clear; a column with no absent row is `AllValid` and keeps no
    /// mask (Phase 420). The refusals and their order are the `Cell list` decoder's: the two lengths
    /// first (`LengthMismatch`), then row by row a validity entry that is not a bool
    /// (`MalformedShape`) before the value beside it.
    let private decodeColumn (columnsObj: JVal) (name: string) (ty: ColumnType) : Result<Column, ColumnError> =
        match Decoder.tryMember name columnsObj with
        | None -> Error(MissingField("columns." + name))
        | Some colEl ->
            columnParts name colEl
            |> Result.bind (fun (values, validity) ->
                if List.length values <> List.length validity then
                    Error(LengthMismatch(name, List.length values, List.length validity))
                else
                    let present = List.toArray validity

                    TypeOps.ofType
                        ty
                        { new TypeOpsUser<Result<ColumnData, ColumnError>> with
                            member _.Use ops =
                                TypeOps.fill ops values (fun i v ->
                                    match present[i] with
                                    | JBool true -> ops.ReadJson name v |> Result.map ValueSome
                                    | JBool false -> Ok ValueNone
                                    | p ->
                                        Error(
                                            MalformedShape(name + ".validity: expected bool, got " + JVal.kindName p)
                                        )) }
                    |> Result.map (fun data -> { Name = name; Data = data }))

    /// Phase 88 (lenient-ingest) — infer one column's `ColumnType` from its
    /// present cells. PINNED deterministic rules: all-int numerics ⇒ int, any
    /// fractional ⇒ float, all-bool ⇒ bool, all-string ⇒ string — **never**
    /// date/timestamp (temporal types require a declared schema; a date-looking
    /// string stays a string), and never decimal, on the same ground: a column of
    /// digit strings is a string column until a schema says otherwise. An empty column, or mixed kinds, is a
    /// DIDACTIC reject naming the explicit-schema remedy. (The Fuaran wire
    /// has no JSON null, so inference sees every value slot; masked-absent
    /// cells only ride the wrapped form.)
    let private inferColumnType (name: string) (values: JVal list) : Result<ColumnType, ColumnError> =
        let present = values

        let kindTag (v: JVal) =
            match v with
            | JInt _ -> "int"
            | JFloat _ -> "float"
            | JBool _ -> "bool"
            | JStr _ -> "string"
            | _ -> "other"

        match present with
        | [] ->
            Error(
                MalformedShape(
                    name
                    + ": cannot infer a column type from an empty / all-null column — declare it in an explicit \"schema\" array"
                )
            )
        | _ ->
            let tags = present |> List.map kindTag |> List.distinct

            match tags with
            | [ "int" ] -> Ok IntType
            | [ "float" ]
            | [ "int"; "float" ]
            | [ "float"; "int" ] -> Ok FloatType
            | [ "bool" ] -> Ok BoolType
            | [ "string" ] -> Ok StringType
            | mixed ->
                Error(
                    MalformedShape(
                        name
                        + ": cannot infer a single column type from mixed cell kinds ("
                        + String.concat ", " mixed
                        + ") — declare it in an explicit \"schema\" array"
                    )
                )

    /// The `columns` object, refused where it names one column twice (Phase 299). A parsed object
    /// keeps a repeated key, and the readers disagreed about which occurrence wins; the encoder
    /// never writes one (`Table.validate` refuses the duplicate name first), so a document that
    /// carries one was not written by it and has two readings.
    let private uniqueColumnKeys (columnsObj: JVal) : Result<JVal, ColumnError> =
        match columnsObj with
        | JObj fields ->
            match Table.firstDuplicate (fields |> List.map fst) with
            | Some key -> Error(Malformed("duplicate column key in \"columns\": " + key))
            | None -> Ok columnsObj
        | _ -> Ok columnsObj

    /// Decode a `DataSource` from a `JVal` root — the codec envelope on every failure.
    /// Phase 88: `schema` may be OMITTED on an EMBEDDED source (inferred per
    /// `inferColumnType`, columns in Ordinal key order). A `ref` source carries no rows, so it
    /// needs no schema and keeps none (Phase 299 dropped the rule that it carry one the decoder
    /// then discarded); a schema it does carry must still be a well-formed schema array. The
    /// canonical encoder always emits the explicit schema, so the shorthand normalises on
    /// re-encode. An embedded source ENDS in `Table.validate` (Phase 299), so what decodes is a
    /// table `tryEncode` accepts: a ragged table is a `RaggedColumns` here, not an `Ok` that encode
    /// then refuses with another cause.
    ///
    /// SURPLUS MEMBERS ARE MUST-IGNORE (stated by Phase 306; it was always so). A member of the
    /// source object other than `schema`, `columns` and `ref`, and — under an explicit schema — a
    /// member of `columns` the schema does not name, is read past, not refused: the wire's
    /// forward-compatibility rule (a reader ignores what it does not know), and what lets a host
    /// wrap the source in its own discriminator. The table that results is the schema's, checked by
    /// `validate`; a surplus column is not in it and is not re-encoded. (With NO schema every member
    /// of `columns` is a column, so nothing there is surplus.) A key REPEATED in `columns` is a
    /// different thing — two readings of one name — and is refused above. Two consequences of the
    /// same rule, stated because a reader will otherwise find them: a source carrying BOTH `ref`
    /// and `columns` is a `Ref` (the `ref` member is looked for first, and the columns are then
    /// surplus); and under an explicitly EMPTY schema no column is read, so `columns` must be
    /// present and is otherwise not looked at.
    ///
    /// WHAT COMES BACK is the table in NORMAL FORM, not always the table that was encoded: its
    /// columns in schema order, and an `Int` cell in a float or decimal column as the `Float` or
    /// `Decimal` it widens to. `decode (encode t)` is that normal form for every table `validate`
    /// accepts, and is `t` itself for every table this function returned (`proofs/WireColumn.fst`).
    let decodeJson (el: JVal) : Result<DataSource, ColumnError> =
        let schemaR =
            match Decoder.tryMember "schema" el with
            | Some schemaEl -> decodeSchema schemaEl |> Result.map Some
            | None -> Ok None

        schemaR
        |> Result.bind (fun schemaOpt ->
            match Decoder.tryMember "ref" el with
            | Some refEl -> asStr "ref" refEl |> Result.map Ref
            | None ->
                getField "columns" el
                |> Result.bind uniqueColumnKeys
                |> Result.bind (fun columnsObj ->
                    let schemaResolved =
                        match schemaOpt with
                        | Some schema -> Ok schema
                        | None ->
                            // Infer from the columns object, Ordinal key order.
                            match columnsObj with
                            | JObj colFields ->
                                colFields
                                |> List.map fst
                                |> List.sortWith (fun a b -> System.String.CompareOrdinal(a, b))
                                |> List.fold
                                    (fun acc name ->
                                        acc
                                        |> Result.bind (fun entries ->
                                            match Decoder.tryMember name columnsObj with
                                            | None -> Error(MissingField("columns." + name))
                                            | Some colEl ->
                                                columnParts name colEl
                                                |> Result.bind (fun (values, _) ->
                                                    inferColumnType name values
                                                    |> Result.map (fun ty -> entries @ [ Field.create name ty ]))))
                                    (Ok [])
                            | _ -> Error(MalformedShape "columns: expected object")

                    schemaResolved
                    |> Result.bind (fun schema ->
                        let rec go acc =
                            function
                            | [] -> Ok(List.rev acc)
                            | (f: Field) :: rest ->
                                match decodeColumn columnsObj f.Name f.Type with
                                | Ok c -> go (c :: acc) rest
                                | Error e -> Error e

                        go [] schema
                        |> Result.map (fun columns -> { Schema = schema; Columns = columns })
                        |> Result.bind (fun table -> Table.validate table |> Result.map (fun () -> Embedded table)))))

    exception private FallbackToAst

    type private RawValues =
        | RawInts of int[]
        | RawFloats of float[]
        | RawStrings of string[]
        | RawBools of bool[]
        | RawInvalid

    type private StreamedColumn =
        | TypedStreamed of ColumnType * ColumnData
        | DynamicStreamed of ColumnType * ColumnData
        | InvalidStreamed

    let rec private skipValue (depth: int) (r: Reader) : unit =
        if depth >= 32 then
            Reader.value r |> ignore
        else
            match Reader.peek r with
            | JsonToken.Array -> Reader.items (skipValue (depth + 1)) r
            | JsonToken.Object -> Reader.members (fun _ sub -> skipValue (depth + 1) sub) r
            | _ -> Reader.value r |> ignore

    let private digits2 (s: string) (at: int) : int =
        let c0 = s[at]
        let c1 = s[at + 1]

        if c0 >= '0' && c0 <= '9' && c1 >= '0' && c1 <= '9' then
            (int c0 - 48) * 10 + (int c1 - 48)
        else
            -1

    let private digits4 (s: string) (at: int) : int =
        let hi = digits2 s at
        let lo = digits2 s (at + 2)
        if hi >= 0 && lo >= 0 then hi * 100 + lo else -1

    let private daysInMonth (y: int) (m: int) : int =
        match m with
        | 2 ->
            if y % 4 = 0 && (y % 100 <> 0 || y % 400 = 0) then
                29
            else
                28
        | 4
        | 6
        | 9
        | 11 -> 30
        | _ -> 31

    let private tryParseDaysFast (s: string) : struct (bool * int) =
        if isNull s || s.Length <> 10 || s[4] <> '-' || s[7] <> '-' then
            struct (false, 0)
        else
            let y = digits4 s 0
            let m = digits2 s 5
            let d = digits2 s 8

            if y >= 0 && m >= 1 && m <= 12 && d >= 1 && d <= daysInMonth y m then
                struct (true, TemporalText.daysOfCivil y m d)
            else
                struct (false, 0)

    let private pow10 (k: int) : int =
        let mutable p = 1
        let mutable j = 0

        while j < k do
            p <- p * 10
            j <- j + 1

        p

    let private tryParseInstantFast (unit: TimeUnit) (s: string) : struct (bool * float * int) =
        if
            isNull s
            || s.Length < 20
            || s.Length > 30
            || s[4] <> '-'
            || s[7] <> '-'
            || s[10] <> 'T'
            || s[13] <> ':'
            || s[16] <> ':'
        then
            struct (false, 0.0, 0)
        else
            let y = digits4 s 0
            let m = digits2 s 5
            let d = digits2 s 8
            let h = digits2 s 11
            let mi = digits2 s 14
            let se = digits2 s 17

            if
                y < 0
                || m < 1
                || m > 12
                || d < 1
                || d > daysInMonth y m
                || h < 0
                || h > 23
                || mi < 0
                || mi > 59
                || se < 0
                || se > 59
            then
                struct (false, 0.0, 0)
            elif s.Length = 20 then
                if s[19] = 'Z' then
                    let second =
                        float (TemporalText.daysOfCivil y m d) * 86400.0
                        + float (h * 3600 + mi * 60 + se)

                    struct (true, second, 0)
                else
                    struct (false, 0.0, 0)
            elif s.Length >= 22 && s[19] = '.' && s[s.Length - 1] = 'Z' && s[s.Length - 2] <> '0' then
                let n = s.Length - 21
                let unitDigits = TimeUnit.digits unit

                if n > unitDigits then
                    struct (false, 0.0, 0)
                else
                    let mutable ok = true
                    let mutable acc = 0
                    let mutable k = 0

                    while ok && k < n do
                        let c = s[20 + k]

                        if c >= '0' && c <= '9' then
                            acc <- acc * 10 + (int c - 48)
                            k <- k + 1
                        else
                            ok <- false

                    if ok then
                        let second =
                            float (TemporalText.daysOfCivil y m d) * 86400.0
                            + float (h * 3600 + mi * 60 + se)

                        struct (true, second, acc * pow10 (unitDigits - n))
                    else
                        struct (false, 0.0, 0)
            else
                struct (false, 0.0, 0)

    let private readBoolArray (r: Reader) : bool[] =
        if Reader.peek r <> JsonToken.Array then
            raise FallbackToAst

        let acc = ResizeArray<bool>()

        Reader.items
            (fun itemR ->
                if Reader.peek itemR <> JsonToken.Bool then
                    raise FallbackToAst

                match Reader.value itemR with
                | JBool b -> acc.Add b
                | _ -> raise FallbackToAst)
            r

        acc.ToArray()

    /// Stream a validity array with zero mask allocation when every entry is `true`.
    let private readValidityStream (r: Reader) : struct (int * Validity) =
        if Reader.peek r <> JsonToken.Array then
            raise FallbackToAst

        let mutable mask = Array.empty<bool>
        let mutable masked = false
        let mutable count = 0

        let ensureCapacity (needed: int) =
            if needed > mask.Length then
                let nextCap = max 16 (mask.Length * 2)
                let grown = Array.zeroCreate<bool> nextCap
                Array.blit mask 0 grown 0 count
                mask <- grown

        Reader.items
            (fun itemR ->
                if Reader.peek itemR <> JsonToken.Bool then
                    raise FallbackToAst

                match Reader.value itemR with
                | JBool true ->
                    if masked then
                        ensureCapacity (count + 1)
                        mask[count] <- true

                    count <- count + 1
                | JBool false ->
                    if not masked then
                        let initCap = max 16 (count * 2)
                        mask <- Array.zeroCreate<bool> initCap

                        if count > 0 then
                            Array.fill mask 0 count true

                        masked <- true
                    else
                        ensureCapacity (count + 1)

                    count <- count + 1
                | _ -> raise FallbackToAst)
            r

        if not masked then
            struct (count, AllValid)
        else
            let finalMask = if mask.Length = count then mask else Array.sub mask 0 count
            struct (count, Mask(Vector.adopt finalMask))

    let private readTypedValues (ty: ColumnType) (r: Reader) : RawValues =
        if Reader.peek r <> JsonToken.Array then
            skipValue 0 r
            RawInvalid
        else
            match ty with
            | IntType -> RawInts(Reader.ints r)
            | FloatType -> RawFloats(Reader.floats r)
            | BoolType -> RawBools(readBoolArray r)
            | StringType
            | DateType
            | TimestampType _
            | DecimalType
            | Int64Type -> RawStrings(Reader.strings r)

    let private readDynamicValues (r: Reader) : RawValues =
        if Reader.peek r <> JsonToken.Array then
            skipValue 0 r
            RawInvalid
        else
            // 0 = empty, 1 = int, 2 = float, 3 = bool, 4 = string, -1 = mixed/invalid
            let mutable mode = 0
            let mutable ints: ResizeArray<int> = null
            let mutable floats: ResizeArray<float> = null
            let mutable bools: ResizeArray<bool> = null
            let mutable strs: ResizeArray<string> = null

            Reader.items
                (fun itemR ->
                    if mode < 0 then
                        skipValue 0 itemR
                    else
                        match Reader.peek itemR with
                        | JsonToken.Number ->
                            match Reader.value itemR with
                            | JInt v ->
                                if mode = 0 then
                                    mode <- 1
                                    ints <- ResizeArray<int>()
                                    ints.Add v
                                elif mode = 1 then
                                    ints.Add v
                                elif mode = 2 then
                                    floats.Add(float v)
                                else
                                    mode <- -1
                            | JFloat v ->
                                if mode = 0 then
                                    mode <- 2
                                    floats <- ResizeArray<float>()
                                    floats.Add v
                                elif mode = 1 then
                                    mode <- 2
                                    floats <- ResizeArray<float>(ints.Count + 4)
                                    let mutable j = 0
                                    let cnt = ints.Count

                                    while j < cnt do
                                        floats.Add(float ints[j])
                                        j <- j + 1

                                    ints <- null
                                    floats.Add v
                                elif mode = 2 then
                                    floats.Add v
                                else
                                    mode <- -1
                            | _ -> mode <- -1
                        | JsonToken.Bool ->
                            match Reader.value itemR with
                            | JBool b ->
                                if mode = 0 then
                                    mode <- 3
                                    bools <- ResizeArray<bool>()
                                    bools.Add b
                                elif mode = 3 then
                                    bools.Add b
                                else
                                    mode <- -1
                            | _ -> mode <- -1
                        | JsonToken.String ->
                            match Reader.value itemR with
                            | JStr s ->
                                if mode = 0 then
                                    mode <- 4
                                    strs <- ResizeArray<string>()
                                    strs.Add s
                                elif mode = 4 then
                                    strs.Add s
                                else
                                    mode <- -1
                            | _ -> mode <- -1
                        | _ ->
                            skipValue 0 itemR
                            mode <- -1)
                r

            match mode with
            | 1 -> RawInts(ints.ToArray())
            | 2 -> RawFloats(floats.ToArray())
            | 3 -> RawBools(bools.ToArray())
            | 4 -> RawStrings(strs.ToArray())
            | _ -> RawInvalid

    let private buildTypedColumnData (ty: ColumnType) (raw: RawValues) (validity: Validity) : ColumnData =
        match ty, raw with
        | IntType, RawInts xs ->
            match validity with
            | AllValid -> ()
            | Mask _ ->
                let n = xs.Length
                let rows = ColumnStorage.presentRows n validity
                let limit = rows.Count
                let mutable i = 0

                while i < n do
                    if not (i < limit && ColumnStorage.isSet rows i) then
                        xs[i] <- 0

                    i <- i + 1

            Ints(Vector.adopt xs, validity)
        | FloatType, RawFloats xs ->
            match validity with
            | AllValid -> ()
            | Mask _ ->
                let n = xs.Length
                let rows = ColumnStorage.presentRows n validity
                let limit = rows.Count
                let mutable i = 0

                while i < n do
                    if not (i < limit && ColumnStorage.isSet rows i) then
                        xs[i] <- 0.0

                    i <- i + 1

            Floats(Vector.adopt xs, validity)
        | BoolType, RawBools xs ->
            match validity with
            | AllValid -> ()
            | Mask _ ->
                let n = xs.Length
                let rows = ColumnStorage.presentRows n validity
                let limit = rows.Count
                let mutable i = 0

                while i < n do
                    if not (i < limit && ColumnStorage.isSet rows i) then
                        xs[i] <- false

                    i <- i + 1

            Bools(Vector.adopt xs, validity)
        | StringType, RawStrings xs ->
            match validity with
            | AllValid -> ()
            | Mask _ ->
                let n = xs.Length
                let rows = ColumnStorage.presentRows n validity
                let limit = rows.Count
                let mutable i = 0

                while i < n do
                    if not (i < limit && ColumnStorage.isSet rows i) then
                        xs[i] <- ""

                    i <- i + 1

            Strs(Vector.adopt xs, validity)
        | DecimalType, RawStrings xs ->
            let n = xs.Length
            let rows = ColumnStorage.presentRows n validity
            let limit = rows.Count
            let mutable i = 0

            while i < n do
                if i < limit && ColumnStorage.isSet rows i then
                    let c = DecimalText.canonicalOrNull xs[i]

                    if isNull c then
                        raise FallbackToAst

                    xs[i] <- c
                else
                    xs[i] <- DecimalText.zero

                i <- i + 1

            Decimals(Vector.adopt xs, validity)
        | Int64Type, RawStrings xs ->
            let n = xs.Length
            let out = Array.zeroCreate<int64> n
            let rows = ColumnStorage.presentRows n validity
            let limit = rows.Count
            let mutable i = 0

            while i < n do
                if i < limit && ColumnStorage.isSet rows i then
                    match Int64Text.tryParse xs[i] with
                    | Some v -> out[i] <- v
                    | None -> raise FallbackToAst

                i <- i + 1

            Int64s(Vector.adopt out, validity)
        | DateType, RawStrings xs ->
            let n = xs.Length
            let out = Array.zeroCreate<int> n
            let rows = ColumnStorage.presentRows n validity
            let limit = rows.Count
            let mutable i = 0

            while i < n do
                if i < limit && ColumnStorage.isSet rows i then
                    let struct (ok, d) = tryParseDaysFast xs[i]

                    if not ok then
                        raise FallbackToAst

                    out[i] <- d

                i <- i + 1

            Dates(Vector.adopt out, validity)
        | TimestampType unit, RawStrings xs ->
            let n = xs.Length
            let seconds = Array.zeroCreate<float> n
            let mutable fraction = Array.empty<int>
            let mutable hasFrac = false
            let rows = ColumnStorage.presentRows n validity
            let limit = rows.Count
            let mutable i = 0

            while i < n do
                if i < limit && ColumnStorage.isSet rows i then
                    let struct (ok, sec, frac) = tryParseInstantFast unit xs[i]

                    if not ok then
                        raise FallbackToAst

                    seconds[i] <- sec

                    if frac <> 0 && unit <> TimeUnit.Seconds then
                        if not hasFrac then
                            fraction <- Array.zeroCreate<int> n
                            hasFrac <- true

                        fraction[i] <- frac

                i <- i + 1

            let fracVec = if hasFrac then Some(Vector.adopt fraction) else None
            Timestamps(unit, Vector.adopt seconds, fracVec, validity)
        | _ -> raise FallbackToAst

    let private rawValuesLength (raw: RawValues) : int =
        match raw with
        | RawInts xs -> xs.Length
        | RawFloats xs -> xs.Length
        | RawStrings xs -> xs.Length
        | RawBools xs -> xs.Length
        | RawInvalid -> -1

    let private readStreamedColumn (knownType: ColumnType option) (r: Reader) : StreamedColumn =
        let finalize (raw: RawValues) (validityOpt: struct (int * Validity) voption) : StreamedColumn =
            match raw with
            | RawInvalid -> InvalidStreamed
            | _ ->
                let n = rawValuesLength raw

                let validity =
                    match validityOpt with
                    | ValueNone -> AllValid
                    | ValueSome(struct (validLen, v)) ->
                        if validLen <> n then
                            raise FallbackToAst

                        v

                match knownType with
                | Some ty -> TypedStreamed(ty, buildTypedColumnData ty raw validity)
                | None ->
                    match raw with
                    | RawInts _ -> DynamicStreamed(IntType, buildTypedColumnData IntType raw validity)
                    | RawFloats _ -> DynamicStreamed(FloatType, buildTypedColumnData FloatType raw validity)
                    | RawBools _ -> DynamicStreamed(BoolType, buildTypedColumnData BoolType raw validity)
                    | RawStrings _ -> DynamicStreamed(StringType, buildTypedColumnData StringType raw validity)
                    | RawInvalid -> InvalidStreamed

        match Reader.peek r with
        | JsonToken.Array ->
            let raw =
                match knownType with
                | Some ty -> readTypedValues ty r
                | None -> readDynamicValues r

            finalize raw ValueNone
        | JsonToken.Object ->
            let mutable rawOpt = ValueNone
            let mutable validityOpt = ValueNone

            Reader.members
                (fun key subR ->
                    if key = "values" then
                        let raw =
                            match knownType with
                            | Some ty -> readTypedValues ty subR
                            | None -> readDynamicValues subR

                        rawOpt <- ValueSome raw
                    elif key = "validity" then
                        validityOpt <- ValueSome(readValidityStream subR)
                    else
                        skipValue 0 subR)
                r

            match rawOpt with
            | ValueNone -> InvalidStreamed
            | ValueSome raw -> finalize raw validityOpt
        | _ ->
            skipValue 0 r
            InvalidStreamed

    /// Advisory schema hint from a canonical trailing `"schema":[...]` member when `"columns"`
    /// precedes `"schema"`. Verified against the real `"schema"` member read by `Reader.read`.
    let private tryHintColumnTypes (s: string) : Map<string, ColumnType> =
        if isNull s || s.Length < 20 then
            Map.empty
        else
#if FABLE_COMPILER
            let idx = s.LastIndexOf("\"schema\":")
#else
            let idx = s.LastIndexOf("\"schema\":", System.StringComparison.Ordinal)
#endif
            if idx <= 8 || s.Length - idx > 65536 then
                Map.empty
            else
                match Json.read ReadOptions.strict ("{" + s.Substring(idx)) with
                | Ok el ->
                    match Decoder.tryMember "schema" el with
                    | Some schemaEl ->
                        match decodeSchema schemaEl with
                        | Ok fields ->
                            match Table.firstDuplicate (fields |> List.map _.Name) with
                            | Some _ -> Map.empty
                            | None -> fields |> List.fold (fun m f -> Map.add f.Name f.Type m) Map.empty
                        | Error _ -> Map.empty
                    | None -> Map.empty
                | Error _ -> Map.empty

    let private streamDataSource (hintTypes: Map<string, ColumnType>) (r: Reader) : DataSource =
        if Reader.peek r <> JsonToken.Object then
            raise FallbackToAst

        let mutable realSchemaOpt: Schema option = None
        let mutable refOpt: string option = None
        let mutable sawColumns = false
        let mutable columnsNotObject = false
        let mutable usedAnyHint = false
        let cols = System.Collections.Generic.Dictionary<string, StreamedColumn>()

        Reader.members
            (fun key subR ->
                if key = "schema" then
                    match decodeSchema (Reader.value subR) with
                    | Ok schema -> realSchemaOpt <- Some schema
                    | Error _ -> raise FallbackToAst
                elif key = "ref" then
                    if Reader.peek subR <> JsonToken.String then
                        raise FallbackToAst

                    match Reader.value subR with
                    | JStr refName -> refOpt <- Some refName
                    | _ -> raise FallbackToAst
                elif key = "columns" then
                    sawColumns <- true

                    if Reader.peek subR <> JsonToken.Object then
                        columnsNotObject <- true
                        skipValue 0 subR
                    else
                        Reader.members
                            (fun colName colR ->
                                match realSchemaOpt with
                                | Some schema ->
                                    match schema |> List.tryFind (fun f -> f.Name = colName) with
                                    | None -> skipValue 0 colR
                                    | Some f -> cols[colName] <- readStreamedColumn (Some f.Type) colR
                                | None ->
                                    match Map.tryFind colName hintTypes with
                                    | Some hintedType ->
                                        usedAnyHint <- true
                                        cols[colName] <- readStreamedColumn (Some hintedType) colR
                                    | None -> cols[colName] <- readStreamedColumn None colR)
                            subR
                else
                    skipValue 0 subR)
            r

        match refOpt with
        | Some refName -> Ref refName
        | None ->
            if not sawColumns then
                raise FallbackToAst

            match realSchemaOpt with
            | Some [] -> Embedded { Schema = []; Columns = [] }
            | Some schema ->
                if columnsNotObject then
                    raise FallbackToAst

                let built =
                    schema
                    |> List.map (fun f ->
                        match cols.TryGetValue f.Name with
                        | false, _ -> raise FallbackToAst
                        | true, InvalidStreamed -> raise FallbackToAst
                        | true, TypedStreamed(decodedType, data) ->
                            if decodedType <> f.Type then
                                raise FallbackToAst

                            { Name = f.Name; Data = data }
                        | true, DynamicStreamed(inferredType, data) ->
                            if inferredType = f.Type then
                                { Name = f.Name; Data = data }
                            else
                                raise FallbackToAst)

                let table = { Schema = schema; Columns = built }

                match Table.validate table with
                | Ok() -> Embedded table
                | Error _ -> raise FallbackToAst
            | None ->
                if usedAnyHint || columnsNotObject then
                    raise FallbackToAst

                let keys = Array.zeroCreate<string> cols.Count
                let mutable idx = 0

                for kv in cols do
                    keys[idx] <- kv.Key
                    idx <- idx + 1

                Array.sortInPlaceWith (fun a b -> System.String.CompareOrdinal(a, b)) keys
                let mutable schemaRev = []
                let mutable colsRev = []
                let mutable k = 0

                while k < keys.Length do
                    let name = keys[k]

                    match cols[name] with
                    | DynamicStreamed(inferredType, data) ->
                        schemaRev <- Field.create name inferredType :: schemaRev
                        colsRev <- { Name = name; Data = data } :: colsRev
                    | _ -> raise FallbackToAst

                    k <- k + 1

                let table =
                    { Schema = List.rev schemaRev
                      Columns = List.rev colsRev }

                match Table.validate table with
                | Ok() -> Embedded table
                | Error _ -> raise FallbackToAst

    /// Decode a wire string into a `DataSource`, streaming directly through `Reader.read` into
    /// typed column vectors without allocating a full `JVal` tree or dummy validity list, while
    /// surfacing the exact `ColumnError` envelope on every refusal.
    let decode (s: string) : Result<DataSource, ColumnError> =
        let hints = tryHintColumnTypes s

        try
            match Reader.read ReadOptions.strict (streamDataSource hints) s with
            | Ok src -> Ok src
            | Error _ ->
                Json.read ReadOptions.strict s
                |> Result.mapError ofJsonRefusal
                |> Result.bind decodeJson
        with FallbackToAst ->
            Json.read ReadOptions.strict s
            |> Result.mapError ofJsonRefusal
            |> Result.bind decodeJson

    // ---- one cell (Phase 514) ----
    // A value a document carries OUTSIDE a table — a predicate's literal, a model's argument to a
    // query — is still a value of a column type, and it is written and read exactly as the codec
    // writes and reads it inside a column, through the same row (`TypeOps`). Until this phase each
    // such reader built a one-row table document and ran the whole codec over it.

    /// THE ONE-CELL WRITER: the JSON value the codec writes for `cell` in the `values` array of a
    /// column `column` of type `ty` — the cell widened as `Column.ofCells` widens it (an `Int` in a
    /// float column is written as a float), and the absent slot for `Null` — or the refusal
    /// `Column.ofCells` names for a cell the type cannot hold. Like `encode`, it writes what it is
    /// handed: a non-finite float or a non-canonical decimal is `tryEncode`'s to refuse, through
    /// `Table.validate`.
    let writeCell (column: string) (ty: ColumnType) (cell: Cell) : Result<JVal, ColumnError> =
        TypeOps.ofType
            ty
            { new TypeOpsUser<Result<JVal, ColumnError>> with
                member _.Use ops =
                    ops.OfCell column cell
                    |> Result.map (fun v ->
                        match v with
                        | ValueSome x -> ops.WriteJson x
                        | ValueNone -> ops.AbsentSlot) }

    /// THE ONE-CELL READER: one PRESENT value of a column `column` of type `ty`, read as decode reads
    /// it at a present row and answered as the cell `Column.cell` reads back — so a decimal is read
    /// from decimal text and canonicalised, a date or timestamp only in its canonical form, and an
    /// integer token in a float column as a `Float` — or the refusal decode names for it, including
    /// the one `Table.validate` ends decode with (a non-finite float). A JSON value read here is the
    /// value the same JSON would decode to in a column.
    let readCell (column: string) (ty: ColumnType) (value: JVal) : Result<Cell, ColumnError> =
        TypeOps.ofType
            ty
            { new TypeOpsUser<Result<Cell, ColumnError>> with
                member _.Use ops =
                    ops.ReadJson column value
                    |> Result.bind (fun v ->
                        match ops.Uncarriable with
                        | Some(carriable, refusal) when not (carriable v) -> Error(refusal column 0 v)
                        | _ -> Ok(ops.ToCell v)) }

    /// Render a `ColumnError` as a stable human string — the adapter for `Corpus.Codec`'s
    /// `string`-error decode slot and for diagnostics.
    let errorString (e: ColumnError) : string =
        match e with
        | NotJson e -> "not valid JSON: " + e.Message + " at position " + string e.Position
        | MissingField f -> "missing field: " + f
        | MalformedShape d -> "malformed: " + d
        | UnknownType(got, expected) ->
            "unknown column type '"
            + got
            + "'; expected one of: "
            + String.concat ", " (expected |> List.map ColumnType.tag)
        | TypeMismatch(col, expected, got) ->
            "column '"
            + col
            + "': expected "
            + ColumnType.tag expected
            + " value, got "
            + got
        | LengthMismatch(col, v, va) ->
            "column '"
            + col
            + "': values/validity length mismatch ("
            + string v
            + " vs "
            + string va
            + ")"
        | NonFiniteFloat(col, tok) ->
            "column '"
            + col
            + "': non-finite float is not representable on the Fuaran wire: "
            + tok
        | Malformed d -> "malformed table: " + d
        | RaggedColumns(col, expected, got) ->
            "ragged table: column '"
            + col
            + "' has "
            + string got
            + " rows where the first column has "
            + string expected

    /// The `Fuaran.Core.Wire.Corpus.Codec` over `DataSource` — encode + a `string`-error decode,
    /// so the columnar strand plugs straight into the conformance corpus tooling (`runCorpus` /
    /// `codecLaws`).
    let codec: Corpus.Codec<DataSource> =
        { Encode = encode
          Decode = fun s -> decode s |> Result.mapError errorString }
