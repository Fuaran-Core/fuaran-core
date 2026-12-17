module Fuaran.Core.Tests.TotalityTests

// Phase 306 — totality against the machine in Wire and Column. The properties pinned here are the
// ones a proof over the model cannot see, because each is about the machine the code runs on: the
// stack a renderer is given, the float range an aggregate's intermediates live in, the strings a
// reader takes that its writer never wrote, and the UTF-16 units that are not characters.

open System
open System.Threading
open Expecto
open Fuaran.Core

// ---- the aggregate as it stood before the one-pass fold ----
//
// A VERBATIM COPY of `Column.aggregate` and its private helpers as they were before Phase 306 —
// three intermediate lists, the plain formulas. It is the other side of the differential below:
// the one-pass fold must answer what this answers, to the bit, wherever this answered a finite
// value or a refusal. Kept here rather than in the package because it is evidence, not surface.
//
// Since Phase 417 it reads the column it is handed through a record of its own — the name, the
// type and the `Cell list` the column held then — so it needs nothing of the typed `Column` and
// can still be asked about a cell list the new storage refuses to hold.
module private Before =
    /// The column as `Before` read it: its name, its declared type and its cells.
    type CellColumn =
        { Name: string
          Type: ColumnType
          Cells: Cell list }

    let private aggAsNum (c: Cell) : float option =
        match c with
        | Int i -> Some(float i)
        | Float f -> Some f
        | Decimal s -> DecimalText.tryToFloat s
        | _ -> None

    let private aggAsDecimal (c: Cell) : string option =
        match c with
        | Decimal s -> DecimalText.tryCanonical s
        | Int i -> Some(string i)
        | _ -> None


    let private compareFloat (a: float) (b: float) : int =
        match System.Double.IsNaN a, System.Double.IsNaN b with
        | true, true -> 0
        | true, false -> 1
        | false, true -> -1
        | false, false ->
            if a < b then -1
            elif a > b then 1
            else 0

    let private floatToken (f: float) : string =
        match JVal.nonFiniteToken f with
        | Some tok -> tok
        | None -> FloatLayout.canonical f

    let private aggCompare (a: Cell) (b: Cell) : int option =
        match a, b with
        | (Int _ | Float _), (Int _ | Float _) -> Option.map2 compareFloat (aggAsNum a) (aggAsNum b)
        | (Decimal _ | Int _), (Decimal _ | Int _) ->
            Option.map2 (fun x y -> DecimalText.compare x y) (aggAsDecimal a) (aggAsDecimal b)
            |> Option.flatten
        | Bool x, Bool y -> Some(compare x y)
        | Str x, Str y -> Some(System.String.CompareOrdinal(x, y))
        | Date x, Date y -> Some(System.String.CompareOrdinal(x, y))
        | Timestamp x, Timestamp y -> Some(System.String.CompareOrdinal(x, y))
        | _ -> None

    let private aggFnTag =
        function
        | Sum -> "sum"
        | Mean -> "mean"
        | Min -> "min"
        | Max -> "max"
        | Count -> "count"
        | Median -> "median"
        | StdDev -> "stddev"
        | First -> "first"
        | Last -> "last"
        | CountDistinct -> "countDistinct"
        | WeightedSum -> "weightedSum"
        | WeightedMean -> "weightedMean"
        | WeightedVariance -> "weightedVariance"
        | EffectiveN -> "effectiveN"

    let private distinctToken (c: Cell) : string =
        match c with
        | Int i -> "i:" + string i
        | Float f -> "f:" + floatToken f
        | Bool b -> "b:" + (if b then "1" else "0")
        | Str s -> "s:" + s
        | Date s -> "d:" + s
        | Timestamp s -> "t:" + s
        | Decimal s -> "m:" + (DecimalText.tryCanonical s |> Option.defaultValue s)
        | Int64 _ -> failwith "the frozen copy predates int64 (Phase 893); the differentials draw no int64 column"
        | Null -> "n:"

    let private admit (col: CellColumn) (c: Cell) : Result<Cell, AggregateError> =
        match c with
        | Null -> Ok Null
        | Decimal s when col.Type = DecimalType ->
            match DecimalText.tryCanonical s with
            | Some canonical -> Ok(Decimal canonical)
            | None -> Error(CellOutsideType(col.Name, col.Type, "decimal text '" + s + "' (not decimal)"))
        | _ ->
            match Cell.typeOf c with
            | Some t when ColumnType.widens t col.Type -> Ok c
            | Some t -> Error(CellOutsideType(col.Name, col.Type, ColumnType.tag t))
            | None -> Ok c

    let private admitAll (col: CellColumn) : Result<Cell list, AggregateError> =
        let rec go acc =
            function
            | [] -> Ok(List.rev acc)
            | c :: rest ->
                match admit col c with
                | Ok c' -> go (c' :: acc) rest
                | Error e -> Error e

        go [] col.Cells

    let private checkedSumInt (r: int64) : Result<Cell, AggregateError> =
        if r >= int64 System.Int32.MinValue && r <= int64 System.Int32.MaxValue then
            Ok(Int(int r))
        else
            Error(AggregateOverflow("sum overflowed int32: " + string r))

    let aggregateCells (fn: AggFn) (col: CellColumn) : Result<Cell, AggregateError> =
        admitAll col
        |> Result.bind (fun cells ->
            let present () =
                cells |> List.filter (fun c -> not (Cell.isNull c))

            let nums () : Result<float list, AggregateError> =
                let rec go acc =
                    function
                    | [] -> Ok(List.rev acc)
                    | Null :: rest -> go acc rest
                    | c :: rest ->
                        match aggAsNum c with
                        | Some f -> go (f :: acc) rest
                        | None ->
                            let text =
                                match c with
                                | Decimal s -> s
                                | other -> sprintf "%A" other

                            Error(
                                AggregateOverflow(
                                    col.Name
                                    + ": the decimal "
                                    + text
                                    + " is past the float range, and "
                                    + aggFnTag fn
                                    + " is a float"
                                )
                            )

                go [] cells

            let isNumeric = col.Type = IntType || col.Type = FloatType || col.Type = DecimalType

            let requireNumeric (k: unit -> Result<Cell, AggregateError>) =
                if isNumeric then
                    k ()
                else
                    Error(IncompatibleAggType(fn, col.Type, [ IntType; FloatType; DecimalType; Int64Type ]))

            match fn with
            // The weighted four read a weight this oracle has no column for (Phase 617).
            | WeightedSum
            | WeightedMean
            | WeightedVariance
            | EffectiveN -> Error(WeightMissing fn)
            | Count -> Ok(Int(List.length (present ())))
            | CountDistinct -> Ok(Int(present () |> List.map distinctToken |> List.distinct |> List.length))
            | First ->
                Ok(
                    match cells with
                    | [] -> Null
                    | c :: _ -> c
                )
            | Last ->
                Ok(
                    match cells with
                    | [] -> Null
                    | _ -> List.last cells
                )
            | Sum ->
                requireNumeric (fun () ->
                    match col.Type with
                    | DecimalType ->
                        match cells |> List.choose aggAsDecimal with
                        | [] -> Ok Null
                        | first :: rest ->
                            rest
                            |> List.fold (fun acc d -> DecimalText.add acc d |> Option.defaultValue acc) first
                            |> Decimal
                            |> Ok
                    | IntType ->
                        match
                            cells
                            |> List.choose (fun c ->
                                match c with
                                | Int i -> Some(int64 i)
                                | _ -> None)
                        with
                        | [] -> Ok Null
                        | ints -> checkedSumInt (List.sum ints)
                    | _ ->
                        nums ()
                        |> Result.map (fun ns -> if List.isEmpty ns then Null else Float(List.sum ns)))
            | Mean ->
                requireNumeric (fun () ->
                    nums ()
                    |> Result.map (fun ns ->
                        if List.isEmpty ns then
                            Null
                        else
                            Float(List.sum ns / float (List.length ns))))
            | StdDev ->
                requireNumeric (fun () ->
                    nums ()
                    |> Result.map (fun ns ->
                        if List.isEmpty ns then
                            Null
                        else
                            let n = float (List.length ns)
                            let mean = List.sum ns / n
                            let var = (ns |> List.sumBy (fun x -> (x - mean) * (x - mean))) / n
                            Float(sqrt var)))
            | Median ->
                requireNumeric (fun () ->
                    nums ()
                    |> Result.map (fun ns ->
                        match List.sortWith compareFloat ns with
                        | [] -> Null
                        | sorted ->
                            let n = List.length sorted
                            let mid = n / 2

                            if n % 2 = 1 then
                                Float(List.item mid sorted)
                            else
                                Float((List.item (mid - 1) sorted + List.item mid sorted) / 2.0)))
            | Min
            | Max ->
                match present () with
                | [] -> Ok Null
                | first :: rest ->
                    let pick a b =
                        match aggCompare a b with
                        | Some c -> if (fn = Min) = (c <= 0) then a else b
                        | None -> a

                    Ok(List.fold pick first rest))

    /// The aggregate over a typed column, read back as the cells it holds.
    let aggregate (fn: AggFn) (col: Column) : Result<Cell, AggregateError> =
        aggregateCells
            fn
            { Name = col.Name
              Type = col.Type
              Cells = Column.toCells col }

// ---- the aggregate as it stood before Phase 421: the one-pass walk over the column's cells ----
//
// A VERBATIM COPY of `Column.aggregate` and its private helpers at fuaran-core 75c0f70, the tree
// Phase 421 started from: Phase 306's one pass and Phase 388's fold records, reading each row as a
// `Cell` (`Column.cell`) and admitting it. It is the oracle of the Phase 421 differential below —
// the loop over the typed vector must answer what this answers, to the bit, refusals included —
// and is kept here rather than in the package because it is evidence, not surface. Five reads
// differ, all spelling and none behaviour: `Column.length` / `Column.cell` / `Column.toCells` where
// the package wrote `length` / `cell` / `toCells` from inside the module, and the package-internal
// `Cell.compareFloat` / `Cell.asDecimal`, copied above it verbatim.
module private CellWalk =
    let private compareFloat (a: float) (b: float) : int =
        match System.Double.IsNaN a, System.Double.IsNaN b with
        | true, true -> 0
        | true, false -> 1
        | false, true -> -1
        | false, false ->
            if a < b then -1
            elif a > b then 1
            else 0

    let private asDecimal (c: Cell) : string option =
        match c with
        | Decimal s -> DecimalText.tryCanonical s
        | Int i -> Some(string i)
        | _ -> None

    let private aggAsNum (c: Cell) : float option =
        match c with
        | Int i -> Some(float i)
        | Float f -> Some f
        | Decimal s -> DecimalText.tryToFloat s
        | _ -> None

    let private aggFnTag =
        function
        | Sum -> "sum"
        | Mean -> "mean"
        | Min -> "min"
        | Max -> "max"
        | Count -> "count"
        | Median -> "median"
        | StdDev -> "stddev"
        | First -> "first"
        | Last -> "last"
        | CountDistinct -> "countDistinct"
        | WeightedSum -> "weightedSum"
        | WeightedMean -> "weightedMean"
        | WeightedVariance -> "weightedVariance"
        | EffectiveN -> "effectiveN"

    /// A present cell as `aggregate` admits it (Phase 299): a `Decimal` cell passes CANONICALISED,
    /// and one whose text is not decimal text is a named `CellOutsideType`. Every other cell passes:
    /// since Phase 417 a cell read from a column is of its column's type by construction, so the
    /// type check this once made is the storage's, and `Null` is type-agnostic.
    let private admit (col: Column) (c: Cell) : Result<Cell, AggregateError> =
        match c with
        | Decimal s ->
            match DecimalText.tryCanonical s with
            | Some canonical -> Ok(Decimal canonical)
            | None -> Error(CellOutsideType(col.Name, col.Type, "decimal text '" + s + "' (not decimal)"))
        | _ -> Ok c

    let private checkedSumInt (r: int64) : Result<Cell, AggregateError> =
        if r >= int64 System.Int32.MinValue && r <= int64 System.Int32.MaxValue then
            Ok(Int(int r))
        else
            Error(AggregateOverflow("sum overflowed int32: " + string r))

    /// The output column type of an aggregate over a source of type `srcType` (Phase 36) — `Count` is
    /// int; `Mean`/`Median`/`StdDev` are float; the rest keep the source type.
    let aggType (fn: AggFn) (srcType: ColumnType) : ColumnType =
        match fn with
        | Count
        | CountDistinct -> IntType
        | Mean
        | Median
        | StdDev
        | WeightedSum
        | WeightedMean
        | WeightedVariance
        | EffectiveN -> FloatType
        | Sum
        | Min
        | Max
        | First
        | Last -> srcType

    let private isFiniteFloat (f: float) : bool =
        not (System.Double.IsNaN f || System.Double.IsInfinity f)

    /// The mean and the POPULATION standard deviation of finite values, computed so that no
    /// intermediate leaves the float range (Phase 306) — the path `aggregate` takes only when the
    /// plain formulas overflowed on finite input. The values are scaled by a power of two (exact
    /// in binary floating point) until the largest magnitude is at most one, the two moments are
    /// accumulated by Welford's recurrence — a running mean and a running sum of squared
    /// deviations, neither of which can exceed the count once every value is within one — and the
    /// results are scaled back. Both answers are bounded by the largest input magnitude, so
    /// scaling back cannot overflow except by the last rounding, which the caller names.
    let private scaledMoments (xs: ResizeArray<float>) : float * float =
        let mutable maxAbs = 0.0

        for x in xs do
            if abs x > maxAbs then
                maxAbs <- abs x

        let mutable scale = 1.0

        while maxAbs * scale > 1.0 do
            scale <- scale * 0.5

        let mutable mean = 0.0
        let mutable m2 = 0.0
        let mutable k = 0

        for x in xs do
            k <- k + 1
            let y = x * scale
            let d = y - mean
            mean <- mean + d / float k
            m2 <- m2 + d * (y - mean)

        mean / scale, sqrt (m2 / float k) / scale

    /// What the admission pass learns for every aggregate, whatever it folds (Phase 388): the first
    /// and the last admitted cell (a `Null` included) and how many were PRESENT.
    type private Pass = { First: Cell; Last: Cell; Count: int }

    /// One aggregate as a fold (Phase 388): `Step` folds one admitted PRESENT cell, in row order, and
    /// `Finish` answers from what was folded and the pass. `admitAll` drives every one of them, so an
    /// aggregate is one walk of the column whatever it keeps.
    type private AggFold =
        { Step: Cell -> unit
          Finish: Pass -> Result<Cell, AggregateError> }

    /// The one pass (Phase 306): every cell admitted in row order (Phase 299), each present one
    /// handed to `step`. The first cell outside the column's type stops the pass and is the answer —
    /// the refusal that outranks every other.
    let private admitAll (col: Column) (step: Cell -> unit) : Result<Pass, AggregateError> =
        let mutable outside: AggregateError option = None
        let mutable seenAny = false
        let mutable first = Null
        let mutable last = Null
        let mutable count = 0
        let n = Column.length col
        let mutable i = 0

        while outside.IsNone && i < n do
            match admit col (Column.cell i col) with
            | Error e -> outside <- Some e
            | Ok cell ->
                if not seenAny then
                    first <- cell
                    seenAny <- true

                last <- cell

                match cell with
                | Null -> ()
                | _ ->
                    count <- count + 1
                    step cell

            i <- i + 1

        match outside with
        | Some e -> Error e
        | None ->
            Ok
                { First = first
                  Last = last
                  Count = count }

    /// A fold that keeps nothing: the answer is the pass's (`Count`, `First`, `Last`) or a refusal.
    let private passFold (finish: Pass -> Result<Cell, AggregateError>) : AggFold = { Step = ignore; Finish = finish }

    /// `CountDistinct` (Phase 101): the distinct present values, by the canonical token.
    let private distinctFold () : AggFold =
        let tokens = System.Collections.Generic.HashSet<string>()

        { Step = fun cell -> tokens.Add(Cell.token cell) |> ignore
          Finish = fun _ -> Ok(Int tokens.Count) }

    /// `Min` / `Max` (Phase 299): the least / greatest present cell by `Cell.compare`, an incomparable
    /// pair keeping the incumbent; `Null` over no present cell.
    let private extremeFold (isMin: bool) : AggFold =
        let best = ref Null
        let seen = ref false

        { Step =
            fun cell ->
                if not seen.Value then
                    best.Value <- cell
                    seen.Value <- true
                else
                    match Cell.compare best.Value cell with
                    | Some c ->
                        if isMin <> (c <= 0) then
                            best.Value <- cell
                    | None -> ()
          Finish = fun _ -> Ok best.Value }

    /// `Sum` over a decimal column (`0.33.0`): EXACT — never through `float`, so nothing is rounded
    /// and nothing overflows — and a `Decimal`; `Null` over no present cell.
    let private decimalSumFold () : AggFold =
        let total = ref DecimalText.zero
        let seen = ref false

        { Step =
            fun cell ->
                match asDecimal cell with
                | Some d ->
                    if seen.Value then
                        total.Value <- DecimalText.add total.Value d |> Option.defaultValue total.Value
                    else
                        total.Value <- d
                        seen.Value <- true
                | None -> ()
          Finish = fun _ -> Ok(if seen.Value then Decimal total.Value else Null) }

    /// `Sum` over an int column: folded in int64, then range-checked (Phase 39 no-silent-wrap), so the
    /// result is host-deterministic. Admitted cells of an int column are `Int`s, so nothing is
    /// truncated.
    let private intSumFold () : AggFold =
        let total = ref 0L
        let seen = ref false

        { Step =
            fun cell ->
                match cell with
                | Int i ->
                    total.Value <- total.Value + int64 i
                    seen.Value <- true
                | _ -> ()
          Finish = fun _ -> if seen.Value then checkedSumInt total.Value else Ok Null }

    /// The float fold every float-valued aggregate shares (Phase 306): the running total, left to
    /// right from zero; how many numbers; whether every one was finite; the numbers themselves where
    /// the aggregate keeps them (a sort and a second moment need them); and the first decimal past
    /// the float range, after which nothing more is folded.
    type private FloatAcc =
        { mutable Total: float
          mutable Numbers: int
          mutable AllFinite: bool
          mutable PastFloat: AggregateError option
          Kept: ResizeArray<float> }

    /// A float answer over finite input: itself where it is finite, and a named overflow where even
    /// the form that cannot overflow an intermediate left the range.
    let private finiteOr (col: Column) (what: string) (f: float) : Result<Cell, AggregateError> =
        if isFiniteFloat f then
            Ok(Float f)
        else
            Error(AggregateOverflow(col.Name + ": " + what + " overflowed the float range"))

    /// The float fold over a NUMERIC column, answered by `finish` unless a decimal past the float
    /// range was met — that refusal ranks below the admission and the non-numeric ones, which the
    /// pass and `aggregate` give first.
    let private floatFold
        (col: Column)
        (fn: AggFn)
        (keeps: bool)
        (finish: FloatAcc -> Result<Cell, AggregateError>)
        : AggFold =
        let acc =
            { Total = 0.0
              Numbers = 0
              AllFinite = true
              PastFloat = None
              Kept = ResizeArray<float>() }

        { Step =
            fun cell ->
                if acc.PastFloat.IsNone then
                    // Every admitted present cell of a numeric column is a number here; the one that
                    // is not is a decimal past the float range, which `tryToFloat` refuses rather than
                    // reading as an infinity.
                    match aggAsNum cell with
                    | Some f ->
                        acc.Total <- acc.Total + f
                        acc.Numbers <- acc.Numbers + 1

                        if not (isFiniteFloat f) then
                            acc.AllFinite <- false

                        if keeps then
                            acc.Kept.Add f
                    | None ->
                        let text =
                            match cell with
                            | Decimal s -> s
                            | other -> Cell.token other

                        acc.PastFloat <-
                            Some(
                                AggregateOverflow(
                                    col.Name
                                    + ": the decimal "
                                    + text
                                    + " is past the float range, and "
                                    + aggFnTag fn
                                    + " is a float"
                                )
                            )
          Finish =
            fun _ ->
                match acc.PastFloat with
                | Some e -> Error e
                | None -> finish acc }

    /// `Sum` over a float column: the running total, which has no second form — a total that leaves
    /// the range over finite input is a named overflow.
    let private floatSum (col: Column) (acc: FloatAcc) : Result<Cell, AggregateError> =
        if acc.Numbers = 0 then Ok Null
        elif acc.AllFinite then finiteOr col "sum" acc.Total
        else Ok(Float acc.Total)

    /// `Mean`: the plain formula, recomputed by `scaledMoments` where it overflowed over finite input.
    /// That recomputation walks the column's numbers again — the one case that kept none — and every
    /// cell was admitted by the pass.
    let private floatMean (col: Column) (acc: FloatAcc) : Result<Cell, AggregateError> =
        if acc.Numbers = 0 then
            Ok Null
        else
            let mean = acc.Total / float acc.Numbers

            if isFiniteFloat mean || not acc.AllFinite then
                Ok(Float mean)
            else
                let xs = ResizeArray<float>()

                for c in Column.toCells col do
                    match admit col c with
                    | Ok cell ->
                        match aggAsNum cell with
                        | Some f -> xs.Add f
                        | None -> ()
                    | Error _ -> ()

                finiteOr col "mean" (fst (scaledMoments xs))

    /// `StdDev`, the POPULATION form, over the kept numbers: the plain second moment, recomputed by
    /// `scaledMoments` where it overflowed over finite input.
    let private floatStdDev (col: Column) (acc: FloatAcc) : Result<Cell, AggregateError> =
        if acc.Numbers = 0 then
            Ok Null
        else
            let n = float acc.Numbers
            let mean = acc.Total / n
            let mutable squares = 0.0

            for x in acc.Kept do
                squares <- squares + (x - mean) * (x - mean)

            let deviation = sqrt (squares / n)

            if isFiniteFloat deviation || not acc.AllFinite then
                Ok(Float deviation)
            else
                finiteOr col "stddev" (snd (scaledMoments acc.Kept))

    /// `Median` over the kept numbers in the float order; an even count halves before it adds where
    /// the plain mid-point overflowed over finite input.
    let private floatMedian (col: Column) (acc: FloatAcc) : Result<Cell, AggregateError> =
        match List.sortWith compareFloat (List.ofSeq acc.Kept) with
        | [] -> Ok Null
        | sorted ->
            let n = List.length sorted
            let mid = n / 2

            if n % 2 = 1 then
                Ok(Float(List.item mid sorted))
            else
                let a = List.item (mid - 1) sorted
                let b = List.item mid sorted
                let plain = (a + b) / 2.0

                if isFiniteFloat plain || not (isFiniteFloat a && isFiniteFloat b) then
                    Ok(Float plain)
                else
                    // Halved first: each half is exact, and their sum is within the range.
                    finiteOr col "median" (a / 2.0 + b / 2.0)

    /// Compute one aggregate over a column with the pinned null/coercion/float semantics (Phase 36) —
    /// the public surface the compute layer's `GroupBy`/`Pivot` *call* (the single source of truth, not
    /// a second copy). Null/NA is skipped; a numeric aggregate (`Sum`/`Mean`/`Median`/`StdDev`) over a
    /// non-numeric column is a named `IncompatibleAggType`; an integer `Sum` overflow is a named
    /// `AggregateOverflow` (Phase 39 no-silent-wrap). `Min`/`Max` order any same-family present cells;
    /// `First`/`Last` keep the first/last cell (a `Null` included). Int sums fold in int64 then range-
    /// check, so the result is host-deterministic. `Float` sums fold left to right from zero.
    /// `CountDistinct` (Phase 101) counts distinct PRESENT values by the canonical `Distinct` token, so
    /// it never depends on a host's float equality.
    ///
    /// A `DecimalType` column is numeric (`0.33.0`). Its `Sum` is EXACT and is a `Decimal`; its
    /// `Min`/`Max` compare exactly; its `Mean`/`Median`/`StdDev` are `float`, as `aggType` declares
    /// for every source type, and are the nearest float to each value — a value past the float
    /// range is a named `AggregateOverflow`, never an infinity.
    ///
    /// EVERY CELL IS ADMITTED FIRST (Phase 299): a present cell whose type does not widen into
    /// `col.Type` (`ColumnType.widens`), or a `Decimal` whose text is not decimal text, is a named
    /// `CellOutsideType` — never truncated, dropped or counted by shape. A `Decimal` cell is read
    /// canonicalised, so `1.50` and `1.5` are one value everywhere below. Numbers ORDER through the
    /// column layer's float order: NaN is one value and sorts last, `-0` equals `0`, so `Min`, `Max`
    /// and `Median` over a column holding a NaN answer the same on every host (`Max` is NaN, `Min`
    /// is not, and `Median` counts NaN at the top).
    ///
    /// ONE PASS (Phase 306). The column is walked once: each cell is admitted and folded into the
    /// one accumulator its aggregate needs, in row order, with no intermediate list of admitted,
    /// present or numeric cells (there were three; `Sum` over 20,000 cells cost some twenty times a
    /// direct loop). The fold order is the order those lists were folded in, so every answer that
    /// was finite is the same value to the bit. The refusals keep their precedence: a cell outside
    /// its column's type anywhere in the column first, then a non-numeric column, then the first
    /// decimal past the float range. `Median` and `StdDev` keep the column's numbers, because a
    /// sort and a second moment need them. Since Phase 388 the pass is `admitAll` and each aggregate
    /// is the one fold record it drives, so the walk is written once and an aggregate's accumulator
    /// is the only state it carries.
    ///
    /// NO FLOAT AGGREGATE ANSWERS AN INFINITY OVER FINITE INPUT (Phase 306). `Median` of
    /// `[1e308; 1e308]`, `Mean` of `[1.7e308; 1.7e308; -1.7e308]` and `StdDev` of `[1e200; -1e200]`
    /// each overflowed an intermediate — a sum, or a square — though the answer is representable.
    /// Each is computed by its plain formula first; where that leaves the float range while every
    /// input was finite, `Median` halves before it adds, and `Mean` and `StdDev` are recomputed by
    /// a scaled Welford recurrence (`scaledMoments`), whose intermediates cannot overflow. A float
    /// `Sum` has no such second form — the running total is the answer — so a total that leaves
    /// the range over finite input is a named `AggregateOverflow`, as an int `Sum` past int32
    /// always was. A column that itself HOLDS a NaN or an infinity is a different matter: the
    /// answer is whatever IEEE arithmetic gives, and that is not an overflow.
    ///
    /// `StdDev` IS THE POPULATION FORM: the square root of the mean squared deviation, dividing by
    /// the count `n`, not the sample form's `n - 1`. One value has a standard deviation of `0`.
    let aggregate (fn: AggFn) (col: Column) : Result<Cell, AggregateError> =
        // The aggregate and the column type are read by PATTERN, never by `=` (Phase 353): a union's
        // `=` is a structural-equality call under Fable, and these tests ran a dozen of them per call
        // and two more per cell — 16% of a node pivot that calls this once per (group, on-value) pair.
        let isNumeric =
            match col.Type with
            | IntType
            | FloatType
            | DecimalType -> true
            | BoolType
            | StringType
            | DateType
            | TimestampType _ -> false
            | Int64Type -> failwith "the frozen copy predates int64 (Phase 893); the differentials draw no int64 column"

        // The one accumulator this aggregate folds into (Phase 388). A numeric aggregate over a
        // non-numeric column folds nothing and is refused once the pass has admitted every cell.
        let fold =
            match fn with
            | WeightedSum
            | WeightedMean
            | WeightedVariance
            | EffectiveN -> passFold (fun _ -> Error(WeightMissing fn))
            | Count -> passFold (fun p -> Ok(Int p.Count))
            | First -> passFold (fun p -> Ok p.First)
            | Last -> passFold (fun p -> Ok p.Last)
            | CountDistinct -> distinctFold ()
            | Min -> extremeFold true
            | Max -> extremeFold false
            | Sum
            | Mean
            | StdDev
            | Median when not isNumeric ->
                passFold (fun _ ->
                    Error(IncompatibleAggType(fn, col.Type, [ IntType; FloatType; DecimalType; Int64Type ])))
            | Sum ->
                match col.Type with
                | DecimalType -> decimalSumFold ()
                | IntType -> intSumFold ()
                | _ -> floatFold col fn false (floatSum col)
            | Mean -> floatFold col fn false (floatMean col)
            | StdDev -> floatFold col fn true (floatStdDev col)
            | Median -> floatFold col fn true (floatMedian col)

        admitAll col fold.Step |> Result.bind fold.Finish

// ---- helpers ----

/// A column of cells that fit its type (Phase 417: `Column.ofCells`, which refuses one that does not).
let private column (name: string) (ty: ColumnType) (cells: Cell list) : Column =
    match Column.ofCells name ty cells with
    | Ok c -> c
    | Error e -> failtestf "column %s did not build: %A" name e

/// Run `f` on a thread with a 1 MB stack and hand back what it returned — the stack the recursive
/// renderers died on at a nesting depth of about 1,400.
let private onOneMegabyteStack (f: unit -> 'T) : 'T =
    let result = ref Unchecked.defaultof<'T>
    let failure: exn option ref = ref None

    let thread =
        Thread(
            (fun () ->
                try
                    result.Value <- f ()
                with e ->
                    failure.Value <- Some e),
            1024 * 1024
        )

    thread.Start()
    thread.Join()

    match failure.Value with
    | Some e -> raise e
    | None -> result.Value

/// A string from its UTF-16 units. A lone surrogate is never written as a `\u` escape in this
/// file: the F# compiler replaces an unpaired surrogate escape in a string literal with U+FFFD, so
/// a literal `"\uD800"` is a well-formed one-character string and tests nothing about ill-formed
/// input. Building the string from `char` values keeps the unit.
let private units (codes: int list) : string =
    String(codes |> List.map char |> Array.ofList)

// Built by a loop, and never compared structurally: equality on a value this deep recurses.
let private nestedArrays (depth: int) (leaf: JVal) : JVal =
    let mutable v = leaf

    for _ in 1..depth do
        v <- JArr [ v ]

    v

let private nestedObjects (depth: int) (leaf: JVal) : JVal =
    let mutable v = leaf

    for _ in 1..depth do
        v <- JObj [ "k", v ]

    v

let private arraysText (depth: int) (leaf: string) =
    String.replicate depth "[" + leaf + String.replicate depth "]"

let private objectsText (depth: int) (leaf: string) =
    String.replicate depth "{\"k\":" + leaf + String.replicate depth "}"

let private allAggregates =
    [ Sum; Mean; Min; Max; Count; Median; StdDev; First; Last; CountDistinct ]

/// An aggregate's answer as text, a float by its BITS — so `-0` and `0`, and two floats one ulp
/// apart, are different answers. Every NaN is one answer: which NaN an operation yields is the
/// processor's, and both folds run the same operations.
let private answer (r: Result<Cell, AggregateError>) : string =
    match r with
    | Ok(Float f) when Double.IsNaN f -> "float nan"
    | Ok(Float f) -> "float bits " + string (BitConverter.DoubleToInt64Bits f)
    | other -> sprintf "%A" other

let private isFinite (f: float) =
    not (Double.IsNaN f || Double.IsInfinity f)

/// The column types the two frozen aggregates above knew: every type but the int64 (Phase 893),
/// which they predate. The differentials draw from these, in `ColumnType.all`'s order, so a seed
/// draws the type it drew before; the int64 aggregates are `ColumnTests`' own. The one pre-int64 answer
/// Phase 893 moved is the numeric list an `IncompatibleAggType` names, so the frozen copies name it as it now is.
let private differentialTypes =
    ColumnType.all |> List.filter (fun t -> t <> Int64Type)

/// A seed-replayable column of any type, as its type and the cells drawn for it: nulls, the float
/// edge values (NaN, both zeroes, an infinity, magnitudes whose sum or square leaves the range, a
/// denormal), ints in float and decimal columns, decimal text canonical and not, a decimal past the
/// float range, and now and then a cell outside the column's type — which, since Phase 417, no
/// column can hold, so the law builds through `Column.ofCells` and meets that cell as a refusal.
let private genColumn (seed: int) : ColumnType * Cell list =
    let mutable st = (uint32 seed * 2654435761u) + 1u

    let next () =
        st <- (st * 1664525u) + 1013904223u
        int (st >>> 1)

    let pick (n: int) = next () % n
    let ty = differentialTypes[pick differentialTypes.Length]

    let floats =
        [| Float 0.0
           Float -0.0
           Float nan
           Float infinity
           Float 1e308
           Float -1e308
           Float 1.7e308
           Float 1e200
           Float -1e200
           Float 1e-320 |]

    let decimals =
        [| "1.5"; "1.50"; "-0"; "0.05"; "12"; "x"; String.replicate 400 "9"; "-3.25" |]

    let cellOf () : Cell =
        if pick 5 = 0 then
            Null
        elif pick 14 = 0 then
            [| Bool true; Float 1.5; Str "x"; Decimal "2" |][pick 4]
        else
            match ty with
            | IntType ->
                if pick 9 = 0 then
                    Int Int32.MaxValue
                else
                    Int(pick 2001 - 1000)
            | FloatType ->
                match pick 4 with
                | 0 -> floats[pick floats.Length]
                | 1 -> Int(pick 100)
                | _ -> Float(float (pick 4000 - 2000) / 8.0)
            | BoolType -> Bool(pick 2 = 0)
            | StringType -> Str(string (pick 5))
            | DateType -> Date(sprintf "2026-01-%02d" (1 + pick 28))
            | TimestampType _ -> Timestamp(sprintf "2026-01-01T00:00:%02dZ" (pick 60))
            | DecimalType ->
                if pick 3 = 0 then
                    Int(pick 50)
                else
                    Decimal decimals[pick decimals.Length]
            | Int64Type -> failwith "differentialTypes holds no int64 (Phase 893)"

    ty, [ for _ in 1 .. pick 9 -> cellOf () ]

/// A seed-replayable TYPED column (Phase 421), built through the typed builders rather than
/// `Column.ofCells`, so it reaches what construction from cells cannot: every column type, each
/// timestamp unit included; an all-true `Mask` beside `AllValid`; a mask shorter or longer than its
/// values (which `Table.validate` refuses, and which `aggregate` must still answer); vectors that are
/// views into a larger array; decimal text that is not canonical or not decimal at all; a null
/// string; a day, an instant or a fraction outside the canonical range — over the values that tell
/// two folds apart: nulls, NaN (two payloads), both zeroes, the infinities, magnitudes whose sum or
/// square leaves the float range, a denormal, and ints at both int32 bounds, whose sums cross them.
let private genTypedColumn (seed: int) : Column =
    let mutable st = (uint32 seed * 2246822519u) + 7u

    let next () =
        st <- (st * 1664525u) + 1013904223u
        int (st >>> 1)

    let pick (n: int) = next () % n
    let ty = differentialTypes[pick differentialTypes.Length]
    let n = if pick 6 = 0 then pick 40 else pick 10
    let lead = if pick 3 = 0 then 1 + pick 3 else 0

    // A view of `n` elements after `lead` of the array's own: the backing array is longer than the
    // vector wherever `lead` is not zero.
    let view (draw: unit -> 'T) : Vector<'T> =
        Vector.slice lead n (Vector.adopt (Array.init (lead + n) (fun _ -> draw ())))

    let validity =
        match pick 6 with
        | 0
        | 1 -> AllValid
        | 2 -> Mask(Vector.adopt (Array.init (max 0 (n + pick 5 - 2)) (fun _ -> pick 4 <> 0)))
        | 3 -> Mask(view (fun () -> true))
        | _ -> Mask(view (fun () -> pick 4 <> 0))

    let ints =
        [| Int32.MaxValue
           Int32.MinValue
           Int32.MaxValue - 1
           Int32.MinValue + 1
           1
           -1
           0 |]

    let floats =
        [| 0.0
           -0.0
           nan
           BitConverter.Int64BitsToDouble 0x7FF8000000000123L
           infinity
           -infinity
           1e308
           -1e308
           1.7e308
           1e200
           -1e200
           1e-320 |]

    let strs = [| ""; "a"; "b"; "B"; "ab"; "é"; "null" |]

    let decimals =
        [| "1.5"
           "1.50"
           "-0"
           "0.05"
           "12"
           "-3.25"
           "0"
           "007.10"
           String.replicate 400 "9" |]

    match ty with
    | IntType ->
        Column.ofInts
            "c"
            (view (fun () ->
                if pick 2 = 0 then
                    ints[pick ints.Length]
                else
                    pick 2001 - 1000))
            validity
    | FloatType ->
        Column.ofFloats
            "c"
            (view (fun () ->
                if pick 3 = 0 then
                    floats[pick floats.Length]
                else
                    float (pick 4000 - 2000) / 8.0))
            validity
    | BoolType -> Column.ofBools "c" (view (fun () -> pick 2 = 0)) validity
    | StringType -> Column.ofStrs "c" (view (fun () -> if pick 25 = 0 then null else strs[pick strs.Length])) validity
    | DateType ->
        Column.ofDates
            "c"
            (view (fun () ->
                match pick 20 with
                | 0 -> TemporalText.MinDay - 1 + pick 2
                | 1 -> TemporalText.MaxDay + pick 2
                | _ -> 20400 + pick 30))
            validity
    | TimestampType unit ->
        let scale = TimeUnit.scale unit

        let seconds =
            view (fun () ->
                match pick 25 with
                | 0 -> 1767225600.5
                | 1 -> TemporalText.maxSecond + 1.0
                | _ -> 1767225600.0 + float (pick 40))

        let fraction =
            match pick 4 with
            | 0 -> None
            | 1 -> Some(Vector.adopt (Array.init (max 0 (n - 1)) (fun _ -> pick scale)))
            | _ ->
                Some(
                    view (fun () ->
                        if pick 30 = 0 then
                            scale
                        else
                            (if pick 2 = 0 then 0 else pick scale))
                )

        // From the union case: `Column.ofTimestamps` refuses this storage since Phase 431, and the
        // case is the route that can still hold it.
        { Name = "c"
          Data = Timestamps(unit, seconds, fraction, validity) }
    | DecimalType ->
        Column.ofDecimals "c" (view (fun () -> if pick 40 = 0 then "x" else decimals[pick decimals.Length])) validity
    | Int64Type -> failwith "differentialTypes holds no int64 (Phase 893)"

/// Two aggregate answers are the SAME answer: equal, with a float compared by its BITS — so `-0`
/// and `0`, and two floats one ulp apart, are different answers. A float the column HOLDS and the
/// aggregate hands back (`Min`, `Max`, `First`, `Last`) is compared to its NaN payload, which is
/// what tells the first of two equal values from the last. A float the aggregate COMPUTES is a NaN
/// whatever its payload: which NaN an addition of two NaNs yields is the processor's, and the JIT
/// may order a commutative operand pair either way (a Release build did, on .NET, for both folds).
let private sameAnswer (fn: AggFn) (a: Result<Cell, AggregateError>) (b: Result<Cell, AggregateError>) : bool =
    match a, b with
    | Ok(Float x), Ok(Float y) ->
        let held =
            match fn with
            | Min
            | Max
            | First
            | Last -> true
            | Sum
            | Mean
            | Count
            | Median
            | StdDev
            | CountDistinct
            | WeightedSum
            | WeightedMean
            | WeightedVariance
            | EffectiveN -> false

        BitConverter.DoubleToInt64Bits x = BitConverter.DoubleToInt64Bits y
        || (not held && Double.IsNaN x && Double.IsNaN y)
    | _ -> a = b

/// FNV-1a over any sequence of units, in 64-bit arithmetic reduced mod 2^32 — a reference that
/// shares no line with `Hash.fnv1a`'s split multiply.
let private fnvOver (units: seq<uint32>) : string =
    let mutable h = 2166136261UL

    for u in units do
        h <- ((h ^^^ uint64 u) * 16777619UL) % 4294967296UL

    (uint32 h).ToString "x8"

[<Tests>]
let tests =
    testList
        "Totality (Phase 306)"
        [
          // ---- the renderers against the stack ----

          testCase "a value 10,000 deep renders through every renderer on a 1 MB stack"
          <| fun _ ->
              // 1,400 is the depth the recursive renderers died at; 10,000 is the phase's bound.
              for depth in [ 1400; 10000 ] do
                  let rendered =
                      onOneMegabyteStack (fun () ->
                          let arrays = nestedArrays depth (JInt 1)
                          let objects = nestedObjects depth (JInt 1)

                          [ "Json.render arrays", Ok(Json.render arrays), arraysText depth "1"
                            "Canonical.write Rendering.CrossHost arrays",
                            Ok(Canonical.write Rendering.CrossHost arrays),
                            arraysText depth "1"
                            "Canonical.write Rendering.Declared arrays",
                            Ok(Canonical.write Rendering.Declared arrays),
                            arraysText depth "1"
                            "Json.tryRender arrays", Json.tryRender arrays, arraysText depth "1"
                            "Canonical.tryWrite Rendering.CrossHost arrays",
                            Canonical.tryWrite Rendering.CrossHost arrays,
                            arraysText depth "1"
                            "Json.render objects", Ok(Json.render objects), objectsText depth "1"
                            "Canonical.write Rendering.CrossHost objects",
                            Ok(Canonical.write Rendering.CrossHost objects),
                            objectsText depth "1"
                            "Canonical.write Rendering.Declared objects",
                            Ok(Canonical.write Rendering.Declared objects),
                            objectsText depth "1"
                            "Json.tryRender objects", Json.tryRender objects, objectsText depth "1"
                            "Canonical.tryWrite Rendering.CrossHost objects",
                            Canonical.tryWrite Rendering.CrossHost objects,
                            objectsText depth "1" ])

                  for (name, got, expected) in rendered do
                      Expect.isTrue (got = Ok expected) (sprintf "%s at depth %d" name depth)

          testCase "… and the guarded renderers name a fault at the bottom of it rather than dying"
          <| fun _ ->
              let nonFinite, illFormed, jsonNonFinite =
                  onOneMegabyteStack (fun () ->
                      Canonical.tryWrite Rendering.CrossHost (nestedArrays 10000 (JFloat nan)),
                      Canonical.tryWrite Rendering.CrossHost (nestedObjects 10000 (JStr(units [ 0xD800 ]))),
                      Json.tryRender (nestedArrays 10000 (JFloat infinity)))

              match nonFinite with
              | Error m ->
                  Expect.stringContains m "NaN at $[0][0]" "the non-finite float is named with its path"

                  Expect.equal
                      m.Length
                      ("non-finite float has no canonical rendering of its own: NaN at $".Length
                       + 30000)
                      "and the path is the whole path"
              | Ok _ -> failtest "a NaN 10,000 deep was rendered"

              match illFormed with
              | Error m ->
                  Expect.stringContains m "a string holds the unpaired surrogate U+D800 at unit 0 at $[\"k\"]" "named"
              | Ok _ -> failtest "a lone surrogate 10,000 deep was rendered"

              // Phase 520: Json.tryRender refuses through THE guard, in its one sentence — the class and
              // the whole path, where it used to name the token alone
              match jsonNonFinite with
              | Error m ->
                  Expect.equal
                      m
                      ("non-finite float has no canonical rendering of its own: Infinity at $"
                       + String.replicate 10000 "[0]")
                      "the guard's sentence: its class, its token and its whole path"
              | Ok _ -> failtest "an Infinity 10,000 deep was rendered"

          testCase "the text of a value nested past the parse cap is refused by name, not by the stack"
          <| fun _ ->
              let kind =
                  onOneMegabyteStack (fun () ->
                      match Json.read ReadOptions.strict (Json.render (nestedArrays 10000 (JInt 1))) with
                      | Error(JsonRefusal.LimitExceeded b) -> Some b.Limit
                      | Error(JsonRefusal.Malformed _)
                      | Ok _ -> None)

              Expect.equal kind (Some JsonLimit.Depth) "the read side's cap answers, as the depth bound"

          // ---- ill-formed UTF-16, wherever a digest depends on it ----

          testCase "the two documents that shared a digest no longer do, because one is refused"
          <| fun _ ->
              // The units D801 D800 encoded as the four bytes of U+10000 until Phase 290, so a document
              // holding them under `k` and one holding U+10000 there parsed to two values with one digest.
              let illFormed = units [ 0xD801; 0xD800 ]
              let astral = "\U00010000"

              Expect.isError (Json.parse ("{\"k\":\"" + illFormed + "\"}")) "the parser refuses the ill-formed one"

              Expect.equal
                  (Json.parse ("{\"k\":\"" + astral + "\"}"))
                  (Ok(JObj [ "k", JStr astral ]))
                  "and reads the other"

              match Canonical.tryWrite Rendering.CrossHost (JObj [ "k", JStr illFormed ]) with
              | Error m ->
                  Expect.equal
                      m
                      "ill-formed string has no canonical rendering of its own: a string holds the unpaired surrogate U+D801 at unit 0 at $[\"k\"]"
                      "the guarded canonical render refuses it, by path"
              | Ok s -> failtestf "rendered %s" s

              let good = JObj [ "k", JStr astral ]

              Expect.equal
                  (Canonical.tryWrite Rendering.CrossHost good)
                  (Ok(Canonical.write Rendering.CrossHost good))
                  "a well-formed value is exactly render"

              Expect.equal
                  (Hash.trySha256Hex illFormed)
                  (Error({ Index = 0; Unit = 0xD801 }: IllFormedUtf16))
                  "the guarded digest refuses it"

              Expect.equal
                  (Hash.trySha256Hex astral)
                  (Ok(Hash.sha256Hex astral))
                  "and is sha256Hex over a well-formed string"

              Expect.equal (Hash.tryUtf8Bytes astral) (Ok(Hash.utf8Bytes astral)) "as the guarded encoder is utf8Bytes"

              // The unguarded path still answers, and says why it is not injective: replacement
              // gives the ill-formed string the bytes of two U+FFFD.
              Expect.equal
                  (Hash.sha256Hex illFormed)
                  (Hash.sha256Hex "��")
                  "the unguarded digest keeps the platform's second pre-image"

          testCase
              "a member key is held to the rule, a non-finite float is named first, and the scan is in document order"
          <| fun _ ->
              match Canonical.tryWrite Rendering.CrossHost (JObj [ units [ 0xDC00 ], JStr(units [ 0xD800 ]) ]) with
              | Error m ->
                  Expect.stringContains
                      m
                      "a member key holds the unpaired surrogate U+DC00 at unit 0"
                      "the key, before its value"
              | Ok s -> failtestf "rendered %s" s

              let lone = JArr [ JStr "ok"; JStr("a" + units [ 0xD83D ]) ]

              Expect.equal
                  (Json.firstRenderFault false lone)
                  (Some
                      { Class = RenderFaultClass.IllFormedString
                        Path = "$[1]"
                        Detail = "a string holds the unpaired surrogate U+D83D at unit 1" })
                  "the guard names the class, the path and the unit"

              Expect.equal
                  (Json.tryRender lone)
                  (Error(RenderFault.describe (Option.get (Json.firstRenderFault false lone))))
                  "the refusal is the guard's fault, in its one sentence"

              Expect.equal
                  (Canonical.tryWrite (Rendering.ofProfile EncodingProfile.current) lone)
                  (Json.tryRender lone)
                  "and the current profile's rendering refuses it alike"

              match Json.tryRender lone with
              | Error m ->
                  Expect.equal
                      m
                      "ill-formed string has no canonical rendering of its own: a string holds the unpaired surrogate U+D83D at unit 1 at $[1]"
                      "Json.tryRender refuses it too, in the guard's one sentence"
              | Ok s -> failtestf "rendered %s" s

              match Canonical.tryWrite Rendering.CrossHost (JArr [ JStr(units [ 0xD800 ]); JFloat nan ]) with
              | Error m -> Expect.stringContains m "NaN at $[1]" "a non-finite float keeps the refusal it always had"
              | Ok s -> failtestf "rendered %s" s

              Expect.equal
                  (Json.firstIllFormedString (
                      JArr
                          [ JArr [ JStr(units [ 0xD83D; 0xDE00 ]) ]
                            JObj [ "a", JStr(units [ 0xDE00 ]) ] ]
                  ))
                  (Some("$[1][\"a\"]", "a string holds the unpaired surrogate U+DE00 at unit 0"))
                  "a pair is a character; the first unpaired unit in document order is the finding"

          testCase "well-formedness is the strict platform encoder's, over every unit and every boundary pair"
          <| fun _ ->
              // An INDEPENDENT oracle: .NET's UTF-8 encoder with throwOnInvalidBytes refuses exactly
              // the strings that have no code points.
              let strict = Text.UTF8Encoding(false, true)

              let strictBytes (s: string) : byte[] option =
                  try
                      Some(strict.GetBytes s)
                  with :? Text.EncoderFallbackException ->
                      None

              let check (s: string) =
                  let expected = strictBytes s
                  Expect.equal (Json.isWellFormedUtf16 s) expected.IsSome (sprintf "Json.isWellFormedUtf16 %A" s)

                  match Hash.tryUtf8Bytes s, expected with
                  | Ok got, Some bytes -> Expect.equal got bytes (sprintf "the bytes of %A" s)
                  | Error bad, None ->
                      Expect.equal (Some bad.Index) (Json.firstIllFormedUnit s) (sprintf "the two scans agree on %A" s)
                      Expect.equal bad.Unit (int s[bad.Index]) "and the unit is the one at that index"
                  | got, _ -> failtestf "tryUtf8Bytes %A = %A against the strict encoder's %A" s got expected

              for u in 0..0xFFFF do
                  check (string (char u))

              let boundary = [ 0x41; 0xD7FF; 0xD800; 0xDBFF; 0xDC00; 0xDFFF; 0xE000; 0xFFFF ]

              for a in boundary do
                  for b in boundary do
                      check (String([| char a; char b |]))

                      for c in boundary do
                          check (String([| char a; char b; char c |]))

          // ---- the aggregates against the float range ----

          testCase "the one-pass fold answers what the three-list fold answered, to the bit, for every aggregate"
          <| fun _ ->
              let mutable agreed = 0
              let mutable rescued = 0
              let mutable refused = 0

              for seed in 1..6000 do
                  let ty, cells = genColumn seed

                  match Column.ofCells "c" ty cells with
                  | Error(TypeMismatch("c", t, tag)) when t = ty ->
                      // A cell outside the column's type (Phase 417): construction refuses it, where
                      // the fold refused it at `admit`. The differential stays honest by asking the
                      // old fold about the same cells: it must have refused every aggregate, naming
                      // that cell — or, in a decimal column, an EARLIER decimal text that is not
                      // decimal, which it met first and `ofCells` holds as found.
                      let old: Before.CellColumn = { Name = "c"; Type = ty; Cells = cells }

                      for fn in allAggregates do
                          // An agreement like any other: the old fold refused where construction does.
                          agreed <- agreed + 1
                          refused <- refused + 1

                          match Before.aggregateCells fn old with
                          | Error(CellOutsideType("c", t', cell)) when
                              t' = ty
                              && (cell = tag || (ty = DecimalType && cell.StartsWith "decimal text '"))
                              ->
                              ()
                          | other ->
                              failtestf
                                  "seed %d, %A over %A %A: ofCells refused %s, the old fold answered %A"
                                  seed
                                  fn
                                  ty
                                  cells
                                  tag
                                  other
                  | Error e -> failtestf "seed %d: ofCells %A %A refused with %A" seed ty cells e
                  | Ok col ->
                      let inputsFinite =
                          Column.toCells col
                          |> List.forall (fun c ->
                              match c with
                              | Float f -> isFinite f
                              | _ -> true)

                      for fn in allAggregates do
                          let before = Before.aggregate fn col
                          let after = Column.aggregate fn col

                          match before with
                          | Ok(Float f) when inputsFinite && not (isFinite f) ->
                              // The one place the two are MEANT to differ: the old fold answered an
                              // infinity (or a NaN built from two) over finite input.
                              rescued <- rescued + 1

                              match after with
                              | Ok(Float g) when isFinite g -> ()
                              | Error(AggregateOverflow _) -> ()
                              | other -> failtestf "seed %d, %A over %A: was %A, is %A" seed fn col before other
                          | _ ->
                              agreed <- agreed + 1

                              if answer before <> answer after then
                                  failtestf "seed %d, %A over %A: was %A, is %A" seed fn col before after

              Expect.isGreaterThan agreed 50000 "the differential compared a real population"
              Expect.isGreaterThan rescued 20 "and the pool reached the overflow the phase is about"
              Expect.isGreaterThan refused 5000 "and the cells outside the type, refused at construction"

          testCase
              "the loop over the typed vector answers what the cell walk answered, to the bit, refusals included (Phase 421)"
          <| fun _ ->
              let mutable compared = 0
              let mutable outside = 0
              let mutable incompatible = 0
              let mutable overflow = 0
              let mutable negativeZero = 0
              let mutable nans = 0
              let types = Collections.Generic.HashSet<string>()

              let compare (label: string) (seed: int) (col: Column) =
                  for fn in allAggregates do
                      let before = CellWalk.aggregate fn col
                      let after = Column.aggregate fn col
                      compared <- compared + 1

                      match before with
                      | Error(CellOutsideType _) -> outside <- outside + 1
                      | Error(IncompatibleAggType _) -> incompatible <- incompatible + 1
                      | Error(AggregateOverflow _) -> overflow <- overflow + 1
                      | Ok(Float f) when Double.IsNaN f -> nans <- nans + 1
                      | Ok(Float f) when BitConverter.DoubleToInt64Bits f = Int64.MinValue ->
                          negativeZero <- negativeZero + 1
                      | _ -> ()

                      if not (sameAnswer fn before after) then
                          failtestf
                              "%s seed %d, %A over %A: the cell walk answered %A, the typed loop %A"
                              label
                              seed
                              fn
                              col
                              before
                              after

              for seed in 1..20000 do
                  let col = genTypedColumn seed
                  types.Add(ColumnType.tag col.Type) |> ignore
                  compare "typed" seed col

              // ... and the columns built from cells, as every consumer that has not moved builds them.
              for seed in 1..6000 do
                  let ty, cells = genColumn seed

                  match Column.ofCells "c" ty cells with
                  | Ok col -> compare "cells" seed col
                  | Error _ -> ()

              Expect.equal types.Count differentialTypes.Length "every column type, each timestamp unit, was drawn"
              Expect.isGreaterThan compared 240000 "the differential compared a real population"
              Expect.isGreaterThan outside 3000 "a decimal text that is not decimal, refused by name"
              Expect.isGreaterThan incompatible 10000 "a numeric aggregate over a non-numeric column"
              Expect.isGreaterThan overflow 500 "an int32 sum past either bound, and a float past the range"
              Expect.isGreaterThan negativeZero 50 "-0 answered as itself, where the order cannot tell it from 0"
              Expect.isGreaterThan nans 500 "NaN answered with its own payload"

          testCase "a day or an instant past the canonical range keeps the rendered text's answer (Phase 612)"
          <| fun _ ->
              let same (what: string) (col: Column) =
                  for fn in [ Min; Max; CountDistinct; First; Last ] do
                      Expect.equal (Column.aggregate fn col) (CellWalk.aggregate fn col) (sprintf "%s, %A" what fn)

              // Text order and day order disagree past four digits: `10000-01-01` sorts before `2026-01-01`.
              let day2026 = TemporalText.daysOfCivil 2026 1 1
              let pastRange = TemporalText.MaxDay + 1
              let dates = Column.ofDates "d" (Vector.ofArray [| day2026; pastRange |]) AllValid
              Expect.equal (Column.aggregate Max dates) (Ok(Date "2026-01-01")) "Max is the text order's greatest"
              Expect.equal (Column.aggregate Min dates) (Ok(Date "10000-01-01")) "Min is the text order's least"
              same "a day past the range" dates

              let inRange =
                  Column.ofDates "d" (Vector.ofArray [| day2026; TemporalText.MaxDay; TemporalText.MinDay |]) AllValid

              Expect.equal (Column.aggregate Max inRange) (Ok(Date "9999-12-31")) "in range, the day order"
              same "days in range" inRange

              // A half second renders as its whole second, so the two rows are one value.
              let second = 1767225600.0

              let halves =
                  { Name = "t"
                    Data = Timestamps(TimeUnit.Milliseconds, Vector.ofArray [| second; second + 0.5 |], None, AllValid) }

              Expect.equal
                  (Column.aggregate CountDistinct halves)
                  (Ok(Int 1))
                  "a half second is its whole second's text"

              same "a second that is not whole" halves

              // A fraction of the unit's scale renders as a tenth, the text of the fraction 100.
              let scale =
                  { Name = "t"
                    Data =
                      Timestamps(
                          TimeUnit.Milliseconds,
                          Vector.ofArray [| second; second |],
                          Some(Vector.ofArray [| 1000; 100 |]),
                          AllValid
                      ) }

              Expect.equal (Column.aggregate CountDistinct scale) (Ok(Int 1)) "the fraction 1000 is the text of 100"
              same "a fraction of the unit's scale" scale

              // In range, the second and then the fraction, `-0` the same second as `0`.
              let instants =
                  { Name = "t"
                    Data =
                      Timestamps(
                          TimeUnit.Milliseconds,
                          Vector.ofArray [| 0.0; -0.0; second; second; TemporalText.minSecond |],
                          Some(Vector.ofArray [| 0; 0; 5; 50; 0 |]),
                          AllValid
                      ) }

              Expect.equal (Column.aggregate CountDistinct instants) (Ok(Int 4)) "-0 and 0 are one instant"

              Expect.equal
                  (Column.aggregate Max instants)
                  (Ok(Timestamp "2026-01-01T00:00:00.05Z"))
                  "the fraction 50 after the fraction 5"

              same "instants in range" instants

              let bools = Column.ofBools "b" (Vector.ofArray [| false; true; false |]) AllValid
              Expect.equal (Column.aggregate Max bools) (Ok(Bool true)) "a bool's Max"
              Expect.equal (Column.aggregate CountDistinct bools) (Ok(Int 2)) "a bool's distinct values"
              same "bools" bools

          testCase "Max over an in-range timestamp column renders only its answer (Phase 612)"
          <| fun _ ->
              let n = 100000

              let col =
                  Column.ofTimestamps
                      "t"
                      TimeUnit.Milliseconds
                      (Vector.ofArray (Array.init n (fun i -> 1767225600.0 + float (i % 86400))))
                      (Some(Vector.ofArray (Array.init n (fun i -> i % 1000))))
                      AllValid

              Column.aggregate Max col |> ignore
              let before = GC.GetAllocatedBytesForCurrentThread()
              let answer = Column.aggregate Max col
              let allocated = GC.GetAllocatedBytesForCurrentThread() - before
              Expect.equal answer (Ok(Timestamp "2026-01-01T23:59:59.399Z")) "the greatest instant"
              // Rendering a cell per row allocated about 600 bytes a row (60 MB here) before Phase 612.
              Expect.isLessThan allocated 65536L "no cell or text per row"

          testCase "an int Sum is exact past 2^22 rows, where a float total alone would round (Phase 421)"
          <| fun _ ->
              // 2^22 + 3 rows of int32's maximum: past 2^53 / (2^31 - 1) rows a single float total
              // rounds, so the run of 2^22 rows the typed loop folds as floats must hand over to the
              // int64 total for the refusal to name the exact sum.
              let n = 4194304 + 3

              let col =
                  Column.ofInts "big" (Vector.adopt (Array.create n Int32.MaxValue)) AllValid

              let exact = int64 n * int64 Int32.MaxValue

              Expect.equal
                  (Column.aggregate Sum col)
                  (Error(AggregateOverflow("sum overflowed int32: " + string exact)))
                  "names the exact int64 sum"

              Expect.equal (Column.aggregate Sum col) (CellWalk.aggregate Sum col) "and the cell walk's answer"

              let back =
                  Column.ofInts
                      "back"
                      (Vector.adopt (Array.init n (fun i -> if i % 2 = 0 then Int32.MaxValue else -Int32.MaxValue)))
                      AllValid

              Expect.equal
                  (Column.aggregate Sum back)
                  (Ok(Int Int32.MaxValue))
                  "a total that returns into range is exact"


          testCase "the probes that answered an infinity answer the value, and a float Sum past the range is named"
          <| fun _ ->
              let floats (xs: float list) =
                  column "f" FloatType (xs |> List.map Float)

              let near (expected: float) (r: Result<Cell, AggregateError>) (label: string) =
                  match r with
                  | Ok(Float f) when isFinite f && abs (f - expected) <= abs expected * 1e-15 -> ()
                  | other -> failtestf "%s: expected about %g, got %A" label expected other

              Expect.equal
                  (Column.aggregate Median (floats [ 1e308; 1e308 ]))
                  (Ok(Float 1e308))
                  "Median halves before it adds"

              near (1.7e308 / 3.0) (Column.aggregate Mean (floats [ 1.7e308; 1.7e308; -1.7e308 ])) "Mean"
              near 1e200 (Column.aggregate StdDev (floats [ 1e200; -1e200 ])) "StdDev"
              near 0.0 (Column.aggregate StdDev (floats [ 1.7e308; 1.7e308 ])) "StdDev of two equal values at the edge"

              for xs in [ [ 1e308; 1e308 ]; [ 1.7e308; 1.7e308; -1.7e308 ] ] do
                  match Column.aggregate Sum (floats xs) with
                  | Error(AggregateOverflow m) -> Expect.equal m "f: sum overflowed the float range" "named"
                  | other -> failtestf "Sum %A = %A" xs other

              // A column that HOLDS a non-finite value is not an overflow: IEEE answers.
              Expect.equal
                  (Column.aggregate Sum (floats [ infinity; 1.0 ]))
                  (Ok(Float infinity))
                  "an infinity in is an infinity out"

              match Column.aggregate Mean (floats [ nan; 1.0 ]) with
              | Ok(Float f) -> Expect.isTrue (Double.IsNaN f) "a NaN in is a NaN out"
              | other -> failtestf "Mean = %A" other

          testCase "StdDev is the population form"
          <| fun _ ->
              let col =
                  column "f" FloatType ([ 2.0; 4.0; 4.0; 4.0; 5.0; 5.0; 7.0; 9.0 ] |> List.map Float)

              Expect.equal
                  (Column.aggregate StdDev col)
                  (Ok(Float 2.0))
                  "divides by n: the sample form would give 2.138…"

              Expect.equal
                  (Column.aggregate StdDev (column "f" FloatType [ Float 3.0 ]))
                  (Ok(Float 0.0))
                  "one value deviates by nothing"

          testCase "StdDev of values whose squared deviations fall below the normal range is the value, not zero"
          <| fun _ ->
              let floats (xs: float list) =
                  column "f" FloatType (xs |> List.map Float)

              let near (expected: float) (r: Result<Cell, AggregateError>) (label: string) =
                  match r with
                  | Ok(Float f) when abs (f - expected) <= abs expected * 1e-15 -> ()
                  | other -> failtestf "%s: expected about %g, got %A" label expected other

              near 1e-200 (Column.aggregate StdDev (floats [ 1e-200; 3e-200 ])) "two values a squared deviation loses"
              near 1e-160 (Column.aggregate StdDev (floats [ 1e-160; 3e-160 ])) "squares in the subnormal range"
              near 5e-321 (Column.aggregate StdDev (floats [ 0.0; 1e-320 ])) "a subnormal spread"
              near 2e-300 (Column.aggregate StdDev (floats [ -2e-300; 2e-300; 2e-300; -2e-300 ])) "four values"

              near
                  1e-200
                  (Column.aggregate
                      StdDev
                      (column
                          "d"
                          DecimalType
                          [ Decimal("0." + String.replicate 199 "0" + "1")
                            Decimal("0." + String.replicate 199 "0" + "3") ]))
                  "a decimal column reads its values at their nearest float"

              Expect.equal
                  (Column.aggregate StdDev (floats [ 1e-200; 1e-200; 1e-200 ]))
                  (Ok(Float 0.0))
                  "equal values deviate by nothing"

              Expect.equal
                  (answer (Column.aggregate StdDev (floats [ -0.0; -0.0 ])))
                  (answer (Ok(Float 0.0)))
                  "-0 deviates by +0"

          testCase
              "StdDev and the effective n answer the bits they answered wherever the plain formula stayed in the normal range"
          <| fun _ ->
              let minNormal = BitConverter.Int64BitsToDouble 0x0010000000000000L
              let rng = Random 20261217

              // A magnitude anywhere in the float range, the subnormals included: a significand in
              // [1, 2) times two to an exponent drawn whole, built by doubling and halving, which is exact
              // until the last step into the subnormals.
              let magnitude () =
                  let mutable x = 1.0 + rng.NextDouble()
                  let e = rng.Next(-1074, 1024)

                  for _ in 1 .. abs e do
                      x <- if e > 0 then x * 2.0 else x * 0.5

                  x

              // A cluster of values about one magnitude: equal values, values one step apart, values
              // spread across a few times the magnitude, and now and then a far value or a non-finite one.
              let draw () =
                  let n = 1 + rng.Next 9
                  let m = magnitude ()

                  [ for _ in 1..n ->
                        match rng.Next 12 with
                        | 0 -> m
                        | 1 -> BitConverter.Int64BitsToDouble(BitConverter.DoubleToInt64Bits m + int64 (rng.Next 3))
                        | 2 -> -m
                        | 3 -> magnitude ()
                        | 4 when rng.Next 20 = 0 -> [| nan; infinity; -infinity; 0.0; -0.0 |][rng.Next 5]
                        | _ -> m * (rng.NextDouble() * 8.0 - 4.0) ]

              // The answer the plain formula gives over the values doubled or halved into the middle of
              // the range, brought back: the reference a rescued answer is held near.
              let rescaledPlain (formula: float list -> float) (back: bool) (xs: float list) =
                  let top = xs |> List.map abs |> List.max
                  let mutable k = 0
                  let mutable t = top

                  while t > 0.0 && t < 1.0 do
                      t <- t * 2.0
                      k <- k + 1

                  while t >= 2.0 do
                      t <- t * 0.5
                      k <- k - 1

                  let scaled =
                      xs
                      |> List.map (fun x ->
                          let mutable y = x

                          for _ in 1 .. abs k do
                              y <- if k > 0 then y * 2.0 else y * 0.5

                          y)

                  let mutable r = formula scaled

                  if back then
                      for _ in 1 .. abs k do
                          r <- if k > 0 then r * 0.5 else r * 2.0

                  r

              // Near the reference: within a relative 1e-13, or, where the spread is at the last place of
              // the values themselves and no formula resolves it, within a few of those places.
              let near (xs: float list) (expected: float) (got: float) =
                  let top = xs |> List.map abs |> List.max

                  abs (got - expected)
                  <= abs expected * 1e-13
                     + float xs.Length * 4.0 * 2.220446049250313e-16 * top
                     + 5e-324

              // The StdDev formula as it stood: the mean, the squared deviations added left to right.
              let plainStdDev (xs: float list) =
                  let n = float xs.Length
                  let mean = List.fold (+) 0.0 xs / n
                  sqrt (List.fold (fun acc x -> acc + (x - mean) * (x - mean)) 0.0 xs / n)

              let plainMeanSquare (xs: float list) =
                  let n = float xs.Length
                  let mean = List.fold (+) 0.0 xs / n
                  List.fold (fun acc x -> acc + (x - mean) * (x - mean)) 0.0 xs / n

              // The form the overflow took, as it stood: a Welford recurrence over the values halved
              // until the largest magnitude is at most one.
              let welfordHalved (xs: float list) =
                  let maxAbs = xs |> List.map abs |> List.max
                  let mutable scale = 1.0

                  while maxAbs * scale > 1.0 do
                      scale <- scale * 0.5

                  let mutable mean = 0.0
                  let mutable m2 = 0.0
                  let mutable k = 0

                  for x in xs do
                      k <- k + 1
                      let y = x * scale
                      let d = y - mean
                      mean <- mean + d / float k
                      m2 <- m2 + d * (y - mean)

                  sqrt (m2 / float k) / scale

              let before (xs: float list) : Result<Cell, AggregateError> =
                  let plain = plainStdDev xs

                  if isFinite plain || not (List.forall isFinite xs) then
                      Ok(Float plain)
                  else
                      let s = welfordHalved xs

                      if isFinite s then
                          Ok(Float s)
                      else
                          Error(AggregateOverflow "f: stddev overflowed the float range")

              let mutable kept = 0
              let mutable rescued = 0
              let mutable moved = 0

              for _ in 1..200000 do
                  let xs = draw ()
                  let after = Column.aggregate StdDev (column "f" FloatType (xs |> List.map Float))
                  let plain = plainStdDev xs

                  if not (List.forall isFinite xs && isFinite plain && plainMeanSquare xs < minNormal) then
                      // A value not finite, the overflow the halved form always took, or the normal range:
                      // the answer it gave, to the bit.
                      kept <- kept + 1

                      if answer after <> answer (before xs) then
                          failtestf "StdDev %A: was %A, is %A" xs (before xs) after
                  else
                      rescued <- rescued + 1
                      let expected = rescaledPlain plainStdDev true xs

                      match after with
                      | Ok(Float g) when near xs expected g ->
                          if answer after <> answer (Ok(Float plain)) then
                              moved <- moved + 1

                              // Only an answer that was not the formula's own moves.
                              if answer (Ok(Float plain)) = answer (Ok(Float expected)) then
                                  failtestf "StdDev %A: the answer %g was the formula's, and moved to %g" xs plain g
                      | other -> failtestf "StdDev %A: expected about %g, got %A" xs expected other

              Expect.isGreaterThan kept 80000 "the normal range was drawn"
              Expect.isGreaterThan rescued 20000 "and the values whose squares leave it"
              Expect.isGreaterThan moved 10000 "and the answers the fix moves"

              // The effective n as it stood: (Σw · Σw) / Σw², a refusal where it was not finite.
              let plainEffective (ws: float list) =
                  let sw = List.fold (+) 0.0 ws
                  let sww = List.fold (fun acc w -> acc + w * w) 0.0 ws
                  sw, sww, (sw * sw) / sww

              let mutable keptN = 0
              let mutable rescuedN = 0

              for _ in 1..200000 do
                  let ws = draw () |> List.filter isFinite |> List.map abs

                  if not ws.IsEmpty then
                      let values = column "x" FloatType (ws |> List.map (fun _ -> Float 1.0))
                      let weights = column "w" FloatType (ws |> List.map Float)
                      let after = Column.aggregateWeighted EffectiveN values weights
                      let sw, sww, plain = plainEffective ws

                      if sw = 0.0 then
                          Expect.equal after (Ok Null) "weights summing to zero"
                      elif sww >= minNormal && isFinite (sw * sw) then
                          keptN <- keptN + 1

                          if answer after <> answer (Ok(Float plain)) then
                              failtestf "EffectiveN %A: was %g, is %A" ws plain after
                      else
                          rescuedN <- rescuedN + 1

                          let expected = rescaledPlain (fun s -> let _, _, a = plainEffective s in a) false ws

                          match after with
                          | Ok(Float g) when abs (g - expected) <= expected * 1e-13 ->
                              if isFinite plain && plain = expected && g <> plain then
                                  failtestf "EffectiveN %A: the answer %g was the formula's, and moved to %g" ws plain g
                          | other -> failtestf "EffectiveN %A: expected about %g, got %A" ws expected other

              Expect.isGreaterThan keptN 80000 "the normal range was drawn"
              Expect.isGreaterThan rescuedN 20000 "and the weights whose squares or total leave it"

          testCase "the refusals keep their precedence in one pass"
          <| fun _ ->
              let huge = String.replicate 400 "9"

              // A cell outside the type outranks everything an aggregate could say: since Phase 417
              // it is refused at construction, before any aggregate runs — so a later `Float` in a
              // decimal column still outranks an earlier decimal past the float range.
              match Column.ofCells "m" DecimalType [ Decimal huge; Float 1.0 ] with
              | Error(TypeMismatch("m", DecimalType, "float")) -> ()
              | other -> failtestf "a later cell outside the type outranks an earlier decimal past the range: %A" other

              match
                  Column.aggregate Mean (column "m" DecimalType [ Decimal "1"; Decimal huge; Decimal(huge + "9") ])
              with
              | Error(AggregateOverflow m) ->
                  Expect.stringContains
                      m
                      ("the decimal " + huge + " is past the float range")
                      "the FIRST one past the range"
              | other -> failtestf "%A" other

              // ... and outranks a non-numeric column's refusal the same way: refused at construction.
              match Column.ofCells "s" StringType [ Str "a"; Bool true ] with
              | Error(TypeMismatch("s", StringType, "bool")) -> ()
              | other -> failtestf "a cell outside the type outranks a non-numeric column: %A" other

              match Column.aggregate Sum (column "s" StringType [ Str "a" ]) with
              | Error(IncompatibleAggType(Sum, StringType, _)) -> ()
              | other -> failtestf "%A" other

          // ---- the profile grammar ----

          testCase "the profile grammar is a bijection on canonical strings"
          <| fun _ ->
              let atoms =
                  [| "core"
                     "a"
                     "Z"
                     "@"
                     "."
                     "0"
                     "1"
                     "9"
                     "01"
                     "+"
                     "-"
                     "_"
                     " "
                     "é"
                     "2147483647"
                     "2147483648"
                     string (char 0) |]

              let mutable st = 306u

              let pick (n: int) =
                  st <- (st * 1664525u) + 1013904223u
                  int (st >>> 1) % n

              let mutable accepted = 0

              for _ in 1..60000 do
                  // The shape of a profile, each slot drawn from the whole alphabet: most draws
                  // are near misses, and enough are profiles that the accepting side is measured.
                  let slot () =
                      String.concat "" [ for _ in 0 .. pick 2 -> atoms[pick atoms.Length] ]

                  let s =
                      slot () + "@" + slot () + "." + slot () + (if pick 6 = 0 then slot () else "")

                  match Versioning.Capability.tryParse s with
                  | Ok p ->
                      accepted <- accepted + 1
                      Expect.equal (Versioning.Capability.render p) s (sprintf "render (tryParse %A)" s)
                      Expect.isTrue (Versioning.Capability.isValid p) (sprintf "%A parsed to a valid profile" s)
                      Expect.equal (Versioning.Capability.tryRender p) (Ok s) "and the guarded render agrees"
                  | Error _ -> ()

              Expect.isGreaterThan accepted 50 "the fuzz reached the accepting side"

              for name in [ "core"; "a"; "Fuaran-UI.v2_x"; "z9" ] do
                  for major in [ 0; 1; 10; Int32.MaxValue ] do
                      for minor in [ 0; 7; Int32.MaxValue ] do
                          let p: Versioning.Capability =
                              { Name = name
                                Major = major
                                Minor = minor }

                          Expect.equal
                              (Versioning.Capability.tryParse (Versioning.Capability.render p))
                              (Ok p)
                              (sprintf "%A" p)

          testCase "tryParse refuses what render never writes"
          <| fun _ ->
              let nul = string (char 0)

              for s in
                  [ "core@01.0"
                    "core@1.00"
                    "core@+1.0"
                    "core@-0.0"
                    "core@1.-0"
                    "core@1.0" + nul
                    "core@1" + nul + ".0"
                    "core@1.0 "
                    " core@1.0"
                    "co re@1.0"
                    "c" + nul + "@1.0"
                    "1core@1.0"
                    "-core@1.0"
                    "café@1.0"
                    "a@b@1.0"
                    "core@1.0.0"
                    "core@1."
                    "core@.0"
                    "core@2147483648.0"
                    "core@1.٣" ] do
                  Expect.isError (Versioning.Capability.tryParse s) (sprintf "%A" s)

              for s in [ "core@0.0"; "core@2147483647.2147483647"; "Fuaran-UI.v2_x@10.20" ] do
                  Expect.isOk (Versioning.Capability.tryParse s) s

          testCase "tryRender refuses a profile tryParse could not read back, and the envelope is guarded by it"
          <| fun _ ->
              let profile (name: string) (major: int) (minor: int) : Versioning.Capability =
                  { Name = name
                    Major = major
                    Minor = minor }

              for p in
                  [ profile "" 1 0
                    profile "a b" 1 0
                    profile "a@b" 1 0
                    profile "core" -1 0
                    profile "core" 1 -1
                    profile null 1 0 ] do
                  Expect.isFalse (Versioning.Capability.isValid p) (sprintf "%A is not valid" p)
                  Expect.isError (Versioning.Capability.tryRender p) (sprintf "%A is refused" p)

                  Expect.isError
                      (Versioning.tryRender { Profile = p; Payload = JObj [] })
                      "and so is an envelope carrying it"

              let env: Versioning.Envelope =
                  { Profile = Versioning.Capability.coreV1
                    Payload = JObj [ "a", JInt 1 ] }

              Expect.equal (Versioning.tryRender env) (Ok(Versioning.render env)) "a valid envelope is exactly render"

              Expect.isError
                  (Versioning.tryRender
                      { env with
                          Payload = JStr(units [ 0xD800 ]) })
                  "the payload is held to the guarded canonical render"

          testCase "bump saturates at Int32.MaxValue, and tryBump refuses there"
          <| fun _ ->
              let top: Versioning.Capability =
                  { Name = "core"
                    Major = Int32.MaxValue
                    Minor = Int32.MaxValue }

              let additive = Versioning.Evolution.Additive [ "x" ]
              let breaking = Versioning.Evolution.Breaking([ "x" ], [])

              Expect.equal (Versioning.bump top additive) top "the minor stays, it does not wrap negative"
              Expect.equal (Versioning.bump top breaking) top "the major stays"
              Expect.isError (Versioning.tryBump top additive) "and the refusing form says so"
              Expect.isError (Versioning.tryBump top breaking) "for both counters"

              Expect.equal
                  (Versioning.tryBump top (Versioning.Evolution.Additive []))
                  (Ok top)
                  "a no-op bumps nothing and refuses nothing"

              let below =
                  { top with
                      Major = 1
                      Minor = Int32.MaxValue - 1 }

              Expect.equal
                  (Versioning.tryBump below additive)
                  (Ok { below with Minor = Int32.MaxValue })
                  "the last minor is reachable"

              Expect.equal
                  (Versioning.tryBump { below with Minor = Int32.MaxValue } breaking)
                  (Ok { below with Major = 2; Minor = 0 })
                  "a breaking bump resets a minor at the edge"

              Expect.isTrue
                  (Versioning.Capability.isValid (Versioning.bump top additive))
                  "what bump returns is a profile the wire can carry"

          // ---- the small print ----

          testCase "readInt32 takes a sign and digits, and nothing after them"
          <| fun _ ->
              let nul = string (char 0)

              for tok in
                  [ ""
                    "-"
                    "+"
                    "7" + nul
                    "7" + nul + nul
                    "7 "
                    "7a"
                    "٣"
                    "2147483648"
                    "-2147483649" ] do
                  Expect.equal (Json.readInt32 tok) None (sprintf "%A" tok)

              Expect.equal (Json.readInt32 "5") (Some 5) "digits"
              Expect.equal (Json.readInt32 "-2147483648") (Some Int32.MinValue) "the low edge"
              Expect.equal (Json.readInt32 "2147483647") (Some Int32.MaxValue) "the high edge"
              Expect.equal (Json.readInt32 "007") (Some 7) "leading zeros are the grammar's to refuse, not the reader's"

          testCase "the JSONL scanner reads an integer field the same under every culture, and never throws"
          <| fun _ ->
              // It read through `Int64.Parse` under the current culture, which THROWS on `-5` where
              // the negative sign is not U+002D.
              let read (text: string) =
                  Jsonl.parseLine 1 text
                  |> Result.bind (Jsonl.intField "n")
                  |> Result.mapError _.Reason

              let documents =
                  [ "{\"n\":-5}", Ok -5
                    "{\"n\":0}", Ok 0
                    "{\"n\":2147483647}", Ok Int32.MaxValue
                    "{\"n\":-2147483648}", Ok Int32.MinValue
                    "{\"n\":2147483648}", Error(JsonlFaultReason.ExpectedInteger "n")
                    "{\"n\":-2147483649}", Error(JsonlFaultReason.ExpectedInteger "n")
                    "{\"n\":01}", Error(JsonlFaultReason.InvalidLiteral "01") ]

              for culture in [ "en-US"; "fa-IR"; "he-IL" ] do
                  let saved = Globalization.CultureInfo.CurrentCulture
                  Globalization.CultureInfo.CurrentCulture <- Globalization.CultureInfo culture

                  try
                      for (text, expected) in documents do
                          Expect.equal (read text) expected (sprintf "%s under %s" text culture)
                  finally
                      Globalization.CultureInfo.CurrentCulture <- saved

          testCase "Json.render of negative zero is the one divergence from Canon that a parse collapses"
          <| fun _ ->
              Expect.equal (Json.render (JFloat -0.0)) "-0" "the author-ordered layout keeps the sign"
              Expect.equal (Canonical.write Rendering.CrossHost (JFloat -0.0)) "0" "the canonical one collapses it"
              Expect.equal (Json.parse "-0") (Ok(JInt 0)) "-0 is an integer token"
              Expect.equal (Json.render (JInt 0)) "0" "so the second render is 0 …"

              Expect.equal (Json.parse "0" |> Result.map Json.render) (Ok "0") "… and every later one is a fixed point"

          testCase "surplus members of a source and of its columns are read past, and are not re-encoded"
          <| fun _ ->
              let wire =
                  "{\"$type\":\"x\",\"columns\":{\"a\":{\"validity\":[true],\"values\":[1]},\"zz\":{\"validity\":[true],\"values\":[true]}},\"extra\":1,\"schema\":[{\"name\":\"a\",\"type\":\"int\"}]}"

              let expected =
                  Embedded
                      { Schema = [ Field.create "a" IntType ]
                        Columns = [ column "a" IntType [ Int 1 ] ] }

              Expect.equal (ColumnCodec.decode wire) (Ok expected) "the table is the schema's"

              Expect.equal
                  (ColumnCodec.encode expected)
                  "{\"columns\":{\"a\":{\"validity\":[true],\"values\":[1]}},\"schema\":[{\"name\":\"a\",\"type\":\"int\"}]}"
                  "and the surplus members are gone from its encoding"

          testCase "fnv1a folds UTF-16 code units: not bytes, and not code points"
          <| fun _ ->
              let astral = "\U0001F600"

              Expect.equal
                  (Hash.fnv1a astral)
                  (fnvOver [ 0xD83Du; 0xDE00u ])
                  "an astral character is two steps, its surrogates"

              Expect.notEqual (Hash.fnv1a astral) (fnvOver [ 0x1F600u ]) "the code-point reading is another value"

              Expect.notEqual
                  (Hash.fnv1a astral)
                  (fnvOver (Text.Encoding.UTF8.GetBytes astral |> Seq.map uint32))
                  "and so is the byte reading"

              Expect.equal (Hash.fnv1a "abc") (fnvOver ("abc" |> Seq.map uint32)) "all three agree on ASCII" ]
