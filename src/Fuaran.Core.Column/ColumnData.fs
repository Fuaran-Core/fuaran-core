namespace Fuaran.Core

// ============================================================================
//  A column's storage (Phases 417, 420, 422): the `Validity` mask, the internal
//  storage helpers, the `ColumnData` union a column holds its typed vector in,
//  and the `TimestampVectors` a timestamp column answers. Divided from
//  `Column.fs` at this module boundary by Phase 617, when that file passed the
//  2,000-line rule; the code is unchanged, and `Column.fs` follows it.
// ============================================================================


/// Which rows of a column are PRESENT and which are the `Null` the wire's validity array marks
/// absent (Phase 417; two cases since Phase 420). A column with no null carries no mask at all —
/// `AllValid` — so the common case holds nothing beside its values; a column with a null carries a
/// `Mask`, one `bool` per row, `true` where the row is present.
///
/// `AllValid` carries no length: it reads as the all-true mask of its column's length, the values
/// vector's (`Validity.toMask` materialises it). Core's builders NORMALISE — `Validity.ofArray`,
/// `ofList` and `ofVector`, `Column.ofCells` and decode answer `AllValid` wherever no row is absent
/// — so Core never builds a `Mask` without a clear bit. A `Mask` built by hand may still be all
/// true, and a column holding one is EQUAL to the same column holding `AllValid`: column equality
/// compares the materialised masks (`ColumnData`). `=` on two `Validity` values alone compares the
/// representations, because with no length `AllValid` has no mask to compare — compare columns.
[<NoComparison>]
type Validity =
    /// Every row of the column is present; no mask is held.
    | AllValid
    /// One `bool` per row, `true` where the row is present — the in-memory form of the wire's
    /// validity array, for a column with at least one absent row.
    | Mask of present: Vector<bool>

/// Validity reads and constructors.
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module Validity =

    /// The validity a mask vector describes, without a copy: `AllValid` when every bit is set (an
    /// empty vector included), else a `Mask` over `present` itself.
    let ofVector (present: Vector<bool>) : Validity =
        if Vector.exists not present then Mask present else AllValid

    /// The validity of the bits of `present`: `AllValid` when every bit is set, else a `Mask` over
    /// ITS OWN COPY of `present`.
    let ofArray (present: bool[]) : Validity =
        if Array.forall id present then
            AllValid
        else
            Mask(Vector.ofArray present)

    /// The validity of the list's bits, in order: `AllValid` when every bit is set.
    let ofList (present: bool list) : Validity =
        if List.forall id present then
            AllValid
        else
            Mask(Vector.ofList present)

    /// Is row `i` present? Under a `Mask`, `false` for an index off either end — total. `AllValid`
    /// has no length, so every non-negative row is present under it: a reader bounds the index by
    /// the values first, as `Column.isPresent` and `Column.cell` do.
    let isPresent (i: int) (v: Validity) : bool =
        match v with
        | AllValid -> i >= 0
        | Mask m -> i >= 0 && i < m.Length && m[i]

    /// The mask of a column of `n` rows, materialised on request: a `Mask`'s own vector, with no
    /// copy, and for `AllValid` a fresh vector of `n` set bits — the all-true mask of the right
    /// length, which is what the wire's validity array of a null-free column holds.
    let toMask (n: int) (v: Validity) : Vector<bool> =
        match v with
        | AllValid -> Vector.init n (fun _ -> true)
        | Mask m -> m

    /// How many of a column's `n` rows are present: `n` under `AllValid`, the mask's set bits under
    /// a `Mask`.
    let presentCount (n: int) (v: Validity) : int =
        match v with
        | AllValid -> n
        | Mask m -> Vector.fold (fun k b -> if b then k + 1 else k) 0 m

/// Equality over a column's storage (Phase 417): two typed vectors with their validities hold the
/// same cells when their MATERIALISED masks agree (Phase 420: `AllValid` is the all-true mask of the
/// values' length, so it equals a `Mask` that is all true and of that length, and nothing else) and,
/// at every PRESENT row, the elements are equal under the vector's element identity. The element at
/// an absent row is not a cell and takes no part — a builder that copies writes the type's zero
/// there, and a builder that adopts leaves what it was handed.
module internal ColumnStorage =

    /// Which rows of an `n`-row column a walk reads as present (Phase 421), so a loop over a typed
    /// vector reads presence with no match per row: `Count` rows can be present — every row of an
    /// `AllValid` column, and none past a `Mask`'s end, as `Validity.isPresent` reads it — and
    /// `Bits` is the mask's backing array from `Offset`, or `null` for `AllValid`, where every one of
    /// those rows is present. `isSet` reads one row.
    [<NoComparison; NoEquality>]
    type PresentRows =
        { Count: int
          Bits: bool[]
          Offset: int }

    /// The rows of an `n`-row column under `v` (see `PresentRows`).
    let presentRows (n: int) (v: Validity) : PresentRows =
        match v with
        | AllValid -> { Count = n; Bits = null; Offset = 0 }
        | Mask m ->
            { Count = min n m.Length
              Bits = m.Items
              Offset = m.Offset }

    /// Is row `i` (below `rows.Count`) present? Under Fable a mask's backing is packed bytes
    /// (Phase 431, DECISIONS.md D145), read back as a boolean.
    let inline isSet (rows: PresentRows) (i: int) : bool =
#if FABLE_COMPILER
        isNull rows.Bits || PackedBools.get (box rows.Bits) (rows.Offset + i)
#else
        isNull rows.Bits || rows.Bits[rows.Offset + i]
#endif

    /// The masks of two validities of `n`-row columns are one mask — `Validity.toMask n` of each
    /// equal, without materialising either.
    let sameMask (n: int) (vx: Validity) (vy: Validity) : bool =
        match vx, vy with
        | AllValid, AllValid -> true
        | AllValid, Mask m
        | Mask m, AllValid -> m.Length = n && not (Vector.exists not m)
        | Mask a, Mask b -> a = b

    /// A hash agreeing with `sameMask`: the materialised mask's length and its first few bits.
    let maskHash (n: int) (v: Validity) : int =
        match v with
        | AllValid ->
            let mutable h = n

            for _ in 1 .. min n VectorElements.HashedPrefix do
                h <- (h * 31) + 1

            h
        | Mask m ->
            let mutable h = m.Length

            for i in 0 .. min m.Length VectorElements.HashedPrefix - 1 do
                h <- (h * 31) + (if m[i] then 1 else 0)

            h

    let private isAllPresent (vx: Validity) (vy: Validity) : bool =
        match vx, vy with
        | AllValid, _
        | _, AllValid -> true
        | _ -> false

    /// Equal at every present row of `int` vectors, with no boxing.
    let presentEqualInts (xs: Vector<int>) (vx: Validity) (ys: Vector<int>) (vy: Validity) : bool =
        let n = xs.Length

        n = ys.Length
        && sameMask n vx vy
        && (if n = 0 then
                true
            elif isAllPresent vx vy then
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset
#if FABLE_COMPILER
                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let mutable same = true
                    let mutable i = 0

                    while same && i < n do
                        same <- (PackedBools.raw ax (ox + i): int) = (PackedBools.raw ay (oy + i): int)
                        i <- i + 1

                    same
#else
                System.MemoryExtensions.SequenceEqual(
                    System.ReadOnlySpan<int>(ax, ox, n),
                    System.ReadOnlySpan<int>(ay, oy, n)
                )
#endif
            else
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset

                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let rows = presentRows n vx
                    let limit = rows.Count
                    let mutable same = true
                    let mutable i = 0

                    while same && i < limit do
                        if isSet rows i then
#if FABLE_COMPILER
                            same <- (PackedBools.raw ax (ox + i): int) = (PackedBools.raw ay (oy + i): int)
#else
                            same <- ax[ox + i] = ay[oy + i]
#endif

                        i <- i + 1

                    same)

    /// Equal at every present row of `float` vectors under `VectorElements.equalFloat`, with no boxing.
    let presentEqualFloats (xs: Vector<float>) (vx: Validity) (ys: Vector<float>) (vy: Validity) : bool =
        let n = xs.Length

        n = ys.Length
        && sameMask n vx vy
        && (if n = 0 then
                true
            elif isAllPresent vx vy then
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset
#if FABLE_COMPILER
                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let mutable same = true
                    let mutable i = 0

                    while same && i < n do
                        same <- VectorElements.equalFloat (PackedBools.raw ax (ox + i)) (PackedBools.raw ay (oy + i))

                        i <- i + 1

                    same
#else
                VectorElements.equalFloats ax ox ay oy n
#endif
            else
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset

                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let rows = presentRows n vx
                    let limit = rows.Count
                    let mutable same = true
                    let mutable i = 0

                    while same && i < limit do
                        if isSet rows i then
#if FABLE_COMPILER
                            same <-
                                VectorElements.equalFloat (PackedBools.raw ax (ox + i)) (PackedBools.raw ay (oy + i))
#else
                            same <- VectorElements.equalFloat ax[ox + i] ay[oy + i]
#endif

                        i <- i + 1

                    same)

    /// Equal at every present row of `bool` vectors, with no boxing.
    let presentEqualBools (xs: Vector<bool>) (vx: Validity) (ys: Vector<bool>) (vy: Validity) : bool =
        let n = xs.Length

        n = ys.Length
        && sameMask n vx vy
        && (if n = 0 then
                true
            elif isAllPresent vx vy then
#if FABLE_COMPILER
                xs.Equals(ys)
#else
                System.MemoryExtensions.SequenceEqual(
                    System.ReadOnlySpan<bool>(xs.Items, xs.Offset, n),
                    System.ReadOnlySpan<bool>(ys.Items, ys.Offset, n)
                )
#endif
            else
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset

                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let rows = presentRows n vx
                    let limit = rows.Count
                    let mutable same = true
                    let mutable i = 0
#if FABLE_COMPILER
                    let px = xs.Packed
                    let py = ys.Packed

                    while same && i < limit do
                        if isSet rows i then
                            let bx =
                                if px then
                                    PackedBools.get (box ax) (ox + i)
                                else
                                    PackedBools.raw ax (ox + i)

                            let by =
                                if py then
                                    PackedBools.get (box ay) (oy + i)
                                else
                                    PackedBools.raw ay (oy + i)

                            same <- bx = by

                        i <- i + 1
#else
                    while same && i < limit do
                        if isSet rows i then
                            same <- ax[ox + i] = ay[oy + i]

                        i <- i + 1
#endif
                    same)

    /// Equal at every present row of `string` vectors, with no boxing.
    let presentEqualStrings (xs: Vector<string>) (vx: Validity) (ys: Vector<string>) (vy: Validity) : bool =
        let n = xs.Length

        n = ys.Length
        && sameMask n vx vy
        && (if n = 0 then
                true
            elif isAllPresent vx vy then
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset
#if FABLE_COMPILER
                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let mutable same = true
                    let mutable i = 0

                    while same && i < n do
                        same <- (PackedBools.raw ax (ox + i): string) = (PackedBools.raw ay (oy + i): string)
                        i <- i + 1

                    same
#else
                VectorElements.equalStrings ax ox ay oy n
#endif
            else
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset

                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let rows = presentRows n vx
                    let limit = rows.Count
                    let mutable same = true
                    let mutable i = 0

                    while same && i < limit do
                        if isSet rows i then
#if FABLE_COMPILER
                            same <- (PackedBools.raw ax (ox + i): string) = (PackedBools.raw ay (oy + i): string)
#else
                            same <- ax[ox + i] = ay[oy + i]
#endif

                        i <- i + 1

                    same)

    /// Equal at every present row of `int64` vectors, with no boxing.
    let presentEqualInt64s (xs: Vector<int64>) (vx: Validity) (ys: Vector<int64>) (vy: Validity) : bool =
        let n = xs.Length

        n = ys.Length
        && sameMask n vx vy
        && (if n = 0 then
                true
            elif isAllPresent vx vy then
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset
#if FABLE_COMPILER
                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let mutable same = true
                    let mutable i = 0

                    while same && i < n do
                        same <- (PackedBools.raw ax (ox + i): int64) = (PackedBools.raw ay (oy + i): int64)
                        i <- i + 1

                    same
#else
                System.MemoryExtensions.SequenceEqual(
                    System.ReadOnlySpan<int64>(ax, ox, n),
                    System.ReadOnlySpan<int64>(ay, oy, n)
                )
#endif
            else
                let ax = xs.Items
                let ox = xs.Offset
                let ay = ys.Items
                let oy = ys.Offset

                if obj.ReferenceEquals(ax, ay) && ox = oy then
                    true
                else
                    let rows = presentRows n vx
                    let limit = rows.Count
                    let mutable same = true
                    let mutable i = 0

                    while same && i < limit do
                        if isSet rows i then
#if FABLE_COMPILER
                            same <- (PackedBools.raw ax (ox + i): int64) = (PackedBools.raw ay (oy + i): int64)
#else
                            same <- ax[ox + i] = ay[oy + i]
#endif

                        i <- i + 1

                    same)

    /// The fraction of row `i` of a timestamp column: `0` where the column holds none (`None` reads
    /// as every fraction zero, Phase 422) and for an index off the fraction vector's end.
    let fractionAt (fraction: Vector<int> option) (i: int) : int =
        match fraction with
        | Some f when i >= 0 && i < f.Length -> f[i]
        | _ -> 0

    /// Two timestamp columns' fractions agree at every present row of `vx` (the masks were already
    /// compared), a `None` reading as zeros — the materialised fractions, as `sameMask` compares the
    /// materialised masks.
    let sameFraction (n: int) (vx: Validity) (fx: Vector<int> option) (fy: Vector<int> option) : bool =
        match fx, fy with
        | None, None -> true
#if !FABLE_COMPILER
        | Some a, Some b when vx = AllValid && a.Length >= n && b.Length >= n ->
            System.MemoryExtensions.SequenceEqual(
                System.ReadOnlySpan<int>(a.Items, a.Offset, n),
                System.ReadOnlySpan<int>(b.Items, b.Offset, n)
            )
#endif
        | _ ->
            let rows = presentRows n vx
            let limit = rows.Count
            let mutable same = true
            let mutable i = 0

            while same && i < limit do
                if isSet rows i then
                    same <- fractionAt fx i = fractionAt fy i

                i <- i + 1

            same

    /// A hash agreeing with `presentEqual`: the length, the mask, and the first few present elements.
    let presentHash (xs: Vector<'T>) (vx: Validity) : int =
        let mutable h = xs.Length * 31 + maskHash xs.Length vx
        let mutable seen = 0
        let mutable i = 0

        while seen < VectorElements.HashedPrefix && i < xs.Length do
            if Validity.isPresent i vx then
                h <- (h * 31) + VectorElements.hashOf xs[i]
                seen <- seen + 1

            i <- i + 1

        h

/// A column's storage (Phase 417): one typed, immutable `Vector` of values and the `Validity` that
/// says which rows are present — `AllValid`, holding nothing, or a `Mask` (Phase 420) — one case per
/// `ColumnType`. The element at an absent row is a
/// placeholder, never a cell — a reader that wants the cell asks `Column.cell`, which answers
/// `Null` there. A `Mask` and its `values` have one length; `Table.validate` names a pair that does
/// not (`LengthMismatch`), and an `AllValid` column cannot disagree with its values.
///
/// A widened cell is held NORMALISED: an `Int` in a float column is the float it widens to, and in
/// a decimal column the decimal text of its digits, exactly as decode already normalised it; so
/// `Floats` holds floats only and `Decimals` decimal text only; an `Int` in an int64 column is held as
/// the `int64` it widens to, and an `Int64` in a decimal column as its digits. `Dates` and `Timestamps` hold
/// integers (Phase 422, DECISIONS.md D143): a date its day count since 1970-01-01, a timestamp its
/// floor epoch second as an integer-valued float and, for a sub-second unit, the fraction of that
/// second scaled to the unit; the cell a reader is handed is the canonical text (`TemporalText`).
///
/// Equality is by the CELLS: two storages are equal when their materialised masks agree (so
/// `AllValid` equals an all-true `Mask` of the same length) and every present
/// element is equal under the vector's identity (every NaN one value, `-0.0` equal to `0.0`), so a
/// column compares the way `Cell.compare` compares its cells, on every host.
[<CustomEquality; NoComparison>]
type ColumnData =
    /// An `int` column's values and mask.
    | Ints of values: Vector<int> * validity: Validity
    /// A `float` column's values and mask; a widened `Int` is held as its float.
    | Floats of values: Vector<float> * validity: Validity
    /// A `bool` column's values and mask.
    | Bools of values: Vector<bool> * validity: Validity
    /// A `string` column's values and mask.
    | Strs of values: Vector<string> * validity: Validity
    /// A `date` column's days since 1970-01-01 (Arrow's Date32) and mask; the canonical range is
    /// `TemporalText.MinDay`..`MaxDay` (`0000-01-01`..`9999-12-31`).
    | Dates of values: Vector<int> * validity: Validity
    /// A timestamp column at `unit`: each row's floor epoch second, an integer-valued float, and for
    /// a sub-second unit the fraction of that second scaled to the unit (`0 <= f <
    /// TimeUnit.scale unit`), with its mask. `fraction = None` reads as every fraction zero — a
    /// seconds column holds none, and Core's builders answer `None` wherever no present row has a
    /// fraction; equality compares the materialised fractions, so `None` equals an all-zero `Some`.
    | Timestamps of unit: TimeUnit * seconds: Vector<float> * fraction: Vector<int> option * validity: Validity
    /// A `decimal` column's canonical decimal texts and mask; a widened `Int` is held as its digits.
    | Decimals of values: Vector<string> * validity: Validity
    /// An `int64` column's values and mask (Phase 893); a widened `Int` is held as its `int64`.
    | Int64s of values: Vector<int64> * validity: Validity

    /// The column type the case carries.
    member this.Type: ColumnType =
        match this with
        | Ints _ -> IntType
        | Floats _ -> FloatType
        | Bools _ -> BoolType
        | Strs _ -> StringType
        | Dates _ -> DateType
        | Timestamps(u, _, _, _) -> TimestampType u
        | Decimals _ -> DecimalType
        | Int64s _ -> Int64Type

    /// The validity, whatever the case.
    member this.Validity: Validity =
        match this with
        | Ints(_, v)
        | Floats(_, v)
        | Bools(_, v)
        | Strs(_, v)
        | Dates(_, v)
        | Timestamps(_, _, _, v)
        | Decimals(_, v)
        | Int64s(_, v) -> v

    /// The number of rows — the values vector's length.
    member this.Length: int =
        match this with
        | Ints(xs, _) -> xs.Length
        | Floats(xs, _) -> xs.Length
        | Bools(xs, _) -> xs.Length
        | Dates(xs, _) -> xs.Length
        | Timestamps(_, xs, _, _) -> xs.Length
        | Strs(xs, _)
        | Decimals(xs, _) -> xs.Length
        | Int64s(xs, _) -> xs.Length

    /// Equal by their cells (see the type), specialised per storage case so primitive comparisons never box.
    override this.Equals(other: obj) : bool =
        match other with
        | :? ColumnData as that ->
            match this, that with
            | Ints(xs, vx), Ints(ys, vy) -> ColumnStorage.presentEqualInts xs vx ys vy
            | Floats(xs, vx), Floats(ys, vy) -> ColumnStorage.presentEqualFloats xs vx ys vy
            | Bools(xs, vx), Bools(ys, vy) -> ColumnStorage.presentEqualBools xs vx ys vy
            | Strs(xs, vx), Strs(ys, vy) -> ColumnStorage.presentEqualStrings xs vx ys vy
            | Dates(xs, vx), Dates(ys, vy) -> ColumnStorage.presentEqualInts xs vx ys vy
            | Timestamps(ux, xs, fx, vx), Timestamps(uy, ys, fy, vy) ->
                ux = uy
                && ColumnStorage.presentEqualFloats xs vx ys vy
                && ColumnStorage.sameFraction xs.Length vx fx fy
            | Decimals(xs, vx), Decimals(ys, vy) -> ColumnStorage.presentEqualStrings xs vx ys vy
            | Int64s(xs, vx), Int64s(ys, vy) -> ColumnStorage.presentEqualInt64s xs vx ys vy
            | _ -> false
        | _ -> false

    /// A hash agreeing with `Equals`.
    override this.GetHashCode() : int =
        let tag =
            match this with
            | Ints _ -> 1
            | Floats _ -> 2
            | Bools _ -> 3
            | Strs _ -> 4
            | Dates _ -> 5
            | Timestamps _ -> 6
            | Decimals _ -> 7
            | Int64s _ -> 8

        let body =
            match this with
            | Ints(xs, v) -> ColumnStorage.presentHash xs v
            | Floats(xs, v) -> ColumnStorage.presentHash xs v
            | Bools(xs, v) -> ColumnStorage.presentHash xs v
            | Dates(xs, v) -> ColumnStorage.presentHash xs v
            // The seconds only: two equal columns hold equal seconds whatever their fractions' form.
            | Timestamps(_, xs, _, v) -> ColumnStorage.presentHash xs v
            | Strs(xs, v)
            | Decimals(xs, v) -> ColumnStorage.presentHash xs v
            | Int64s(xs, v) -> ColumnStorage.presentHash xs v

        (tag * 397) ^^^ body

/// A timestamp column's storage as `Column.tryTimestamps` answers it (Phase 422): the unit, the
/// floor epoch seconds, and the fractions scaled to the unit (`None` for every fraction zero).
type TimestampVectors =
    {
        /// The resolution the column holds its instants at.
        Unit: TimeUnit
        /// Each row's floor epoch second, an integer-valued float.
        Seconds: Vector<float>
        /// Each row's fraction of its second, scaled to `Unit`; `None` where every fraction is zero.
        Fraction: Vector<int> option
    }
