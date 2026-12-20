namespace Fuaran.Core

open System
#if !FABLE_COMPILER
open System.Runtime.InteropServices
#endif
open Fuaran.Core.ArrowPrimitives
open Fuaran.Core.ArrowFlatBuffers

/// Total, zero-copy Apache Arrow IPC stream reader and writer over `Fuaran.Core.Column` (Phase 913, DECISIONS.md D321).
[<RequireQualifiedAccess>]
module ArrowIpc =

    [<Literal>]
    let private ContinuationMarker = 0xFFFFFFFFu

    // =========================================================================
    //  64-byte-aligned Body Builder & Stream Encoder
    // =========================================================================

    type private BodyBuilder() =
        let chunks = ResizeArray<int * byte[]>()
        let descs = ResizeArray<WireBufferDesc>()
        let mutable cursor = 0

        member _.AddEmpty() =
            let aligned = alignUp 64 cursor
            descs.Add { Offset = int64 aligned; Length = 0L }

        member _.AddBytes(bytes: byte[]) =
            if bytes.Length = 0 then
                let aligned = alignUp 64 cursor
                descs.Add { Offset = int64 aligned; Length = 0L }
            else
                let aligned = alignUp 64 cursor
                chunks.Add(aligned, bytes)

                descs.Add
                    { Offset = int64 aligned
                      Length = int64 bytes.Length }

                cursor <- aligned + bytes.Length

        member _.ToBodyAndDescriptors() : byte[] * WireBufferDesc[] =
            let totalLen = alignUp 64 cursor
            let body = Array.zeroCreate<byte> totalLen

            for off, bs in chunks do
                Array.blit bs 0 body off bs.Length

            body, descs.ToArray()

    let private encapsulateFrame (meta: byte[]) (body: byte[]) : byte[] =
        let out = Array.zeroCreate<byte> (8 + meta.Length + body.Length)
        writeUInt32LE out 0 ContinuationMarker
        writeInt32LE out 4 meta.Length
        Array.blit meta 0 out 8 meta.Length

        if body.Length > 0 then
            Array.blit body 0 out (8 + meta.Length) body.Length

        out

    let private eosBytes () : byte[] =
        let out = Array.zeroCreate<byte> 8
        writeUInt32LE out 0 ContinuationMarker
        writeInt32LE out 4 0
        out

    let private concatByteArrays (arrays: byte[] list) : byte[] =
        let total = arrays |> List.sumBy _.Length
        let out = Array.zeroCreate<byte> total
        let mutable pos = 0

        for a in arrays do
            if a.Length > 0 then
                Array.blit a 0 out pos a.Length
                pos <- pos + a.Length

        out

    let private firstDuplicateName (names: string list) : string option =
        let rec loop (seen: Set<string>) =
            function
            | [] -> None
            | n :: rest -> if seen.Contains n then Some n else loop (seen.Add n) rest

        loop Set.empty names

    let private emitValidityBuffer (bb: BodyBuilder) (rowCount: int) (validity: Validity) : int64 =
        match validity with
        | AllValid ->
            bb.AddEmpty()
            0L
        | Mask m ->
            let mutable nulls = 0

            for i in 0 .. rowCount - 1 do
                if not m[i] then
                    nulls <- nulls + 1

            if nulls = 0 then
                bb.AddEmpty()
                0L
            else
                let packed = packBits rowCount (fun i -> m[i])
                bb.AddBytes packed
                int64 nulls

    let private copyIntsToBytes (xs: Vector<int>) : byte[] =
        let n = xs.Length

        if n = 0 then
            [||]
        else
            let out = Array.zeroCreate<byte> (n * 4)
            let b = Vector.Unsafe.borrow xs
#if !FABLE_COMPILER
            if BitConverter.IsLittleEndian then
                MemoryMarshal.AsBytes(ReadOnlySpan<int>(b.Array, b.Offset, b.Length)).CopyTo(Span<byte>(out))
            else
                for i in 0 .. n - 1 do
                    writeInt32LE out (i * 4) xs[i]
#else
            for i in 0 .. n - 1 do
                writeInt32LE out (i * 4) xs[i]
#endif
            out

    let private copyInt64sToBytes (xs: Vector<int64>) : byte[] =
        let n = xs.Length

        if n = 0 then
            [||]
        else
            let out = Array.zeroCreate<byte> (n * 8)
            let b = Vector.Unsafe.borrow xs
#if !FABLE_COMPILER
            if BitConverter.IsLittleEndian then
                MemoryMarshal.AsBytes(ReadOnlySpan<int64>(b.Array, b.Offset, b.Length)).CopyTo(Span<byte>(out))
            else
                for i in 0 .. n - 1 do
                    writeInt64LE out (i * 8) xs[i]
#else
            for i in 0 .. n - 1 do
                writeInt64LE out (i * 8) xs[i]
#endif
            out

    let private copyFloatsToBytes (xs: Vector<float>) : byte[] =
        let n = xs.Length

        if n = 0 then
            [||]
        else
            let out = Array.zeroCreate<byte> (n * 8)
            let b = Vector.Unsafe.borrow xs
#if !FABLE_COMPILER
            if BitConverter.IsLittleEndian then
                MemoryMarshal.AsBytes(ReadOnlySpan<float>(b.Array, b.Offset, b.Length)).CopyTo(Span<byte>(out))
            else
                for i in 0 .. n - 1 do
                    writeFloat64LE out (i * 8) xs[i]
#else
            for i in 0 .. n - 1 do
                writeFloat64LE out (i * 8) xs[i]
#endif
            out

    let private emitUtf8Buffers (bb: BodyBuilder) (xs: Vector<string>) (validity: Validity) : unit =
        let n = xs.Length
        let offsets = Array.zeroCreate<byte> ((n + 1) * 4)
        let encoded = Array.zeroCreate<byte[]> n
        let mutable totalBytes = 0
        writeInt32LE offsets 0 0

        for i in 0 .. n - 1 do
            if Validity.isPresent i validity then
                let s = xs[i]

                let utf8 =
                    match Hash.tryUtf8Bytes s with
                    | Ok bs -> bs
                    | Error _ -> Hash.utf8Bytes s

                encoded[i] <- utf8
                totalBytes <- totalBytes + utf8.Length
            else
                encoded[i] <- [||]

            writeInt32LE offsets ((i + 1) * 4) totalBytes

        bb.AddBytes offsets

        if totalBytes = 0 then
            bb.AddEmpty()
        else
            let data = Array.zeroCreate<byte> totalBytes
            let mutable pos = 0

            for i in 0 .. n - 1 do
                let chunk = encoded[i]

                if chunk.Length > 0 then
                    Array.blit chunk 0 data pos chunk.Length
                    pos <- pos + chunk.Length

            bb.AddBytes data

    let private buildDictionaryFrame (dictId: int64) (values: string[]) : byte[] =
        let bb = BodyBuilder()
        bb.AddEmpty() // dictionary entries have no nulls
        let vec = Vector.ofArray values
        emitUtf8Buffers bb vec AllValid
        let body, bufs = bb.ToBodyAndDescriptors()

        let rb: WireRecordBatch =
            { Length = int64 values.Length
              Nodes =
                [| { Length = int64 values.Length
                     NullCount = 0L } |]
              Buffers = bufs }

        let db: WireDictionaryBatch =
            { Id = dictId
              Data = rb
              IsDelta = false }

        let meta = writeDictionaryBatchMetadata (int64 body.Length) db
        encapsulateFrame meta body

    /// Encode a schema and an ordered list of validated record-batch tables into a 64-byte-aligned Apache Arrow IPC `V5` stream using `options`.
    let writeStreamWith
        (options: ArrowWriteOptions)
        (schema: Schema)
        (batches: Table list)
        : Result<byte[], ArrowEncodeError> =
        match firstDuplicateName (schema |> List.map _.Name) with
        | Some dup -> Error(ArrowEncodeError.InvalidTable(Malformed("duplicate schema name: " + dup)))
        | None ->
            // Verify every requested dictionary column exists in `schema` and has StringType
            let badDictCol =
                options.DictionaryColumns
                |> Seq.tryPick (fun colName ->
                    match schema |> List.tryFind (fun f -> f.Name = colName) with
                    | None -> Some(sprintf "dictionary column '%s' is not in schema" colName)
                    | Some f when f.Type <> StringType ->
                        Some(
                            sprintf
                                "dictionary column '%s' has type %s, expected string"
                                colName
                                (ColumnType.tag f.Type)
                        )
                    | Some _ -> None)

            match badDictCol with
            | Some reason -> Error(ArrowEncodeError.SchemaMismatch(0, reason))
            | None ->
                // Validate every batch and confirm its Schema matches `schema`
                let mutable batchErr = ValueNone
                let batchArr = List.toArray batches

                for bIdx in 0 .. batchArr.Length - 1 do
                    if batchErr.IsNone then
                        let t = batchArr[bIdx]

                        match Table.validate t with
                        | Error ce -> batchErr <- ValueSome(ArrowEncodeError.InvalidTable ce)
                        | Ok() ->
                            if t.Schema <> schema then
                                batchErr <-
                                    ValueSome(
                                        ArrowEncodeError.SchemaMismatch(
                                            bIdx,
                                            "batch schema does not match stream schema"
                                        )
                                    )

                match batchErr with
                | ValueSome e -> Error e
                | ValueNone ->
                    // Pre-pass 1: derive uniform stream scale S (0..38) for each DecimalType column and check precision
                    let mutable decimalScales = Map.empty<string, int>
                    let mutable preErr = ValueNone

                    for f in schema do
                        if preErr.IsNone && f.Type = DecimalType then
                            let mutable maxScale = 0

                            for bIdx in 0 .. batchArr.Length - 1 do
                                if preErr.IsNone then
                                    let col = (Table.tryColumn f.Name batchArr[bIdx]).Value

                                    match col.Data with
                                    | Decimals(xs, validity) ->
                                        for r in 0 .. xs.Length - 1 do
                                            if preErr.IsNone && Validity.isPresent r validity then
                                                match Decimal128Wire.tryDecompose xs[r] with
                                                | Error msg ->
                                                    preErr <-
                                                        ValueSome(
                                                            ArrowEncodeError.InvalidTable(
                                                                MalformedShape(sprintf "%s[%d]: %s" f.Name r msg)
                                                            )
                                                        )
                                                | Ok(struct (_, _, fracLen)) ->
                                                    if fracLen > 38 then
                                                        preErr <-
                                                            ValueSome(
                                                                ArrowEncodeError.DecimalScaleOverflow(
                                                                    f.Name,
                                                                    r,
                                                                    fracLen
                                                                )
                                                            )
                                                    elif fracLen > maxScale then
                                                        maxScale <- fracLen
                                    | _ -> ()

                            // Verify every present cell fits in 38 digits & signed 128-bit at `maxScale`
                            for bIdx in 0 .. batchArr.Length - 1 do
                                if preErr.IsNone then
                                    let col = (Table.tryColumn f.Name batchArr[bIdx]).Value

                                    match col.Data with
                                    | Decimals(xs, validity) ->
                                        for r in 0 .. xs.Length - 1 do
                                            if preErr.IsNone && Validity.isPresent r validity then
                                                match Decimal128Wire.tryDecompose xs[r] with
                                                | Error _ ->
                                                    preErr <-
                                                        ValueSome(
                                                            ArrowEncodeError.DecimalPrecisionOverflow(f.Name, r, xs[r])
                                                        )
                                                | Ok(struct (neg, trimmed, fracLen)) ->
                                                    match
                                                        Decimal128Wire.tryEncodeAtScale neg trimmed fracLen maxScale
                                                    with
                                                    | Ok _ -> ()
                                                    | Error() ->
                                                        preErr <-
                                                            ValueSome(
                                                                ArrowEncodeError.DecimalPrecisionOverflow(
                                                                    f.Name,
                                                                    r,
                                                                    xs[r]
                                                                )
                                                            )
                                    | _ -> ()

                            decimalScales <- Map.add f.Name maxScale decimalScales

                    // Pre-pass 2: check Timestamp(Nanoseconds) int64 epoch-ns bounds before writing
                    for f in schema do
                        match f.Type with
                        | TimestampType TimeUnit.Nanoseconds when preErr.IsNone ->
                            for bIdx in 0 .. batchArr.Length - 1 do
                                if preErr.IsNone then
                                    let col = (Table.tryColumn f.Name batchArr[bIdx]).Value

                                    match col.Data with
                                    | Timestamps(u, secs, fracs, validity) ->
                                        for r in 0 .. secs.Length - 1 do
                                            if preErr.IsNone && Validity.isPresent r validity then
                                                let frac =
                                                    match fracs with
                                                    | Some fv -> fv[r]
                                                    | None -> 0

                                                match TimestampWire.tryEncodeTicks u secs[r] frac with
                                                | Ok _ -> ()
                                                | Error() ->
                                                    preErr <-
                                                        ValueSome(
                                                            ArrowEncodeError.TimestampNanosecondOverflow(
                                                                f.Name,
                                                                r,
                                                                secs[r],
                                                                frac
                                                            )
                                                        )
                                    | _ -> ()
                        | _ -> ()

                    match preErr with
                    | ValueSome e -> Error e
                    | ValueNone ->
                        // Build dictionaries for requested dictionary-encoded string columns
                        let mutable nextDictId = 0L
                        let mutable dictTables = Map.empty<string, int64 * string[] * Map<string, int>>

                        let wireFields =
                            schema
                            |> List.map (fun f ->
                                let layout =
                                    match f.Type with
                                    | IntType -> WireFieldLayout.Int32Col
                                    | Int64Type -> WireFieldLayout.Int64Col
                                    | FloatType -> WireFieldLayout.Float64Col
                                    | BoolType -> WireFieldLayout.BoolCol
                                    | StringType -> WireFieldLayout.Utf8Col
                                    | DateType -> WireFieldLayout.Date32Col
                                    | TimestampType u -> WireFieldLayout.TimestampCol u
                                    | DecimalType ->
                                        let sc = Map.find f.Name decimalScales
                                        WireFieldLayout.Decimal128Col(38, sc)

                                let dictSpec =
                                    if options.DictionaryColumns.Contains f.Name then
                                        let dId = nextDictId
                                        nextDictId <- nextDictId + 1L
                                        let distinctVals = ResizeArray<string>()
                                        let mutable lookup = Map.empty<string, int>

                                        for bIdx in 0 .. batchArr.Length - 1 do
                                            let col = (Table.tryColumn f.Name batchArr[bIdx]).Value

                                            match col.Data with
                                            | Strs(xs, validity) ->
                                                for r in 0 .. xs.Length - 1 do
                                                    if Validity.isPresent r validity then
                                                        let s = xs[r]

                                                        if not (lookup.ContainsKey s) then
                                                            let idx = distinctVals.Count
                                                            distinctVals.Add s
                                                            lookup <- Map.add s idx lookup
                                            | _ -> ()

                                        dictTables <- Map.add f.Name (dId, distinctVals.ToArray(), lookup) dictTables

                                        Some
                                            { Id = dId
                                              IndexWidth = DictIndexWidth.Int32 }
                                    else
                                        None

                                { Field = f
                                  Nullable = true
                                  Layout = layout
                                  Dictionary = dictSpec })

                        let frames = ResizeArray<byte[]>(2 + dictTables.Count + batchArr.Length)

                        // 1. Schema frame
                        let schemaMeta = writeSchemaMetadata wireFields
                        frames.Add(encapsulateFrame schemaMeta [||])

                        // 2. DictionaryBatch frames (in schema column order)
                        for wf in wireFields do
                            match wf.Dictionary with
                            | Some d ->
                                let _, values, _ = Map.find wf.Field.Name dictTables
                                frames.Add(buildDictionaryFrame d.Id values)
                            | None -> ()

                        // 3. RecordBatch frames
                        for bIdx in 0 .. batchArr.Length - 1 do
                            let table = batchArr[bIdx]
                            let rowCount = Table.rowCount table
                            let bb = BodyBuilder()
                            let nodes = Array.zeroCreate<WireFieldNode> wireFields.Length

                            wireFields
                            |> List.iteri (fun cIdx wf ->
                                let col = (Table.tryColumn wf.Field.Name table).Value
                                let validity = Column.validity col
                                let nullCount = emitValidityBuffer bb rowCount validity

                                nodes[cIdx] <-
                                    { Length = int64 rowCount
                                      NullCount = nullCount }

                                match wf.Dictionary, col.Data with
                                | Some _, Strs(xs, v) ->
                                    let _, _, lookup = Map.find wf.Field.Name dictTables
                                    let idxBytes = Array.zeroCreate<byte> (rowCount * 4)

                                    for r in 0 .. rowCount - 1 do
                                        let code = if Validity.isPresent r v then Map.find xs[r] lookup else 0

                                        writeInt32LE idxBytes (r * 4) code

                                    bb.AddBytes idxBytes
                                | None, Ints(xs, _) -> bb.AddBytes(copyIntsToBytes xs)
                                | None, Int64s(xs, _) -> bb.AddBytes(copyInt64sToBytes xs)
                                | None, Floats(xs, _) -> bb.AddBytes(copyFloatsToBytes xs)
                                | None, Dates(xs, _) -> bb.AddBytes(copyIntsToBytes xs)
                                | None, Bools(xs, v) ->
                                    let packed =
                                        if rowCount = 0 then
                                            [||]
                                        else
                                            packBits rowCount (fun r -> Validity.isPresent r v && xs[r])

                                    bb.AddBytes packed
                                | None, Strs(xs, v) -> emitUtf8Buffers bb xs v
                                | None, Timestamps(u, secs, fracs, v) ->
                                    let tBytes = Array.zeroCreate<byte> (rowCount * 8)

                                    for r in 0 .. rowCount - 1 do
                                        let ticks =
                                            if Validity.isPresent r v then
                                                let frac =
                                                    match fracs with
                                                    | Some fv -> fv[r]
                                                    | None -> 0

                                                match TimestampWire.tryEncodeTicks u secs[r] frac with
                                                | Ok tk -> tk
                                                | Error() -> 0L
                                            else
                                                0L

                                        writeInt64LE tBytes (r * 8) ticks

                                    bb.AddBytes tBytes
                                | None, Decimals(xs, v) ->
                                    let sc = Map.find wf.Field.Name decimalScales
                                    let dBytes = Array.zeroCreate<byte> (rowCount * 16)

                                    for r in 0 .. rowCount - 1 do
                                        if Validity.isPresent r v then
                                            match Decimal128Wire.tryDecompose xs[r] with
                                            | Ok(struct (neg, trimmed, fracLen)) ->
                                                match Decimal128Wire.tryEncodeAtScale neg trimmed fracLen sc with
                                                | Ok(struct (lo, hi)) ->
                                                    writeUInt64LE dBytes (r * 16) lo
                                                    writeUInt64LE dBytes (r * 16 + 8) hi
                                                | Error() -> ()
                                            | Error _ -> ()

                                    bb.AddBytes dBytes
                                | _ -> ())

                            let body, bufs = bb.ToBodyAndDescriptors()

                            let rb: WireRecordBatch =
                                { Length = int64 rowCount
                                  Nodes = nodes
                                  Buffers = bufs }

                            let rbMeta = writeRecordBatchMetadata (int64 body.Length) rb
                            frames.Add(encapsulateFrame rbMeta body)

                        // 4. End-Of-Stream marker
                        frames.Add(eosBytes ())
                        Ok(concatByteArrays (List.ofSeq frames))

    /// Encode a schema and an ordered list of validated record-batch tables into a 64-byte-aligned Apache Arrow IPC `V5` stream.
    let writeStream (schema: Schema) (batches: Table list) : Result<byte[], ArrowEncodeError> =
        writeStreamWith ArrowWriteOptions.defaults schema batches

    /// Encode a single `Table` as a one-batch 64-byte-aligned Apache Arrow IPC `V5` stream using `options`.
    let writeTableWith (options: ArrowWriteOptions) (table: Table) : Result<byte[], ArrowEncodeError> =
        writeStreamWith options table.Schema [ table ]

    /// Encode a single `Table` as a one-batch 64-byte-aligned Apache Arrow IPC `V5` stream.
    let writeTable (table: Table) : Result<byte[], ArrowEncodeError> =
        writeStreamWith ArrowWriteOptions.defaults table.Schema [ table ]

    // =========================================================================
    //  Total LangSec Buffer Validator & Stream Decoder
    // =========================================================================

    [<Struct>]
    type private ValidatedColumnSlices =
        { WireField: WireField
          Length: int
          NullCount: int
          HasValidityBitmap: bool
          ValiditySlice: ByteView
          OffsetsSlice: ByteView
          ValuesSlice: ByteView }

    type private ValidatedBatchSlices =
        { RowCount: int
          Columns: ValidatedColumnSlices list }

    let private validateBufferDescriptors
        (options: ArrowReadOptions)
        (bodyLength: int64)
        (buffers: WireBufferDesc[])
        : Result<unit, ArrowDecodeError> =
        let reqAlign = if options.Require64ByteAlignment then 64 else 8
        let alignMask = int64 (reqAlign - 1)
        let nonEmpty = ResizeArray<struct (int64 * int64 * int)>(buffers.Length)
        let mutable i = 0
        let mutable err = ValueNone

        while err.IsNone && i < buffers.Length do
            let b = buffers[i]

            if
                b.Offset < 0L
                || b.Length < 0L
                || b.Offset > bodyLength
                || b.Length > bodyLength - b.Offset
            then
                err <- ValueSome(ArrowDecodeError.BufferOutOfBounds(i, b.Offset, b.Length, bodyLength))
            elif b.Length > 0L && (b.Offset &&& alignMask) <> 0L then
                err <- ValueSome(ArrowDecodeError.MisalignedBuffer(i, b.Offset, reqAlign))
            else
                if b.Length > 0L then
                    nonEmpty.Add(struct (b.Offset, b.Offset + b.Length, i))

                i <- i + 1

        match err with
        | ValueSome e -> Error e
        | ValueNone ->
            let sorted = nonEmpty.ToArray()

            Array.sortInPlaceWith
                (fun (struct (s1, _, i1)) (struct (s2, _, i2)) ->
                    let c = compare s1 s2
                    if c <> 0 then c else compare i1 i2)
                sorted

            let mutable k = 0
            let mutable overlapErr = ValueNone

            while overlapErr.IsNone && k + 1 < sorted.Length do
                let struct (_, endPrev, idxPrev) = sorted[k]
                let struct (startNext, _, idxNext) = sorted[k + 1]

                if endPrev > startNext then
                    let a = min idxPrev idxNext
                    let b = max idxPrev idxNext
                    overlapErr <- ValueSome(ArrowDecodeError.OverlappingBuffers(a, b))

                k <- k + 1

            match overlapErr with
            | ValueSome e -> Error e
            | ValueNone -> Ok()

    let private validateValiditySlice
        (colName: string)
        (rowCount: int)
        (declaredNullCount: int64)
        (body: ByteView)
        (desc: WireBufferDesc)
        : Result<struct (bool * ByteView * int), ArrowDecodeError> =
        if desc.Length = 0L then
            if declaredNullCount > 0L && rowCount > 0 then
                Error(
                    ArrowDecodeError.InvalidValidityBuffer(
                        colName,
                        sprintf "FieldNode declared null_count=%d with an empty validity buffer" declaredNullCount
                    )
                )
            else
                Ok(struct (false, body.Slice(0, 0), 0))
        else
            let minBytes = int64 ((rowCount + 7) / 8)

            if desc.Length < minBytes then
                Error(ArrowDecodeError.BufferTooSmall(colName, "validity", minBytes, desc.Length))
            else
                let slice = body.Slice(int desc.Offset, int desc.Length)
                let mutable nulls = 0

                for r in 0 .. rowCount - 1 do
                    if not (readBit slice r) then
                        nulls <- nulls + 1

                Ok(struct (true, slice, nulls))

    let inline private isRowPresent (hasBitmap: bool) (bitmap: ByteView) (row: int) : bool =
        not hasBitmap || readBit bitmap row

    let private validateUtf8Slices
        (colName: string)
        (isLarge64: bool)
        (rowCount: int)
        (hasBitmap: bool)
        (bitmap: ByteView)
        (offsetsSlice: ByteView)
        (dataSlice: ByteView)
        : Result<unit, ArrowDecodeError> =
        let elemWidth = if isLarge64 then 8L else 4L

        let reqOffBytes =
            if rowCount = 0 then
                0L
            else
                int64 (rowCount + 1) * elemWidth

        if int64 offsetsSlice.Length < reqOffBytes then
            Error(ArrowDecodeError.BufferTooSmall(colName, "offsets", reqOffBytes, int64 offsetsSlice.Length))
        elif rowCount = 0 then
            if int64 offsetsSlice.Length >= elemWidth then
                let o0 =
                    if isLarge64 then
                        offsetsSlice.ReadInt64LE 0
                    else
                        int64 (offsetsSlice.ReadInt32LE 0)

                if o0 < 0L then
                    Error(ArrowDecodeError.NonMonotonicOffsets(colName, 0, 0L, o0))
                elif o0 > int64 dataSlice.Length then
                    Error(ArrowDecodeError.OffsetOutOfBounds(colName, 0, o0, int64 dataSlice.Length))
                else
                    Ok()
            else
                Ok()
        else
            let readOff (idx: int) : int64 =
                if isLarge64 then
                    offsetsSlice.ReadInt64LE(idx * 8)
                else
                    int64 (offsetsSlice.ReadInt32LE(idx * 4))

            let o0 = readOff 0

            if o0 < 0L then
                Error(ArrowDecodeError.NonMonotonicOffsets(colName, 0, 0L, o0))
            elif o0 > int64 dataSlice.Length then
                Error(ArrowDecodeError.OffsetOutOfBounds(colName, 0, o0, int64 dataSlice.Length))
            else
                let mutable prev = o0
                let mutable r = 0
                let mutable err = ValueNone

                while err.IsNone && r < rowCount do
                    let cur = readOff (r + 1)

                    if cur < prev then
                        err <- ValueSome(ArrowDecodeError.NonMonotonicOffsets(colName, r, prev, cur))
                    elif cur > int64 dataSlice.Length then
                        err <-
                            ValueSome(ArrowDecodeError.OffsetOutOfBounds(colName, r + 1, cur, int64 dataSlice.Length))
                    else
                        if isRowPresent hasBitmap bitmap r then
                            let sliceLen = int (cur - prev)
                            let bad = Utf8Strict.firstInvalidOffset dataSlice (int prev) sliceLen

                            if bad >= 0 then
                                err <- ValueSome(ArrowDecodeError.InvalidUtf8(colName, r, bad))

                        prev <- cur
                        r <- r + 1

                match err with
                | ValueSome e -> Error e
                | ValueNone -> Ok()

    let private readDictIndex (width: DictIndexWidth) (valuesSlice: ByteView) (row: int) : int64 =
        match width with
        | DictIndexWidth.Int8 -> int64 (sbyte (valuesSlice.ByteAt row))
        | DictIndexWidth.UInt8 -> int64 (valuesSlice.ByteAt row)
        | DictIndexWidth.Int16 -> int64 (valuesSlice.ReadInt16LE(row * 2))
        | DictIndexWidth.UInt16 -> int64 (valuesSlice.ReadUInt16LE(row * 2))
        | DictIndexWidth.Int32 -> int64 (valuesSlice.ReadInt32LE(row * 4))
        | DictIndexWidth.UInt32 -> int64 (valuesSlice.ReadUInt32LE(row * 4))
        | DictIndexWidth.Int64 -> valuesSlice.ReadInt64LE(row * 8)

    let private decodeDictionaryEntries
        (colName: string)
        (isLarge64: bool)
        (options: ArrowReadOptions)
        (bodyLength: int64)
        (body: ByteView)
        (rb: WireRecordBatch)
        : Result<string option[], ArrowDecodeError> =
        if rb.Length < 0L then
            Error(ArrowDecodeError.InvalidFieldNode(colName, rb.Length, 0L, rb.Length))
        elif rb.Length > int64 options.MaxRowsPerBatch then
            Error(ArrowDecodeError.BudgetExceeded("MaxRowsPerBatch", rb.Length, int64 options.MaxRowsPerBatch))
        elif rb.Nodes.Length <> 1 then
            Error(ArrowDecodeError.FieldNodeCountMismatch(1, rb.Nodes.Length))
        elif rb.Buffers.Length <> 3 then
            Error(ArrowDecodeError.BufferCountMismatch(3, rb.Buffers.Length))
        else
            match validateBufferDescriptors options bodyLength rb.Buffers with
            | Error e -> Error e
            | Ok() ->
                let rowCount = int rb.Length
                let node = rb.Nodes[0]

                if node.Length <> rb.Length || node.NullCount < -1L || node.NullCount > rb.Length then
                    Error(ArrowDecodeError.InvalidFieldNode(colName, node.Length, node.NullCount, rb.Length))
                else
                    match validateValiditySlice colName rowCount node.NullCount body rb.Buffers[0] with
                    | Error e -> Error e
                    | Ok(struct (hasBmp, bmpSlice, _)) ->
                        let offDesc = rb.Buffers[1]
                        let valDesc = rb.Buffers[2]
                        let offSlice = body.Slice(int offDesc.Offset, int offDesc.Length)
                        let valSlice = body.Slice(int valDesc.Offset, int valDesc.Length)

                        match validateUtf8Slices colName isLarge64 rowCount hasBmp bmpSlice offSlice valSlice with
                        | Error e -> Error e
                        | Ok() ->
                            let entries = Array.zeroCreate<string option> rowCount

                            for r in 0 .. rowCount - 1 do
                                if not (isRowPresent hasBmp bmpSlice r) then
                                    entries[r] <- None
                                else
                                    let sOff, eOff =
                                        if isLarge64 then
                                            int (offSlice.ReadInt64LE(r * 8)), int (offSlice.ReadInt64LE((r + 1) * 8))
                                        else
                                            offSlice.ReadInt32LE(r * 4), offSlice.ReadInt32LE((r + 1) * 4)

                                    entries[r] <- Some(Utf8Strict.decodeValidated valSlice sOff (eOff - sOff))

                            Ok entries

    let private expectedBuffersForField (wf: WireField) : int =
        match wf.Dictionary with
        | Some _ -> 2
        | None ->
            match wf.Layout with
            | WireFieldLayout.Utf8Col
            | WireFieldLayout.LargeUtf8Col -> 3
            | _ -> 2

    let private fixedValueBytesRequired (wf: WireField) (rowCount: int) : int64 =
        match wf.Dictionary with
        | Some d -> int64 rowCount * int64 d.IndexWidth.ByteWidth
        | None ->
            match wf.Layout with
            | WireFieldLayout.BoolCol -> int64 ((rowCount + 7) / 8)
            | WireFieldLayout.Int32Col
            | WireFieldLayout.Date32Col -> int64 rowCount * 4L
            | WireFieldLayout.Int64Col
            | WireFieldLayout.Float64Col
            | WireFieldLayout.TimestampCol _ -> int64 rowCount * 8L
            | WireFieldLayout.Decimal128Col _ -> int64 rowCount * 16L
            | WireFieldLayout.Utf8Col
            | WireFieldLayout.LargeUtf8Col -> 0L

    let private validateRecordBatchSlices
        (options: ArrowReadOptions)
        (wireFields: WireField list)
        (dictionaries: Map<int64, string option[]>)
        (bodyLength: int64)
        (body: ByteView)
        (rb: WireRecordBatch)
        : Result<ValidatedBatchSlices, ArrowDecodeError> =
        if rb.Length < 0L then
            Error(ArrowDecodeError.InvalidFieldNode("", rb.Length, 0L, rb.Length))
        elif rb.Length > int64 options.MaxRowsPerBatch then
            Error(ArrowDecodeError.BudgetExceeded("MaxRowsPerBatch", rb.Length, int64 options.MaxRowsPerBatch))
        elif rb.Nodes.Length <> wireFields.Length then
            Error(ArrowDecodeError.FieldNodeCountMismatch(wireFields.Length, rb.Nodes.Length))
        else
            let expectedBufs = wireFields |> List.sumBy expectedBuffersForField

            if rb.Buffers.Length <> expectedBufs then
                Error(ArrowDecodeError.BufferCountMismatch(expectedBufs, rb.Buffers.Length))
            else
                match validateBufferDescriptors options bodyLength rb.Buffers with
                | Error e -> Error e
                | Ok() ->
                    let rowCount = int rb.Length
                    let cols = ResizeArray<ValidatedColumnSlices>(wireFields.Length)
                    let wfArr = List.toArray wireFields
                    let mutable bCursor = 0
                    let mutable cIdx = 0
                    let mutable err = ValueNone

                    while err.IsNone && cIdx < wfArr.Length do
                        let wf = wfArr[cIdx]
                        let colName = wf.Field.Name
                        let node = rb.Nodes[cIdx]

                        if node.Length <> rb.Length || node.NullCount < -1L || node.NullCount > rb.Length then
                            err <-
                                ValueSome(
                                    ArrowDecodeError.InvalidFieldNode(colName, node.Length, node.NullCount, rb.Length)
                                )
                        else
                            let valBmpDesc = rb.Buffers[bCursor]

                            match validateValiditySlice colName rowCount node.NullCount body valBmpDesc with
                            | Error e -> err <- ValueSome e
                            | Ok(struct (hasBmp, bmpSlice, actualNulls)) ->
                                match wf.Dictionary with
                                | Some dSpec ->
                                    let idxDesc = rb.Buffers[bCursor + 1]
                                    bCursor <- bCursor + 2
                                    let reqBytes = fixedValueBytesRequired wf rowCount

                                    if idxDesc.Length < reqBytes then
                                        err <-
                                            ValueSome(
                                                ArrowDecodeError.BufferTooSmall(
                                                    colName,
                                                    "dictionary-indices",
                                                    reqBytes,
                                                    idxDesc.Length
                                                )
                                            )
                                    else
                                        match Map.tryFind dSpec.Id dictionaries with
                                        | None ->
                                            err <- ValueSome(ArrowDecodeError.MissingDictionaryBatch(colName, dSpec.Id))
                                        | Some dictEntries ->
                                            let idxSlice = body.Slice(int idxDesc.Offset, int idxDesc.Length)
                                            let mutable r = 0

                                            while err.IsNone && r < rowCount do
                                                if isRowPresent hasBmp bmpSlice r then
                                                    let idx = readDictIndex dSpec.IndexWidth idxSlice r

                                                    if idx < 0L || idx >= int64 dictEntries.Length then
                                                        err <-
                                                            ValueSome(
                                                                ArrowDecodeError.DictionaryIndexOutOfBounds(
                                                                    colName,
                                                                    r,
                                                                    idx,
                                                                    dictEntries.Length
                                                                )
                                                            )

                                                r <- r + 1

                                            if err.IsNone then
                                                cols.Add
                                                    { WireField = wf
                                                      Length = rowCount
                                                      NullCount = actualNulls
                                                      HasValidityBitmap = hasBmp
                                                      ValiditySlice = bmpSlice
                                                      OffsetsSlice = body.Slice(0, 0)
                                                      ValuesSlice = idxSlice }
                                | None ->
                                    match wf.Layout with
                                    | WireFieldLayout.Utf8Col
                                    | WireFieldLayout.LargeUtf8Col ->
                                        let isLarge = (wf.Layout = WireFieldLayout.LargeUtf8Col)
                                        let offDesc = rb.Buffers[bCursor + 1]
                                        let datDesc = rb.Buffers[bCursor + 2]
                                        bCursor <- bCursor + 3
                                        let offSlice = body.Slice(int offDesc.Offset, int offDesc.Length)
                                        let datSlice = body.Slice(int datDesc.Offset, int datDesc.Length)

                                        match
                                            validateUtf8Slices
                                                colName
                                                isLarge
                                                rowCount
                                                hasBmp
                                                bmpSlice
                                                offSlice
                                                datSlice
                                        with
                                        | Error e -> err <- ValueSome e
                                        | Ok() ->
                                            cols.Add
                                                { WireField = wf
                                                  Length = rowCount
                                                  NullCount = actualNulls
                                                  HasValidityBitmap = hasBmp
                                                  ValiditySlice = bmpSlice
                                                  OffsetsSlice = offSlice
                                                  ValuesSlice = datSlice }
                                    | _ ->
                                        let valDesc = rb.Buffers[bCursor + 1]
                                        bCursor <- bCursor + 2
                                        let reqBytes = fixedValueBytesRequired wf rowCount

                                        if valDesc.Length < reqBytes then
                                            err <-
                                                ValueSome(
                                                    ArrowDecodeError.BufferTooSmall(
                                                        colName,
                                                        "values",
                                                        reqBytes,
                                                        valDesc.Length
                                                    )
                                                )
                                        else
                                            let valSlice = body.Slice(int valDesc.Offset, int valDesc.Length)

                                            cols.Add
                                                { WireField = wf
                                                  Length = rowCount
                                                  NullCount = actualNulls
                                                  HasValidityBitmap = hasBmp
                                                  ValiditySlice = bmpSlice
                                                  OffsetsSlice = body.Slice(0, 0)
                                                  ValuesSlice = valSlice }

                        cIdx <- cIdx + 1

                    match err with
                    | ValueSome e -> Error e
                    | ValueNone ->
                        Ok
                            { RowCount = rowCount
                              Columns = List.ofSeq cols }

    let private materialiseValidity (rowCount: int) (nullCount: int) (hasBmp: bool) (bmpSlice: ByteView) : Validity =
        if not hasBmp || nullCount = 0 || rowCount = 0 then
            AllValid
        else
            let mask = Array.zeroCreate<bool> rowCount

            for r in 0 .. rowCount - 1 do
                mask[r] <- readBit bmpSlice r

            Mask(Vector.adopt mask)

    let private materialiseColumn
        (dictionaries: Map<int64, string option[]>)
        (cs: ValidatedColumnSlices)
        : Result<Column, ArrowDecodeError> =
        let wf = cs.WireField
        let colName = wf.Field.Name
        let n = cs.Length

        let baseValidity =
            materialiseValidity n cs.NullCount cs.HasValidityBitmap cs.ValiditySlice

        match wf.Dictionary with
        | Some dSpec ->
            let dictEntries = Map.find dSpec.Id dictionaries
            let strs = Array.zeroCreate<string> n
            let mutable hasDictNull = false

            let maskArr =
                if cs.HasValidityBitmap && cs.NullCount > 0 then
                    Array.init n (fun r -> readBit cs.ValiditySlice r)
                else
                    null

            for r in 0 .. n - 1 do
                if isRowPresent cs.HasValidityBitmap cs.ValiditySlice r then
                    let idx = int (readDictIndex dSpec.IndexWidth cs.ValuesSlice r)

                    match dictEntries[idx] with
                    | Some s -> strs[r] <- s
                    | None ->
                        strs[r] <- ""
                        hasDictNull <- true

                        if not (isNull maskArr) then
                            maskArr[r] <- false
                else
                    strs[r] <- ""

            let finalValidity =
                if not hasDictNull then
                    baseValidity
                elif not (isNull maskArr) then
                    Validity.ofArray maskArr
                else
                    let m =
                        Array.init n (fun r ->
                            let idx = int (readDictIndex dSpec.IndexWidth cs.ValuesSlice r)
                            dictEntries[idx].IsSome)

                    Validity.ofArray m

            Ok(Column.ofStrs colName (Vector.adopt strs) finalValidity)
        | None ->
            match wf.Layout with
            | WireFieldLayout.Int32Col ->
                let arr = Array.zeroCreate<int> n
#if !FABLE_COMPILER
                if n > 0 && BitConverter.IsLittleEndian then
                    MemoryMarshal.Cast<byte, int>(cs.ValuesSlice.AsMemory().Span.Slice(0, n * 4)).CopyTo(Span<int>(arr))
                else
                    for r in 0 .. n - 1 do
                        arr[r] <- cs.ValuesSlice.ReadInt32LE(r * 4)
#else
                for r in 0 .. n - 1 do
                    arr[r] <- cs.ValuesSlice.ReadInt32LE(r * 4)
#endif
                Ok(Column.ofInts colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.Int64Col ->
                let arr = Array.zeroCreate<int64> n
#if !FABLE_COMPILER
                if n > 0 && BitConverter.IsLittleEndian then
                    MemoryMarshal
                        .Cast<byte, int64>(cs.ValuesSlice.AsMemory().Span.Slice(0, n * 8))
                        .CopyTo(Span<int64>(arr))
                else
                    for r in 0 .. n - 1 do
                        arr[r] <- cs.ValuesSlice.ReadInt64LE(r * 8)
#else
                for r in 0 .. n - 1 do
                    arr[r] <- cs.ValuesSlice.ReadInt64LE(r * 8)
#endif
                Ok(Column.ofInt64s colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.Float64Col ->
                let arr = Array.zeroCreate<float> n
#if !FABLE_COMPILER
                if n > 0 && BitConverter.IsLittleEndian then
                    MemoryMarshal
                        .Cast<byte, float>(cs.ValuesSlice.AsMemory().Span.Slice(0, n * 8))
                        .CopyTo(Span<float>(arr))
                else
                    for r in 0 .. n - 1 do
                        arr[r] <- cs.ValuesSlice.ReadFloat64LE(r * 8)
#else
                for r in 0 .. n - 1 do
                    arr[r] <- cs.ValuesSlice.ReadFloat64LE(r * 8)
#endif
                let mutable badRow = -1

                for r in 0 .. n - 1 do
                    if badRow < 0 && Validity.isPresent r baseValidity then
                        let v = arr[r]

                        if Double.IsNaN v || Double.IsInfinity v then
                            badRow <- r
                        elif v = 0.0 then
                            arr[r] <- 0.0
                    elif not (Validity.isPresent r baseValidity) then
                        arr[r] <- 0.0

                if badRow >= 0 then
                    Error(
                        ArrowDecodeError.InvalidCellValue(
                            colName,
                            badRow,
                            sprintf "non-finite Float64 value %g" arr[badRow]
                        )
                    )
                else
                    Ok(Column.ofFloats colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.BoolCol ->
                let arr = Array.zeroCreate<bool> n

                for r in 0 .. n - 1 do
                    arr[r] <-
                        if Validity.isPresent r baseValidity then
                            readBit cs.ValuesSlice r
                        else
                            false

                Ok(Column.ofBools colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.Date32Col ->
                let arr = Array.zeroCreate<int> n
#if !FABLE_COMPILER
                if n > 0 && BitConverter.IsLittleEndian then
                    MemoryMarshal.Cast<byte, int>(cs.ValuesSlice.AsMemory().Span.Slice(0, n * 4)).CopyTo(Span<int>(arr))
                else
                    for r in 0 .. n - 1 do
                        arr[r] <- cs.ValuesSlice.ReadInt32LE(r * 4)
#else
                for r in 0 .. n - 1 do
                    arr[r] <- cs.ValuesSlice.ReadInt32LE(r * 4)
#endif
                let mutable badRow = -1

                for r in 0 .. n - 1 do
                    if
                        badRow < 0
                        && Validity.isPresent r baseValidity
                        && not (TemporalText.isDayInRange arr[r])
                    then
                        badRow <- r
                    elif not (Validity.isPresent r baseValidity) then
                        arr[r] <- 0

                if badRow >= 0 then
                    Error(
                        ArrowDecodeError.InvalidCellValue(
                            colName,
                            badRow,
                            sprintf "Date32 day count %d outside canonical 0000-01-01..9999-12-31 range" arr[badRow]
                        )
                    )
                else
                    Ok(Column.ofDates colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.TimestampCol unit ->
                let secs = Array.zeroCreate<float> n
                let fracs = Array.zeroCreate<int> n
                let mutable anyFrac = false
                let mutable r = 0
                let mutable err = ValueNone

                while err.IsNone && r < n do
                    if Validity.isPresent r baseValidity then
                        let ticks = cs.ValuesSlice.ReadInt64LE(r * 8)

                        match TimestampWire.tryDecodeTicks unit ticks with
                        | Ok(struct (sec, frac)) ->
                            secs[r] <- sec
                            fracs[r] <- frac

                            if frac <> 0 then
                                anyFrac <- true
                        | Error detail -> err <- ValueSome(ArrowDecodeError.InvalidCellValue(colName, r, detail))

                    r <- r + 1

                match err with
                | ValueSome e -> Error e
                | ValueNone ->
                    let fracVecOpt = if anyFrac then Some(Vector.adopt fracs) else None
                    Ok(Column.ofTimestamps colName unit (Vector.adopt secs) fracVecOpt baseValidity)

            | WireFieldLayout.Decimal128Col(prec, scale) ->
                let arr = Array.zeroCreate<string> n
                let mutable r = 0
                let mutable err = ValueNone

                while err.IsNone && r < n do
                    if Validity.isPresent r baseValidity then
                        let lo = cs.ValuesSlice.ReadUInt64LE(r * 16)
                        let hi = cs.ValuesSlice.ReadUInt64LE(r * 16 + 8)

                        match Decimal128Wire.tryDecodeToCanonical prec scale lo hi with
                        | Ok canon -> arr[r] <- canon
                        | Error detail -> err <- ValueSome(ArrowDecodeError.InvalidCellValue(colName, r, detail))
                    else
                        arr[r] <- "0"

                    r <- r + 1

                match err with
                | ValueSome e -> Error e
                | ValueNone -> Ok(Column.ofDecimals colName (Vector.adopt arr) baseValidity)

            | WireFieldLayout.Utf8Col
            | WireFieldLayout.LargeUtf8Col ->
                let isLarge = (wf.Layout = WireFieldLayout.LargeUtf8Col)
                let arr = Array.zeroCreate<string> n

                for r in 0 .. n - 1 do
                    if Validity.isPresent r baseValidity then
                        let sOff, eOff =
                            if isLarge then
                                int (cs.OffsetsSlice.ReadInt64LE(r * 8)), int (cs.OffsetsSlice.ReadInt64LE((r + 1) * 8))
                            else
                                cs.OffsetsSlice.ReadInt32LE(r * 4), cs.OffsetsSlice.ReadInt32LE((r + 1) * 4)

                        arr[r] <- Utf8Strict.decodeValidated cs.ValuesSlice sOff (eOff - sOff)
                    else
                        arr[r] <- ""

                Ok(Column.ofStrs colName (Vector.adopt arr) baseValidity)

    /// Core state machine reading an entire Arrow IPC stream into validated slices (+ optional materialised tables).
    let private decodeStreamCore
        (options: ArrowReadOptions)
        (materialiseTables: bool)
        (stream: ByteView)
        : Result<Schema * ValidatedBatchSlices list * Table list, ArrowDecodeError> =
        if stream.Length = 0 then
            Error ArrowDecodeError.EmptyStream
        else
            let mutable pos = 0
            let mutable finishedEos = false
            let mutable schemaOpt: WireField list option = None
            let mutable dictionaries = Map.empty<int64, string option[]>
            let sliceBatches = ResizeArray<ValidatedBatchSlices>()
            let tableBatches = ResizeArray<Table>()
            let mutable totalRows = 0L
            let mutable err = ValueNone

            while err.IsNone && not finishedEos do
                if pos = stream.Length then
                    err <- ValueSome(ArrowDecodeError.MissingEndOfStream pos)
                elif stream.Length - pos < 8 then
                    err <- ValueSome(ArrowDecodeError.TruncatedFrame(pos, 8, stream.Length - pos))
                else
                    let frameOffset = pos
                    let cont = stream.ReadUInt32LE pos

                    if cont <> ContinuationMarker then
                        err <- ValueSome(ArrowDecodeError.InvalidContinuationMarker(frameOffset, cont))
                    else
                        let metaLen = stream.ReadInt32LE(pos + 4)

                        if metaLen = 0 then
                            pos <- pos + 8

                            match schemaOpt with
                            | None -> err <- ValueSome ArrowDecodeError.MissingSchema
                            | Some _ ->
                                if pos < stream.Length then
                                    err <-
                                        ValueSome(
                                            ArrowDecodeError.TrailingBytesAfterEndOfStream(pos, stream.Length - pos)
                                        )
                                else
                                    finishedEos <- true
                        elif metaLen < 0 || (metaLen &&& 7) <> 0 then
                            err <- ValueSome(ArrowDecodeError.InvalidMetadataLength(frameOffset, metaLen))
                        elif metaLen > options.MaxMetadataBytes then
                            err <-
                                ValueSome(
                                    ArrowDecodeError.BudgetExceeded(
                                        "MaxMetadataBytes",
                                        int64 metaLen,
                                        int64 options.MaxMetadataBytes
                                    )
                                )
                        elif metaLen > stream.Length - (pos + 8) then
                            err <-
                                ValueSome(
                                    ArrowDecodeError.TruncatedFrame(frameOffset, 8 + metaLen, stream.Length - pos)
                                )
                        else
                            let metaView = stream.Slice(pos + 8, metaLen)
                            let bodyStart = pos + 8 + metaLen

                            match parseMessage frameOffset options metaView with
                            | Error e -> err <- ValueSome e
                            | Ok msg ->
                                if msg.BodyLength < 0L || (msg.BodyLength &&& 7L) <> 0L then
                                    err <- ValueSome(ArrowDecodeError.InvalidBodyLength(frameOffset, msg.BodyLength))
                                elif msg.BodyLength > options.MaxBodyBytes then
                                    err <-
                                        ValueSome(
                                            ArrowDecodeError.BudgetExceeded(
                                                "MaxBodyBytes",
                                                msg.BodyLength,
                                                options.MaxBodyBytes
                                            )
                                        )
                                elif msg.BodyLength > int64 (stream.Length - bodyStart) then
                                    err <-
                                        ValueSome(
                                            ArrowDecodeError.TruncatedBody(
                                                bodyStart,
                                                msg.BodyLength,
                                                stream.Length - bodyStart
                                            )
                                        )
                                else
                                    let bodyView = stream.Slice(bodyStart, int msg.BodyLength)
                                    pos <- bodyStart + int msg.BodyLength

                                    match msg.Header with
                                    | WireMessageHeader.Schema wfs ->
                                        if schemaOpt.IsSome then
                                            err <- ValueSome(ArrowDecodeError.DuplicateSchema frameOffset)
                                        elif msg.BodyLength <> 0L then
                                            err <-
                                                ValueSome(
                                                    ArrowDecodeError.InvalidBodyLength(frameOffset, msg.BodyLength)
                                                )
                                        else
                                            schemaOpt <- Some wfs

                                    | WireMessageHeader.DictionaryBatch db ->
                                        match schemaOpt with
                                        | None -> err <- ValueSome ArrowDecodeError.MissingSchema
                                        | Some wfs ->
                                            let matching =
                                                wfs
                                                |> List.tryFind (fun wf ->
                                                    match wf.Dictionary with
                                                    | Some d -> d.Id = db.Id
                                                    | None -> false)

                                            let colName, isLarge =
                                                match matching with
                                                | Some wf -> wf.Field.Name, (wf.Layout = WireFieldLayout.LargeUtf8Col)
                                                | None -> sprintf "dictionary:%d" db.Id, false

                                            match
                                                decodeDictionaryEntries
                                                    colName
                                                    isLarge
                                                    options
                                                    msg.BodyLength
                                                    bodyView
                                                    db.Data
                                            with
                                            | Error e -> err <- ValueSome e
                                            | Ok entries ->
                                                let updated =
                                                    if db.IsDelta then
                                                        match Map.tryFind db.Id dictionaries with
                                                        | Some prev -> Array.append prev entries
                                                        | None -> entries
                                                    else
                                                        entries

                                                if updated.Length > options.MaxRowsPerBatch then
                                                    err <-
                                                        ValueSome(
                                                            ArrowDecodeError.BudgetExceeded(
                                                                "MaxRowsPerBatch",
                                                                int64 updated.Length,
                                                                int64 options.MaxRowsPerBatch
                                                            )
                                                        )
                                                else
                                                    dictionaries <- Map.add db.Id updated dictionaries

                                    | WireMessageHeader.RecordBatch rb ->
                                        match schemaOpt with
                                        | None -> err <- ValueSome ArrowDecodeError.MissingSchema
                                        | Some wfs ->
                                            if sliceBatches.Count + 1 > options.MaxBatches then
                                                err <-
                                                    ValueSome(
                                                        ArrowDecodeError.BudgetExceeded(
                                                            "MaxBatches",
                                                            int64 (sliceBatches.Count + 1),
                                                            int64 options.MaxBatches
                                                        )
                                                    )
                                            else
                                                match
                                                    validateRecordBatchSlices
                                                        options
                                                        wfs
                                                        dictionaries
                                                        msg.BodyLength
                                                        bodyView
                                                        rb
                                                with
                                                | Error e -> err <- ValueSome e
                                                | Ok validated ->
                                                    let nextTotal = totalRows + int64 validated.RowCount

                                                    if nextTotal > int64 options.MaxTotalRows then
                                                        err <-
                                                            ValueSome(
                                                                ArrowDecodeError.BudgetExceeded(
                                                                    "MaxTotalRows",
                                                                    nextTotal,
                                                                    int64 options.MaxTotalRows
                                                                )
                                                            )
                                                    else
                                                        totalRows <- nextTotal
                                                        sliceBatches.Add validated

                                                        if materialiseTables then
                                                            let cols = ResizeArray<Column>(validated.Columns.Length)

                                                            for cs in validated.Columns do
                                                                if err.IsNone then
                                                                    match materialiseColumn dictionaries cs with
                                                                    | Ok col -> cols.Add col
                                                                    | Error e -> err <- ValueSome e

                                                            if err.IsNone then
                                                                let schema = wfs |> List.map _.Field

                                                                tableBatches.Add
                                                                    { Schema = schema
                                                                      Columns = List.ofSeq cols }

            match err, schemaOpt with
            | ValueSome e, _ -> Error e
            | ValueNone, None -> Error ArrowDecodeError.MissingSchema
            | ValueNone, Some wfs ->
                let schema = wfs |> List.map _.Field
                Ok(schema, List.ofSeq sliceBatches, List.ofSeq tableBatches)

    /// Concatenate 0, 1 or many `Table` batches sharing `schema` into a single `Table`.
    let private concatTables (schema: Schema) (batches: Table list) : Table =
        match batches with
        | [] ->
            let emptyCols =
                schema
                |> List.map (fun f ->
                    match f.Type with
                    | IntType -> Column.ofInts f.Name (Vector.adopt [||]) AllValid
                    | Int64Type -> Column.ofInt64s f.Name (Vector.adopt [||]) AllValid
                    | FloatType -> Column.ofFloats f.Name (Vector.adopt [||]) AllValid
                    | BoolType -> Column.ofBools f.Name (Vector.adopt [||]) AllValid
                    | StringType -> Column.ofStrs f.Name (Vector.adopt [||]) AllValid
                    | DateType -> Column.ofDates f.Name (Vector.adopt [||]) AllValid
                    | TimestampType u -> Column.ofTimestamps f.Name u (Vector.adopt [||]) None AllValid
                    | DecimalType -> Column.ofDecimals f.Name (Vector.adopt [||]) AllValid)

            { Schema = schema; Columns = emptyCols }
        | [ single ] -> single
        | many ->
            let nonEmpty = many |> List.filter (fun b -> Table.rowCount b > 0)

            match nonEmpty with
            | [] -> List.head many
            | [ single ] -> single
            | active ->
                let totalRows = active |> List.sumBy Table.rowCount

                let concatValidity (cols: Column list) : Validity =
                    let anyNull =
                        cols
                        |> List.exists (fun c ->
                            match Column.validity c with
                            | AllValid -> false
                            | Mask _ -> true)

                    if not anyNull then
                        AllValid
                    else
                        let mask = Array.zeroCreate<bool> totalRows
                        let mutable pos = 0

                        for c in cols do
                            let len = Column.length c

                            match Column.validity c with
                            | AllValid ->
                                for i in 0 .. len - 1 do
                                    mask[pos + i] <- true
                            | Mask m ->
                                for i in 0 .. len - 1 do
                                    mask[pos + i] <- m[i]

                            pos <- pos + len

                        Validity.ofArray mask

                let mergedCols =
                    schema
                    |> List.map (fun f ->
                        let cols = active |> List.map (fun b -> (Table.tryColumn f.Name b).Value)
                        let validity = concatValidity cols

                        match f.Type with
                        | IntType ->
                            let out = Array.zeroCreate<int> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryInts c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofInts f.Name (Vector.adopt out) validity
                        | Int64Type ->
                            let out = Array.zeroCreate<int64> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryInt64s c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofInt64s f.Name (Vector.adopt out) validity
                        | FloatType ->
                            let out = Array.zeroCreate<float> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryFloats c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofFloats f.Name (Vector.adopt out) validity
                        | BoolType ->
                            let out = Array.zeroCreate<bool> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryBools c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofBools f.Name (Vector.adopt out) validity
                        | StringType ->
                            let out = Array.zeroCreate<string> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryStrs c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofStrs f.Name (Vector.adopt out) validity
                        | DateType ->
                            let out = Array.zeroCreate<int> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryDates c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofDates f.Name (Vector.adopt out) validity
                        | TimestampType u ->
                            let secs = Array.zeroCreate<float> totalRows
                            let fracs = Array.zeroCreate<int> totalRows
                            let mutable anyFrac = false
                            let mutable pos = 0

                            for c in cols do
                                let tv = (Column.tryTimestamps c).Value

                                for i in 0 .. tv.Seconds.Length - 1 do
                                    secs[pos + i] <- tv.Seconds[i]

                                    match tv.Fraction with
                                    | Some fv ->
                                        let fr = fv[i]
                                        fracs[pos + i] <- fr

                                        if fr <> 0 then
                                            anyFrac <- true
                                    | None -> ()

                                pos <- pos + tv.Seconds.Length

                            let fracOpt = if anyFrac then Some(Vector.adopt fracs) else None
                            Column.ofTimestamps f.Name u (Vector.adopt secs) fracOpt validity
                        | DecimalType ->
                            let out = Array.zeroCreate<string> totalRows
                            let mutable pos = 0

                            for c in cols do
                                let xs = (Column.tryDecimals c).Value

                                for i in 0 .. xs.Length - 1 do
                                    out[pos + i] <- xs[i]

                                pos <- pos + xs.Length

                            Column.ofDecimals f.Name (Vector.adopt out) validity)

                { Schema = schema
                  Columns = mergedCols }

    /// Decode an Apache Arrow IPC stream from a `byte[]` under explicit `options` (portable across .NET and Fable).
    let readStreamBytesWith (options: ArrowReadOptions) (bytes: byte[]) : Result<ArrowStream, ArrowDecodeError> =
        decodeStreamCore options true (ByteView.OfBytes bytes)
        |> Result.map (fun (schema, _, batches) -> { Schema = schema; Batches = batches })

    /// Decode an Apache Arrow IPC stream from a `byte[]` under `ArrowReadOptions.defaults` (portable across .NET and Fable).
    let readStreamBytes (bytes: byte[]) : Result<ArrowStream, ArrowDecodeError> =
        readStreamBytesWith ArrowReadOptions.defaults bytes

    /// Decode an Apache Arrow IPC stream from a `byte[]` and concatenate all batches into one `Table` (portable across .NET and Fable).
    let readTableBytes (bytes: byte[]) : Result<Table, ArrowDecodeError> =
        readStreamBytes bytes |> Result.map (fun s -> concatTables s.Schema s.Batches)

#if !FABLE_COMPILER
    /// Validate an Apache Arrow IPC stream over `ReadOnlyMemory<byte>` under explicit `options` and return zero-copy `ReadOnlyMemory<byte>` buffer views.
    let readStreamViewWith
        (options: ArrowReadOptions)
        (memory: System.ReadOnlyMemory<byte>)
        : Result<ArrowStreamView, ArrowDecodeError> =
        decodeStreamCore options false (ByteView memory)
        |> Result.map (fun (schema, sliceBatches, _) ->
            let batchViews =
                sliceBatches
                |> List.map (fun sb ->
                    let colViews: ArrowColumnView list =
                        sb.Columns
                        |> List.map (fun cs ->
                            ({ Field = cs.WireField.Field
                               Length = cs.Length
                               NullCount = cs.NullCount
                               ValidityBitmap = cs.ValiditySlice.AsMemory()
                               Offsets = cs.OffsetsSlice.AsMemory()
                               Values = cs.ValuesSlice.AsMemory()
                               DictionaryId = cs.WireField.Dictionary |> Option.map _.Id }
                            : ArrowColumnView))

                    ({ RowCount = sb.RowCount
                       Columns = colViews }
                    : ArrowBatchView))

            { Schema = schema
              Batches = batchViews })

    /// Validate an Apache Arrow IPC stream over `ReadOnlyMemory<byte>` under `ArrowReadOptions.defaults` and return zero-copy `ReadOnlyMemory<byte>` buffer views.
    let readStreamView (memory: System.ReadOnlyMemory<byte>) : Result<ArrowStreamView, ArrowDecodeError> =
        readStreamViewWith ArrowReadOptions.defaults memory

    /// Decode an Apache Arrow IPC stream over `ReadOnlyMemory<byte>` under explicit `options` into materialised `Table` batches.
    let readStreamWith
        (options: ArrowReadOptions)
        (memory: System.ReadOnlyMemory<byte>)
        : Result<ArrowStream, ArrowDecodeError> =
        decodeStreamCore options true (ByteView memory)
        |> Result.map (fun (schema, _, batches) -> { Schema = schema; Batches = batches })

    /// Decode an Apache Arrow IPC stream over `ReadOnlyMemory<byte>` under `ArrowReadOptions.defaults` into materialised `Table` batches.
    let readStream (memory: System.ReadOnlyMemory<byte>) : Result<ArrowStream, ArrowDecodeError> =
        readStreamWith ArrowReadOptions.defaults memory

    /// Decode an Apache Arrow IPC stream over `ReadOnlyMemory<byte>` and concatenate all batches into one `Table`.
    let readTable (memory: System.ReadOnlyMemory<byte>) : Result<Table, ArrowDecodeError> =
        readStream memory |> Result.map (fun s -> concatTables s.Schema s.Batches)
#endif
