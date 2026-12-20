namespace Fuaran.Core

open System
open Fuaran.Core.ArrowPrimitives

/// Pure, total LangSec FlatBuffers reader and writer for Apache Arrow `Message.fbs` and `Schema.fbs` (Phase 913, DECISIONS.md D321).
module internal ArrowFlatBuffers =

    // ---- Arrow FlatBuffers wire constants (Schema.fbs / Message.fbs) ----

    [<Literal>]
    let MetadataVersionV4 = 3s

    [<Literal>]
    let MetadataVersionV5 = 4s

    [<Literal>]
    let HeaderNone = 0uy

    [<Literal>]
    let HeaderSchema = 1uy

    [<Literal>]
    let HeaderDictionaryBatch = 2uy

    [<Literal>]
    let HeaderRecordBatch = 3uy

    [<Literal>]
    let TypeInt = 2uy

    [<Literal>]
    let TypeFloatingPoint = 3uy

    [<Literal>]
    let TypeUtf8 = 5uy

    [<Literal>]
    let TypeBool = 6uy

    [<Literal>]
    let TypeDecimal = 7uy

    [<Literal>]
    let TypeDate = 8uy

    [<Literal>]
    let TypeTimestamp = 10uy

    [<Literal>]
    let TypeLargeUtf8 = 20uy

    [<Literal>]
    let FloatPrecisionDouble = 2s

    [<Literal>]
    let DateUnitDay = 0s

    [<Literal>]
    let DateUnitMillisecond = 1s

    // ---- Internal AST of Arrow IPC metadata ----

    [<RequireQualifiedAccess>]
    type DictIndexWidth =
        | Int8
        | UInt8
        | Int16
        | UInt16
        | Int32
        | UInt32
        | Int64

        member w.ByteWidth =
            match w with
            | Int8
            | UInt8 -> 1
            | Int16
            | UInt16 -> 2
            | Int32
            | UInt32 -> 4
            | Int64 -> 8

    type DictSpec =
        { Id: int64
          IndexWidth: DictIndexWidth }

    [<RequireQualifiedAccess>]
    type WireFieldLayout =
        | Int32Col
        | Int64Col
        | Float64Col
        | BoolCol
        | Utf8Col
        | LargeUtf8Col
        | Date32Col
        | TimestampCol of unit: TimeUnit
        | Decimal128Col of precision: int * scale: int

        member l.ColumnType: ColumnType =
            match l with
            | Int32Col -> IntType
            | Int64Col -> Int64Type
            | Float64Col -> FloatType
            | BoolCol -> BoolType
            | Utf8Col
            | LargeUtf8Col -> StringType
            | Date32Col -> DateType
            | TimestampCol u -> TimestampType u
            | Decimal128Col _ -> DecimalType

    type WireField =
        { Field: Field
          Nullable: bool
          Layout: WireFieldLayout
          Dictionary: DictSpec option }

    [<Struct>]
    type WireFieldNode = { Length: int64; NullCount: int64 }

    [<Struct>]
    type WireBufferDesc = { Offset: int64; Length: int64 }

    type WireRecordBatch =
        { Length: int64
          Nodes: WireFieldNode[]
          Buffers: WireBufferDesc[] }

    type WireDictionaryBatch =
        { Id: int64
          Data: WireRecordBatch
          IsDelta: bool }

    [<RequireQualifiedAccess>]
    type WireMessageHeader =
        | Schema of fields: WireField list
        | DictionaryBatch of batch: WireDictionaryBatch
        | RecordBatch of batch: WireRecordBatch

    type WireMessage =
        { Version: int16
          BodyLength: int64
          Header: WireMessageHeader }

    // =========================================================================
    //  Total FlatBuffers Reader (zero exceptions on hostile/corrupted frames)
    // =========================================================================

    [<Struct>]
    type private FbTable =
        { TablePos: int
          VTablePos: int
          VTableSize: int
          ObjectSize: int }

    let private malformed (streamOffset: int) (detail: string) : ArrowDecodeError =
        ArrowDecodeError.MalformedFlatBuffer(streamOffset, detail)

    let private readFbTable (streamOffset: int) (meta: ByteView) (tablePos: int) : Result<FbTable, ArrowDecodeError> =
        if tablePos < 4 || tablePos > meta.Length - 4 || (tablePos &&& 3) <> 0 then
            Error(malformed streamOffset (sprintf "table position %d out of bounds or unaligned" tablePos))
        else
            let soffset = meta.ReadInt32LE tablePos
            let vtPos64 = int64 tablePos - int64 soffset

            if vtPos64 < 4L || vtPos64 > int64 (meta.Length - 4) || (vtPos64 &&& 1L) <> 0L then
                Error(malformed streamOffset (sprintf "vtable position %d out of bounds or unaligned" vtPos64))
            else
                let vtPos = int vtPos64
                let vtSize = int (meta.ReadUInt16LE vtPos)
                let objSize = int (meta.ReadUInt16LE(vtPos + 2))

                if vtSize < 4 || (vtSize &&& 1) <> 0 || vtPos > meta.Length - vtSize then
                    Error(malformed streamOffset (sprintf "invalid vtable size %d at %d" vtSize vtPos))
                elif objSize < 4 || tablePos > meta.Length - objSize then
                    Error(malformed streamOffset (sprintf "invalid table object size %d at %d" objSize tablePos))
                else
                    Ok
                        { TablePos = tablePos
                          VTablePos = vtPos
                          VTableSize = vtSize
                          ObjectSize = objSize }

    let private tryFieldPos
        (streamOffset: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slotIndex: int)
        (width: int)
        : Result<int option, ArrowDecodeError> =
        let vslot = 4 + 2 * slotIndex

        if vslot + 2 > tbl.VTableSize then
            Ok None
        else
            let rel = int (meta.ReadUInt16LE(tbl.VTablePos + vslot))

            if rel = 0 then
                Ok None
            elif rel < 4 || rel > tbl.ObjectSize - width then
                Error(
                    malformed
                        streamOffset
                        (sprintf
                            "field slot %d relative offset %d (width %d) outside object size %d"
                            slotIndex
                            rel
                            width
                            tbl.ObjectSize)
                )
            else
                Ok(Some(tbl.TablePos + rel))

    let private readByteField (streamOffset: int) (meta: ByteView) (tbl: FbTable) (slot: int) (def: byte) =
        tryFieldPos streamOffset meta tbl slot 1
        |> Result.map (function
            | Some p -> meta.ByteAt p
            | None -> def)

    let private readBoolField (streamOffset: int) (meta: ByteView) (tbl: FbTable) (slot: int) (def: bool) =
        readByteField streamOffset meta tbl slot (if def then 1uy else 0uy)
        |> Result.map (fun b -> b <> 0uy)

    let private readInt16Field (streamOffset: int) (meta: ByteView) (tbl: FbTable) (slot: int) (def: int16) =
        tryFieldPos streamOffset meta tbl slot 2
        |> Result.map (function
            | Some p -> meta.ReadInt16LE p
            | None -> def)

    let private readInt32Field (streamOffset: int) (meta: ByteView) (tbl: FbTable) (slot: int) (def: int) =
        tryFieldPos streamOffset meta tbl slot 4
        |> Result.map (function
            | Some p -> meta.ReadInt32LE p
            | None -> def)

    let private readInt64Field (streamOffset: int) (meta: ByteView) (tbl: FbTable) (slot: int) (def: int64) =
        tryFieldPos streamOffset meta tbl slot 8
        |> Result.map (function
            | Some p -> meta.ReadInt64LE p
            | None -> def)

    let private followUOffset (streamOffset: int) (meta: ByteView) (slotPos: int) : Result<int, ArrowDecodeError> =
        if slotPos < 0 || slotPos > meta.Length - 4 then
            Error(malformed streamOffset (sprintf "uoffset slot %d out of bounds" slotPos))
        else
            let uoff = meta.ReadUInt32LE slotPos
            let target64 = int64 slotPos + int64 uoff

            if uoff < 4u || target64 > int64 (meta.Length - 4) || (target64 &&& 3L) <> 0L then
                Error(
                    malformed
                        streamOffset
                        (sprintf "uoffset %u at %d points outside metadata or is unaligned" uoff slotPos)
                )
            else
                Ok(int target64)

    let private readOptString
        (streamOffset: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slot: int)
        : Result<string option, ArrowDecodeError> =
        match tryFieldPos streamOffset meta tbl slot 4 with
        | Error e -> Error e
        | Ok None -> Ok None
        | Ok(Some slotPos) ->
            match followUOffset streamOffset meta slotPos with
            | Error e -> Error e
            | Ok strPos ->
                let byteLen = meta.ReadInt32LE strPos

                if byteLen < 0 || int64 strPos + 4L + int64 byteLen > int64 meta.Length then
                    Error(
                        malformed streamOffset (sprintf "string length %d at %d exceeds metadata bounds" byteLen strPos)
                    )
                else
                    let bad = Utf8Strict.firstInvalidOffset meta (strPos + 4) byteLen

                    if bad >= 0 then
                        Error(malformed streamOffset (sprintf "invalid UTF-8 in metadata string at byte %d" bad))
                    else
                        Ok(Some(Utf8Strict.decodeValidated meta (strPos + 4) byteLen))

    let private readOptChildTable
        (streamOffset: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slot: int)
        : Result<FbTable option, ArrowDecodeError> =
        match tryFieldPos streamOffset meta tbl slot 4 with
        | Error e -> Error e
        | Ok None -> Ok None
        | Ok(Some slotPos) ->
            followUOffset streamOffset meta slotPos
            |> Result.bind (readFbTable streamOffset meta)
            |> Result.map Some

    let private readTableVector
        (streamOffset: int)
        (limitName: string)
        (maxCount: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slot: int)
        : Result<FbTable[], ArrowDecodeError> =
        match tryFieldPos streamOffset meta tbl slot 4 with
        | Error e -> Error e
        | Ok None -> Ok [||]
        | Ok(Some slotPos) ->
            match followUOffset streamOffset meta slotPos with
            | Error e -> Error e
            | Ok vecPos ->
                let count = meta.ReadInt32LE vecPos

                if count < 0 then
                    Error(malformed streamOffset (sprintf "negative table vector length %d" count))
                elif count > maxCount then
                    Error(ArrowDecodeError.BudgetExceeded(limitName, int64 count, int64 maxCount))
                elif int64 vecPos + 4L + int64 count * 4L > int64 meta.Length then
                    Error(
                        malformed
                            streamOffset
                            (sprintf "table vector of %d items at %d exceeds metadata bounds" count vecPos)
                    )
                else
                    let out = Array.zeroCreate<FbTable> count
                    let mutable i = 0
                    let mutable err = ValueNone

                    while err.IsNone && i < count do
                        let elemSlot = vecPos + 4 + i * 4

                        match
                            followUOffset streamOffset meta elemSlot
                            |> Result.bind (readFbTable streamOffset meta)
                        with
                        | Ok child ->
                            out[i] <- child
                            i <- i + 1
                        | Error e -> err <- ValueSome e

                    match err with
                    | ValueSome e -> Error e
                    | ValueNone -> Ok out

    let private readKeyValues
        (streamOffset: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slot: int)
        : Result<(string * string) list, ArrowDecodeError> =
        match readTableVector streamOffset "MaxCustomMetadata" 4096 meta tbl slot with
        | Error e -> Error e
        | Ok kvTables ->
            let acc = ResizeArray<string * string>(kvTables.Length)
            let mutable i = 0
            let mutable err = ValueNone

            while err.IsNone && i < kvTables.Length do
                let kv = kvTables[i]

                match readOptString streamOffset meta kv 0, readOptString streamOffset meta kv 1 with
                | Ok kOpt, Ok vOpt ->
                    acc.Add(Option.defaultValue "" kOpt, Option.defaultValue "" vOpt)
                    i <- i + 1
                | Error e, _
                | _, Error e -> err <- ValueSome e

            match err with
            | ValueSome e -> Error e
            | ValueNone -> Ok(List.ofSeq acc)

    /// Restore `Field` metadata from Arrow `Field.custom_metadata` (DECISIONS.md D321.2).
    let private applyCustomMetadata
        (colName: string)
        (colType: ColumnType)
        (kvs: (string * string) list)
        : Result<Field, ArrowDecodeError> =
        let mutable field = Field.create colName colType
        let mutable err = ValueNone

        for k, v in kvs do
            if err.IsNone then
                if k = "fuaran:unit" then
                    match Unit.parse v with
                    | Ok u -> field <- Field.withUnit u field
                    | Error ue -> err <- ValueSome(ArrowDecodeError.InvalidFieldMetadata(colName, k, sprintf "%A" ue))
                elif k = "fuaran:label" then
                    field <- Field.withLabel v field
                elif k = "fuaran:description" then
                    field <- Field.withDescription v field
                elif k.StartsWith("fuaran:ext:", StringComparison.Ordinal) then
                    field <- Field.withExt (k.Substring "fuaran:ext:".Length) v field
                else
                    field <- Field.withExt k v field

        match err with
        | ValueSome e -> Error e
        | ValueNone -> Ok field

    let private isAcceptedUtcTimezone (tzOpt: string option) : bool =
        match tzOpt with
        | None
        | Some ""
        | Some "UTC"
        | Some "utc"
        | Some "Z"
        | Some "+00:00"
        | Some "Etc/UTC" -> true
        | _ -> false

    let private parseDictIndexWidth
        (streamOffset: int)
        (colName: string)
        (meta: ByteView)
        (dictTbl: FbTable)
        : Result<DictIndexWidth, ArrowDecodeError> =
        match readOptChildTable streamOffset meta dictTbl 1 with
        | Error e -> Error e
        | Ok None -> Ok DictIndexWidth.Int32
        | Ok(Some intTbl) ->
            match readInt32Field streamOffset meta intTbl 0 32, readBoolField streamOffset meta intTbl 1 true with
            | Ok 8, Ok true -> Ok DictIndexWidth.Int8
            | Ok 8, Ok false -> Ok DictIndexWidth.UInt8
            | Ok 16, Ok true -> Ok DictIndexWidth.Int16
            | Ok 16, Ok false -> Ok DictIndexWidth.UInt16
            | Ok 32, Ok true -> Ok DictIndexWidth.Int32
            | Ok 32, Ok false -> Ok DictIndexWidth.UInt32
            | Ok 64, Ok true -> Ok DictIndexWidth.Int64
            | Ok bw, Ok signed ->
                Error(
                    ArrowDecodeError.UnsupportedArrowType(
                        colName,
                        sprintf "Dictionary index Int(bitWidth=%d, isSigned=%b)" bw signed
                    )
                )
            | Error e, _
            | _, Error e -> Error e

    let private parseWireField
        (streamOffset: int)
        (meta: ByteView)
        (fieldTbl: FbTable)
        : Result<WireField, ArrowDecodeError> =
        match
            readOptString streamOffset meta fieldTbl 0,
            readBoolField streamOffset meta fieldTbl 1 false,
            readByteField streamOffset meta fieldTbl 2 0uy,
            readOptChildTable streamOffset meta fieldTbl 3,
            readOptChildTable streamOffset meta fieldTbl 4,
            readTableVector streamOffset "MaxFieldChildren" 64 meta fieldTbl 5,
            readKeyValues streamOffset meta fieldTbl 6
        with
        | Error e, _, _, _, _, _, _
        | _, Error e, _, _, _, _, _
        | _, _, Error e, _, _, _, _
        | _, _, _, Error e, _, _, _
        | _, _, _, _, Error e, _, _
        | _, _, _, _, _, Error e, _
        | _, _, _, _, _, _, Error e -> Error e
        | Ok nameOpt, Ok nullable, Ok typeTag, Ok typeTblOpt, Ok dictTblOpt, Ok children, Ok kvs ->
            let colName = Option.defaultValue "" nameOpt

            if children.Length > 0 then
                Error(ArrowDecodeError.UnsupportedArrowType(colName, "nested child fields are not supported"))
            else
                match typeTblOpt with
                | None -> Error(malformed streamOffset (sprintf "field '%s' is missing its type table" colName))
                | Some typeTbl ->
                    let layoutRes =
                        match typeTag with
                        | TypeInt ->
                            match
                                readInt32Field streamOffset meta typeTbl 0 0,
                                readBoolField streamOffset meta typeTbl 1 false
                            with
                            | Ok 32, Ok true -> Ok WireFieldLayout.Int32Col
                            | Ok 64, Ok true -> Ok WireFieldLayout.Int64Col
                            | Ok bw, Ok signed ->
                                Error(
                                    ArrowDecodeError.UnsupportedArrowType(
                                        colName,
                                        sprintf "Int(bitWidth=%d, isSigned=%b)" bw signed
                                    )
                                )
                            | Error e, _
                            | _, Error e -> Error e
                        | TypeFloatingPoint ->
                            match readInt16Field streamOffset meta typeTbl 0 0s with
                            | Ok FloatPrecisionDouble -> Ok WireFieldLayout.Float64Col
                            | Ok prec ->
                                Error(
                                    ArrowDecodeError.UnsupportedArrowType(
                                        colName,
                                        sprintf "FloatingPoint(precision=%d)" prec
                                    )
                                )
                            | Error e -> Error e
                        | TypeBool -> Ok WireFieldLayout.BoolCol
                        | TypeUtf8 -> Ok WireFieldLayout.Utf8Col
                        | TypeLargeUtf8 -> Ok WireFieldLayout.LargeUtf8Col
                        | TypeDate ->
                            // Schema.fbs declares `unit: DateUnit = MILLISECOND` (default 1s)!
                            match readInt16Field streamOffset meta typeTbl 0 DateUnitMillisecond with
                            | Ok DateUnitDay -> Ok WireFieldLayout.Date32Col
                            | Ok unit ->
                                Error(ArrowDecodeError.UnsupportedArrowType(colName, sprintf "Date(unit=%d)" unit))
                            | Error e -> Error e
                        | TypeTimestamp ->
                            match
                                readInt16Field streamOffset meta typeTbl 0 0s, readOptString streamOffset meta typeTbl 1
                            with
                            | Error e, _
                            | _, Error e -> Error e
                            | Ok unitCode, Ok tzOpt ->
                                if not (isAcceptedUtcTimezone tzOpt) then
                                    Error(ArrowDecodeError.UnsupportedTimezone(colName, Option.defaultValue "" tzOpt))
                                else
                                    match unitCode with
                                    | 0s -> Ok(WireFieldLayout.TimestampCol TimeUnit.Seconds)
                                    | 1s -> Ok(WireFieldLayout.TimestampCol TimeUnit.Milliseconds)
                                    | 2s -> Ok(WireFieldLayout.TimestampCol TimeUnit.Microseconds)
                                    | 3s -> Ok(WireFieldLayout.TimestampCol TimeUnit.Nanoseconds)
                                    | u ->
                                        Error(
                                            ArrowDecodeError.UnsupportedArrowType(
                                                colName,
                                                sprintf "Timestamp(unit=%d)" u
                                            )
                                        )
                        | TypeDecimal ->
                            // Schema.fbs declares `bitWidth: int = 128` (default 128 when slot 2 is omitted)!
                            match
                                readInt32Field streamOffset meta typeTbl 0 0,
                                readInt32Field streamOffset meta typeTbl 1 0,
                                readInt32Field streamOffset meta typeTbl 2 128
                            with
                            | Error e, _, _
                            | _, Error e, _
                            | _, _, Error e -> Error e
                            | Ok prec, Ok scale, Ok bitWidth ->
                                if
                                    bitWidth <> 128
                                    || prec < 1
                                    || prec > 38
                                    || scale < 0
                                    || scale > 38
                                    || scale > prec
                                then
                                    Error(ArrowDecodeError.InvalidDecimalParameters(colName, prec, scale, bitWidth))
                                else
                                    Ok(WireFieldLayout.Decimal128Col(prec, scale))
                        | other ->
                            Error(
                                ArrowDecodeError.UnsupportedArrowType(
                                    colName,
                                    sprintf "Arrow Type union tag %d" (int other)
                                )
                            )

                    match layoutRes with
                    | Error e -> Error e
                    | Ok layout ->
                        let dictRes =
                            match dictTblOpt with
                            | None -> Ok None
                            | Some dictTbl ->
                                match layout with
                                | WireFieldLayout.Utf8Col
                                | WireFieldLayout.LargeUtf8Col ->
                                    match
                                        readInt64Field streamOffset meta dictTbl 0 0L,
                                        parseDictIndexWidth streamOffset colName meta dictTbl,
                                        readInt16Field streamOffset meta dictTbl 3 0s
                                    with
                                    | Ok id, Ok idxWidth, Ok 0s -> Ok(Some { Id = id; IndexWidth = idxWidth })
                                    | _, _, Ok kind ->
                                        Error(
                                            ArrowDecodeError.UnsupportedArrowType(
                                                colName,
                                                sprintf "DictionaryKind %d" kind
                                            )
                                        )
                                    | Error e, _, _
                                    | _, Error e, _
                                    | _, _, Error e -> Error e
                                | _ ->
                                    Error(
                                        ArrowDecodeError.UnsupportedArrowType(
                                            colName,
                                            "DictionaryEncoding is supported on Utf8/LargeUtf8 string columns only"
                                        )
                                    )

                        match dictRes, applyCustomMetadata colName layout.ColumnType kvs with
                        | Ok dictOpt, Ok field ->
                            Ok
                                { Field = field
                                  Nullable = nullable
                                  Layout = layout
                                  Dictionary = dictOpt }
                        | Error e, _
                        | _, Error e -> Error e

    let private parseSchema
        (streamOffset: int)
        (options: ArrowReadOptions)
        (meta: ByteView)
        (schemaTbl: FbTable)
        : Result<WireField list, ArrowDecodeError> =
        match readInt16Field streamOffset meta schemaTbl 0 0s with
        | Error e -> Error e
        | Ok endian when endian <> 0s -> Error(ArrowDecodeError.UnsupportedEndianness endian)
        | Ok _ ->
            match readTableVector streamOffset "MaxColumns" options.MaxColumns meta schemaTbl 1 with
            | Error e -> Error e
            | Ok fieldTables ->
                let acc = ResizeArray<WireField>(fieldTables.Length)
                let mutable seen = Set.empty<string>
                let mutable i = 0
                let mutable err = ValueNone

                while err.IsNone && i < fieldTables.Length do
                    match parseWireField streamOffset meta fieldTables[i] with
                    | Error e -> err <- ValueSome e
                    | Ok wf ->
                        if seen.Contains wf.Field.Name then
                            err <- ValueSome(ArrowDecodeError.DuplicateColumnName wf.Field.Name)
                        else
                            seen <- seen.Add wf.Field.Name
                            acc.Add wf
                            i <- i + 1

                match err with
                | ValueSome e -> Error e
                | ValueNone -> Ok(List.ofSeq acc)

    let private readStruct16Vector
        (streamOffset: int)
        (limitName: string)
        (maxCount: int)
        (meta: ByteView)
        (tbl: FbTable)
        (slot: int)
        (decodePair: int64 -> int64 -> 'T)
        : Result<'T[], ArrowDecodeError> =
        match tryFieldPos streamOffset meta tbl slot 4 with
        | Error e -> Error e
        | Ok None -> Ok [||]
        | Ok(Some slotPos) ->
            match followUOffset streamOffset meta slotPos with
            | Error e -> Error e
            | Ok vecPos ->
                let count = meta.ReadInt32LE vecPos

                if count < 0 then
                    Error(malformed streamOffset (sprintf "negative struct vector length %d" count))
                elif count > maxCount then
                    Error(ArrowDecodeError.BudgetExceeded(limitName, int64 count, int64 maxCount))
                elif int64 vecPos + 4L + int64 count * 16L > int64 meta.Length then
                    Error(
                        malformed
                            streamOffset
                            (sprintf "struct vector of %d items at %d exceeds metadata bounds" count vecPos)
                    )
                else
                    let out = Array.zeroCreate<'T> count

                    for i in 0 .. count - 1 do
                        let p = vecPos + 4 + i * 16
                        let a = meta.ReadInt64LE p
                        let b = meta.ReadInt64LE(p + 8)
                        out[i] <- decodePair a b

                    Ok out

    let private parseRecordBatch
        (streamOffset: int)
        (options: ArrowReadOptions)
        (meta: ByteView)
        (rbTbl: FbTable)
        : Result<WireRecordBatch, ArrowDecodeError> =
        match readOptChildTable streamOffset meta rbTbl 3 with
        | Error e -> Error e
        | Ok(Some _) -> Error ArrowDecodeError.UnsupportedCompression
        | Ok None ->
            let maxNodes = max 16 options.MaxColumns
            let maxBuffers = max 64 (options.MaxColumns * 4)

            match
                readInt64Field streamOffset meta rbTbl 0 0L,
                readStruct16Vector streamOffset "MaxFieldNodes" maxNodes meta rbTbl 1 (fun len nc ->
                    { Length = len; NullCount = nc }),
                readStruct16Vector streamOffset "MaxBuffers" maxBuffers meta rbTbl 2 (fun off len ->
                    { Offset = off; Length = len })
            with
            | Ok len, Ok nodes, Ok bufs ->
                Ok
                    { Length = len
                      Nodes = nodes
                      Buffers = bufs }
            | Error e, _, _
            | _, Error e, _
            | _, _, Error e -> Error e

    let private parseDictionaryBatch
        (streamOffset: int)
        (options: ArrowReadOptions)
        (meta: ByteView)
        (dbTbl: FbTable)
        : Result<WireDictionaryBatch, ArrowDecodeError> =
        match
            readInt64Field streamOffset meta dbTbl 0 0L,
            readOptChildTable streamOffset meta dbTbl 1,
            readBoolField streamOffset meta dbTbl 2 false
        with
        | Error e, _, _
        | _, Error e, _
        | _, _, Error e -> Error e
        | _, Ok None, _ -> Error(malformed streamOffset "DictionaryBatch is missing its RecordBatch data field")
        | Ok id, Ok(Some rbTbl), Ok isDelta ->
            parseRecordBatch streamOffset options meta rbTbl
            |> Result.map (fun rb ->
                { Id = id
                  Data = rb
                  IsDelta = isDelta })

    /// Parse a root `org.apache.arrow.flatbuf.Message` FlatBuffer slice.
    let parseMessage
        (streamOffset: int)
        (options: ArrowReadOptions)
        (meta: ByteView)
        : Result<WireMessage, ArrowDecodeError> =
        if meta.Length < 8 then
            Error(
                malformed
                    streamOffset
                    (sprintf "metadata buffer length %d is too small for a FlatBuffer root" meta.Length)
            )
        else
            match followUOffset streamOffset meta 0 |> Result.bind (readFbTable streamOffset meta) with
            | Error e -> Error e
            | Ok msgTbl ->
                match
                    readInt16Field streamOffset meta msgTbl 0 0s,
                    readByteField streamOffset meta msgTbl 1 HeaderNone,
                    readOptChildTable streamOffset meta msgTbl 2,
                    readInt64Field streamOffset meta msgTbl 3 0L
                with
                | Error e, _, _, _
                | _, Error e, _, _
                | _, _, Error e, _
                | _, _, _, Error e -> Error e
                | Ok ver, _, _, _ when ver <> MetadataVersionV5 && ver <> MetadataVersionV4 ->
                    Error(ArrowDecodeError.UnsupportedMetadataVersion ver)
                | Ok ver, Ok headerType, Ok headerTblOpt, Ok bodyLen ->
                    match headerTblOpt with
                    | None -> Error(ArrowDecodeError.UnsupportedMessageHeader headerType)
                    | Some headerTbl ->
                        let headerRes =
                            match headerType with
                            | HeaderSchema ->
                                parseSchema streamOffset options meta headerTbl
                                |> Result.map WireMessageHeader.Schema
                            | HeaderDictionaryBatch ->
                                parseDictionaryBatch streamOffset options meta headerTbl
                                |> Result.map WireMessageHeader.DictionaryBatch
                            | HeaderRecordBatch ->
                                parseRecordBatch streamOffset options meta headerTbl
                                |> Result.map WireMessageHeader.RecordBatch
                            | other -> Error(ArrowDecodeError.UnsupportedMessageHeader other)

                        headerRes
                        |> Result.map (fun h ->
                            { Version = ver
                              BodyLength = bodyLen
                              Header = h })

    // =========================================================================
    //  Forward-Patching FlatBuffers Writer (64-byte header-aligned Arrow IPC V5)
    // =========================================================================

    type private Arena() =
        let mutable buf = Array.zeroCreate<byte> 512
        let mutable len = 0

        let ensure (needed: int) =
            if len + needed > buf.Length then
                let mutable cap = buf.Length * 2

                while cap < len + needed do
                    cap <- cap * 2

                let next = Array.zeroCreate<byte> cap
                Array.blit buf 0 next 0 len
                buf <- next

        member _.Position: int = len

        member _.Align(alignment: int) =
            let target = alignUp alignment len

            if target > len then
                ensure (target - len)
                len <- target

        /// Align so `(Position + 4) % 8 = 0`, ensuring the payload of an 8-byte-aligned struct vector starts on an 8-byte boundary.
        member _.AlignStruct8VectorHeader() =
            let rem = (len + 4) &&& 7

            if rem <> 0 then
                let pad = 8 - rem
                ensure pad
                len <- len + pad

        member _.Reserve(bytes: int) : int =
            ensure bytes
            let p = len
            len <- len + bytes
            p

        member _.WriteByte(pos: int, v: byte) = buf[pos] <- v
        member _.WriteUInt16(pos: int, v: uint16) = writeUInt16LE buf pos v
        member _.WriteInt16(pos: int, v: int16) = writeInt16LE buf pos v
        member _.WriteUInt32(pos: int, v: uint32) = writeUInt32LE buf pos v
        member _.WriteInt32(pos: int, v: int) = writeInt32LE buf pos v
        member _.WriteInt64(pos: int, v: int64) = writeInt64LE buf pos v

        member this.PatchUOffset(slotPos: int, targetPos: int) =
            this.WriteUInt32(slotPos, uint32 (targetPos - slotPos))

        member this.EmitString(s: string) : int =
            let utf8 =
                match Hash.tryUtf8Bytes s with
                | Ok bs -> bs
                | Error _ -> Hash.utf8Bytes s

            this.Align 4
            let p = this.Reserve(4 + utf8.Length + 1)
            this.WriteInt32(p, utf8.Length)

            if utf8.Length > 0 then
                Array.blit utf8 0 buf (p + 4) utf8.Length

            buf[p + 4 + utf8.Length] <- 0uy
            p

        /// Emit a vtable (`fieldOffsets` = relative offset from `tablePos`, or `0us` when absent) followed immediately by its table of `objectSize` bytes (aligned to `tableAlign`).
        member this.EmitTable(tableAlign: int, objectSize: int, fieldOffsets: uint16[]) : int =
            this.Align 2
            let vtSize = 4 + fieldOffsets.Length * 2
            // Compute where vtable and table will sit so tablePos meets tableAlign directly after vtable
            let vtPos0 = this.Position
            let afterVt = vtPos0 + vtSize
            let tablePosTarget = alignUp tableAlign afterVt
            let prePad = tablePosTarget - afterVt

            if prePad > 0 then
                this.Reserve prePad |> ignore

            let vtPos = this.Reserve vtSize
            this.WriteUInt16(vtPos, uint16 vtSize)
            this.WriteUInt16(vtPos + 2, uint16 objectSize)

            for i in 0 .. fieldOffsets.Length - 1 do
                this.WriteUInt16(vtPos + 4 + i * 2, fieldOffsets[i])

            let tblPos = this.Reserve objectSize
            this.WriteInt32(tblPos, tblPos - vtPos)
            tblPos

        member this.EmitEmptyTable() : int = this.EmitTable(4, 4, [||])

        /// Finalise metadata bytes padded so `(8 + metadata_size) % 64 = 0` (64-byte body alignment from stream start!).
        member _.ToPaddedMetadataBytes() : byte[] =
            let minMeta = max 8 len
            let totalHeader = alignUp 64 (8 + minMeta)
            let metaSize = totalHeader - 8
            let out = Array.zeroCreate<byte> metaSize
            Array.blit buf 0 out 0 len
            out

    /// Extract custom_metadata key-value pairs from a `Field` (DECISIONS.md D321.2).
    let private fieldMetadataPairs (f: Field) : (string * string) list =
        [ match f.Unit with
          | Some u -> yield "fuaran:unit", Unit.render u
          | None -> ()
          match f.Label with
          | Some l -> yield "fuaran:label", l
          | None -> ()
          match f.Description with
          | Some d -> yield "fuaran:description", d
          | None -> ()
          for KeyValue(k, v) in f.Ext do
              if k.StartsWith("fuaran:", StringComparison.Ordinal) then
                  yield "fuaran:ext:" + k, v
              else
                  yield k, v ]

    let private emitKeyValueVector (arena: Arena) (pairs: (string * string) list) : int =
        arena.Align 4
        let vecPos = arena.Reserve(4 + pairs.Length * 4)
        arena.WriteInt32(vecPos, pairs.Length)

        pairs
        |> List.iteri (fun idx (k, v) ->
            // KeyValue table: slot 0 = key (uoffset at +4), slot 1 = value (uoffset at +8)
            let kvPos = arena.EmitTable(4, 12, [| 4us; 8us |])
            let kPos = arena.EmitString k
            let vPos = arena.EmitString v
            arena.PatchUOffset(kvPos + 4, kPos)
            arena.PatchUOffset(kvPos + 8, vPos)
            arena.PatchUOffset(vecPos + 4 + idx * 4, kvPos))

        vecPos

    let private emitIntTable (arena: Arena) (bitWidth: int) (isSigned: bool) : int =
        // Int table: slot 0 = bitWidth (int32 at +4), slot 1 = is_signed (bool at +8) -> objectSize = 12
        let pos = arena.EmitTable(4, 12, [| 4us; 8us |])
        arena.WriteInt32(pos + 4, bitWidth)
        arena.WriteByte(pos + 8, (if isSigned then 1uy else 0uy))
        pos

    let private emitTypeTable (arena: Arena) (layout: WireFieldLayout) : byte * int =
        match layout with
        | WireFieldLayout.Int32Col -> TypeInt, emitIntTable arena 32 true
        | WireFieldLayout.Int64Col -> TypeInt, emitIntTable arena 64 true
        | WireFieldLayout.Float64Col ->
            // FloatingPoint: slot 0 = precision (int16 at +4) -> objectSize = 8
            let pos = arena.EmitTable(4, 8, [| 4us |])
            arena.WriteInt16(pos + 4, FloatPrecisionDouble)
            TypeFloatingPoint, pos
        | WireFieldLayout.BoolCol -> TypeBool, arena.EmitEmptyTable()
        | WireFieldLayout.Utf8Col -> TypeUtf8, arena.EmitEmptyTable()
        | WireFieldLayout.LargeUtf8Col -> TypeLargeUtf8, arena.EmitEmptyTable()
        | WireFieldLayout.Date32Col ->
            // Date: slot 0 = unit (int16 at +4); MUST write DAY = 0s explicitly since Schema.fbs defaults to MILLISECOND = 1s!
            let pos = arena.EmitTable(4, 8, [| 4us |])
            arena.WriteInt16(pos + 4, DateUnitDay)
            TypeDate, pos
        | WireFieldLayout.TimestampCol u ->
            // Timestamp: slot 0 = unit (int16 at +4), slot 1 = timezone (uoffset at +8) -> objectSize = 12
            let unitCode =
                match u with
                | TimeUnit.Seconds -> 0s
                | TimeUnit.Milliseconds -> 1s
                | TimeUnit.Microseconds -> 2s
                | TimeUnit.Nanoseconds -> 3s

            let pos = arena.EmitTable(4, 12, [| 4us; 8us |])
            arena.WriteInt16(pos + 4, unitCode)
            let tzPos = arena.EmitString "UTC"
            arena.PatchUOffset(pos + 8, tzPos)
            TypeTimestamp, pos
        | WireFieldLayout.Decimal128Col(prec, scale) ->
            // Decimal: slot 0 = precision (int32 at +4), slot 1 = scale (int32 at +8), slot 2 = bitWidth (default 128, written at +12) -> objectSize = 16
            let pos = arena.EmitTable(4, 16, [| 4us; 8us; 12us |])
            arena.WriteInt32(pos + 4, prec)
            arena.WriteInt32(pos + 8, scale)
            arena.WriteInt32(pos + 12, 128)
            TypeDecimal, pos

    let private emitDictionaryEncoding (arena: Arena) (dict: DictSpec) : int =
        // DictionaryEncoding: slot 0 = id (int64 at +8), slot 1 = indexType (uoffset at +16), slot 2 = isOrdered (bool at +4), slot 3 = dictionaryKind (int16 at +6) -> objectSize = 20 (tableAlign 8)
        let pos = arena.EmitTable(8, 20, [| 8us; 16us; 4us; 6us |])
        arena.WriteByte(pos + 4, 0uy)
        arena.WriteInt16(pos + 6, 0s)
        arena.WriteInt64(pos + 8, dict.Id)
        let idxTbl = emitIntTable arena 32 true
        arena.PatchUOffset(pos + 16, idxTbl)
        pos

    let private emitWireField (arena: Arena) (wf: WireField) : int =
        let pairs = fieldMetadataPairs wf.Field
        // Field table:
        //   slot 0: name (uoffset at +8)
        //   slot 1: nullable (bool at +4)
        //   slot 2: type_type (byte at +5)
        //   slot 3: type (uoffset at +12)
        //   slot 4: dictionary (uoffset at +16 if present, else 0us)
        //   slot 5: children (uoffset at +20, empty 0-item vector)
        //   slot 6: custom_metadata (uoffset at +24 if non-empty, else 0us)
        let dictSlot = if wf.Dictionary.IsSome then 16us else 0us
        let metaSlot = if pairs.IsEmpty then 0us else 24us
        let objSize = if not pairs.IsEmpty then 28 else 24

        let fPos =
            arena.EmitTable(4, objSize, [| 8us; 4us; 5us; 12us; dictSlot; 20us; metaSlot |])

        arena.WriteByte(fPos + 4, (if wf.Nullable then 1uy else 0uy))
        let namePos = arena.EmitString wf.Field.Name
        arena.PatchUOffset(fPos + 8, namePos)

        let typeTag, typePos = emitTypeTable arena wf.Layout
        arena.WriteByte(fPos + 5, typeTag)
        arena.PatchUOffset(fPos + 12, typePos)

        match wf.Dictionary with
        | Some d ->
            let dPos = emitDictionaryEncoding arena d
            arena.PatchUOffset(fPos + 16, dPos)
        | None -> ()

        // Empty children vector [0]
        arena.Align 4
        let childVecPos = arena.Reserve 4
        arena.WriteInt32(childVecPos, 0)
        arena.PatchUOffset(fPos + 20, childVecPos)

        if not pairs.IsEmpty then
            let kvVecPos = emitKeyValueVector arena pairs
            arena.PatchUOffset(fPos + 24, kvVecPos)

        fPos

    let private emitRecordBatchTable (arena: Arena) (rb: WireRecordBatch) : int =
        // RecordBatch table (tableAlign = 8):
        //   slot 0: length (int64 at +8)
        //   slot 1: nodes (uoffset at +16)
        //   slot 2: buffers (uoffset at +20)
        //   objectSize = 24
        let rbPos = arena.EmitTable(8, 24, [| 8us; 16us; 20us |])
        arena.WriteInt64(rbPos + 8, rb.Length)

        arena.AlignStruct8VectorHeader()
        let nodesVec = arena.Reserve(4 + rb.Nodes.Length * 16)
        arena.WriteInt32(nodesVec, rb.Nodes.Length)

        for i in 0 .. rb.Nodes.Length - 1 do
            let p = nodesVec + 4 + i * 16
            arena.WriteInt64(p, rb.Nodes[i].Length)
            arena.WriteInt64(p + 8, rb.Nodes[i].NullCount)

        arena.PatchUOffset(rbPos + 16, nodesVec)

        arena.AlignStruct8VectorHeader()
        let bufsVec = arena.Reserve(4 + rb.Buffers.Length * 16)
        arena.WriteInt32(bufsVec, rb.Buffers.Length)

        for i in 0 .. rb.Buffers.Length - 1 do
            let p = bufsVec + 4 + i * 16
            arena.WriteInt64(p, rb.Buffers[i].Offset)
            arena.WriteInt64(p + 8, rb.Buffers[i].Length)

        arena.PatchUOffset(rbPos + 20, bufsVec)
        rbPos

    let private emitMessageEnvelope
        (arena: Arena)
        (headerType: byte)
        (bodyLength: int64)
        (emitHeader: Arena -> int)
        : byte[] =
        // Root uoffset at byte 0..3
        let rootSlot = arena.Reserve 4
        // Message table (tableAlign = 8):
        //   slot 0: version (int16 at +4)
        //   slot 1: header_type (byte at +6)
        //   slot 2: header (uoffset at +16)
        //   slot 3: bodyLength (int64 at +8)
        //   objectSize = 20
        let msgPos = arena.EmitTable(8, 20, [| 4us; 6us; 16us; 8us |])
        arena.PatchUOffset(rootSlot, msgPos)
        arena.WriteInt16(msgPos + 4, MetadataVersionV5)
        arena.WriteByte(msgPos + 6, headerType)
        arena.WriteInt64(msgPos + 8, bodyLength)
        let hdrPos = emitHeader arena
        arena.PatchUOffset(msgPos + 16, hdrPos)
        arena.ToPaddedMetadataBytes()

    /// Encode a `Schema` message metadata FlatBuffer (padded so `8 + meta.Length` is a multiple of 64).
    let writeSchemaMetadata (fields: WireField list) : byte[] =
        let arena = Arena()

        emitMessageEnvelope arena HeaderSchema 0L (fun a ->
            // Schema table: slot 0 = endianness (int16 at +4), slot 1 = fields (uoffset at +8) -> objectSize = 12
            let sPos = a.EmitTable(4, 12, [| 4us; 8us |])
            a.WriteInt16(sPos + 4, 0s)
            a.Align 4
            let vecPos = a.Reserve(4 + fields.Length * 4)
            a.WriteInt32(vecPos, fields.Length)

            fields
            |> List.iteri (fun idx wf ->
                let fPos = emitWireField a wf
                a.PatchUOffset(vecPos + 4 + idx * 4, fPos))

            a.PatchUOffset(sPos + 8, vecPos)
            sPos)

    /// Encode a `RecordBatch` message metadata FlatBuffer (padded so `8 + meta.Length` is a multiple of 64).
    let writeRecordBatchMetadata (bodyLength: int64) (rb: WireRecordBatch) : byte[] =
        let arena = Arena()
        emitMessageEnvelope arena HeaderRecordBatch bodyLength (fun a -> emitRecordBatchTable a rb)

    /// Encode a `DictionaryBatch` message metadata FlatBuffer (padded so `8 + meta.Length` is a multiple of 64).
    let writeDictionaryBatchMetadata (bodyLength: int64) (db: WireDictionaryBatch) : byte[] =
        let arena = Arena()

        emitMessageEnvelope arena HeaderDictionaryBatch bodyLength (fun a ->
            // DictionaryBatch table (tableAlign = 8):
            //   slot 0: id (int64 at +8)
            //   slot 1: data (uoffset at +16)
            //   slot 2: isDelta (bool at +4)
            //   objectSize = 20
            let dbPos = a.EmitTable(8, 20, [| 8us; 16us; 4us |])
            a.WriteByte(dbPos + 4, (if db.IsDelta then 1uy else 0uy))
            a.WriteInt64(dbPos + 8, db.Id)
            let rbPos = emitRecordBatchTable a db.Data
            a.PatchUOffset(dbPos + 16, rbPos)
            dbPos)
