module Fuaran.Core.Tests.ColumnArrowTests

open System
open System.Buffers
open System.Buffers.Binary
open System.IO
open System.Runtime.InteropServices
open Expecto
open Fuaran.Core

/// Custom MemoryManager<byte> whose ReadOnlyMemory<byte> is NOT array-backed (`MemoryMarshal.TryGetArray` returns false),
/// verifying zero-copy decoding over native/memory-mapped/pooled MemoryManager<byte> buffers with zero unsafe code.
type private CustomByteMemoryManager(source: byte[]) =
    inherit MemoryManager<byte>()
    let backing = Array.copy source
    let mutable disposed = false

    override _.GetSpan() =
        if disposed then
            raise (ObjectDisposedException(nameof CustomByteMemoryManager))

        Span<byte>(backing)

    override _.Pin(_elementIndex: int) = new MemoryHandle()

    override _.Unpin() = ()

    override _.Dispose(disposing: bool) =
        disposed <- true
        ignore disposing

let private expectOk (res: Result<'a, 'e>) (msg: string) : 'a =
    match res with
    | Ok v -> v
    | Error e -> failtestf "%s: expected Ok, got Error %A" msg e

let private expectError (res: Result<'a, 'e>) (msg: string) : 'e =
    match res with
    | Error e -> e
    | Ok v -> failtestf "%s: expected Error, got Ok %A" msg v

/// Build a canonical multi-type table exercising all 11 ColumnType tags, null bitmaps, negative values,
/// negative pre-1970 timestamps with sub-second fractions, negative and mixed-scale decimals, Unicode UTF-8,
/// and full Field metadata (Unit, Label, Description, Ext including reserved-prefix escaping).
let internal sampleAllTypesTable () : Table =
    let kg =
        match Unit.parse "kg" with
        | Ok u -> u
        | Error e -> failwithf "unit parse failed: %A" e

    let fInt =
        Field.create "i32" IntType
        |> Field.withLabel "Count"
        |> Field.withDescription "32-bit signed integers"

    let fInt64 =
        Field.create "i64" Int64Type
        |> Field.withExt "vendor.key" "alpha"
        |> Field.withExt "fuaran:custom" "escaped-prefix"

    let fFloat = Field.create "f64" FloatType |> Field.withUnit kg
    let fBool = Field.create "flag" BoolType
    let fStr = Field.create "label" StringType
    let fDate = Field.create "day" DateType
    let fTsSec = Field.create "ts_s" (TimestampType TimeUnit.Seconds)
    let fTsMs = Field.create "ts_ms" (TimestampType TimeUnit.Milliseconds)
    let fTsUs = Field.create "ts_us" (TimestampType TimeUnit.Microseconds)
    let fTsNs = Field.create "ts_ns" (TimestampType TimeUnit.Nanoseconds)
    let fDec = Field.create "amount" DecimalType

    let schema =
        [ fInt; fInt64; fFloat; fBool; fStr; fDate; fTsSec; fTsMs; fTsUs; fTsNs; fDec ]

    let mask5 = Validity.ofList [ true; false; true; true; false ]

    let cols =
        [ Column.ofInts "i32" (Vector.ofList [ -2147483648; 0; 0; 2147483647; 99 ]) mask5
          Column.ofInt64s
              "i64"
              (Vector.ofList [ -9223372036854775808L; 1L; 9007199254740993L; 9223372036854775807L; 0L ])
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofFloats
              "f64"
              (Vector.ofList [ -123.456; 0.0; 1.7976931348623157e308; -0.0; 42.5 ])
              (Validity.ofList [ true; true; false; true; true ])
          Column.ofBools
              "flag"
              (Vector.ofList [ true; false; true; false; true ])
              (Validity.ofList [ true; true; false; true; true ])
          Column.ofStrs
              "label"
              (Vector.ofList [ ""; "hello"; "λ-αβγ-🙂"; "unused-null"; "trailing" ])
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofDates
              "day"
              (Vector.ofList [ TemporalText.MinDay; 0; -1; 19723; TemporalText.MaxDay ])
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofTimestamps
              "ts_s"
              TimeUnit.Seconds
              (Vector.ofList [ -86400.0; 0.0; 1700000000.0; 0.0; 253402300799.0 ])
              None
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofTimestamps
              "ts_ms"
              TimeUnit.Milliseconds
              (Vector.ofList [ -1.0; 0.0; 1700000000.0; 0.0; -86400.0 ])
              (Some(Vector.ofList [ 999; 0; 120; 0; 1 ]))
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofTimestamps
              "ts_us"
              TimeUnit.Microseconds
              (Vector.ofList [ -1.0; 0.0; 1700000000.0; -62167219200.0; 253402300799.0 ])
              (Some(Vector.ofList [ 999999; 50; 123456; 0; 999999 ]))
              AllValid
          Column.ofTimestamps
              "ts_ns"
              TimeUnit.Nanoseconds
              (Vector.ofList [ -1.0; 0.0; 1700000000.0; 0.0; 2200000000.0 ])
              (Some(Vector.ofList [ 999999999; 0; 123456789; 0; 7 ]))
              (Validity.ofList [ true; true; true; false; true ])
          Column.ofDecimals
              "amount"
              (Vector.ofList
                  [ "0"
                    "-0.0075"
                    "123456789012345678901234567890.12345"
                    "0"
                    "-99999999999999999999999999999.9" ])
              (Validity.ofList [ true; true; true; false; true ]) ]

    { Schema = schema; Columns = cols }

/// Simple FlatBuffers builder for crafting custom/adversarial Arrow IPC frames in unit tests
/// (for example LargeUtf8, unsigned/narrow dictionary indices, overlapping buffers, non-monotonic offsets,
/// compressed batches, big-endian schemas, and 1-billion-row header bombs).
module internal TestFlatBuf =

    /// Write one encapsulated Arrow IPC message `[0xFFFFFFFF][metaSize (padded to 8)][meta][body]`.
    let encapsulate (meta: byte[]) (body: byte[]) : byte[] =
        let metaPadded = (meta.Length + 7) &&& ~~~7
        let out = Array.zeroCreate<byte> (8 + metaPadded + body.Length)
        BinaryPrimitives.WriteUInt32LittleEndian(Span<byte>(out, 0, 4), 0xFFFFFFFFu)
        BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(out, 4, 4), metaPadded)
        Buffer.BlockCopy(meta, 0, out, 8, meta.Length)

        if body.Length > 0 then
            Buffer.BlockCopy(body, 0, out, 8 + metaPadded, body.Length)

        out

    let eosMarker: byte[] = [| 0xFFuy; 0xFFuy; 0xFFuy; 0xFFuy; 0uy; 0uy; 0uy; 0uy |]

    let concatChunks (chunks: byte[] list) : byte[] =
        let total = chunks |> List.sumBy _.Length
        let out = Array.zeroCreate<byte> total
        let mutable pos = 0

        for c in chunks do
            Buffer.BlockCopy(c, 0, out, pos, c.Length)
            pos <- pos + c.Length

        out

/// Deterministic PRNG for property and fuzz tests.
type private Rng(seed: uint32) =
    let mutable state = if seed = 0u then 0x9E3779B9u else seed

    member _.NextU32() : uint32 =
        let mutable x = state
        x <- x ^^^ (x <<< 13)
        x <- x ^^^ (x >>> 17)
        x <- x ^^^ (x <<< 5)
        state <- x
        x

    member this.NextInt(maxExclusive: int) : int =
        if maxExclusive <= 1 then
            0
        else
            int (this.NextU32() % uint32 maxExclusive)

    member this.NextBool() : bool = (this.NextU32() &&& 1u) = 1u

let private randomTable (rng: Rng) (schema: Schema) (rows: int) : Table =
    let mkValidity () =
        if rows = 0 || rng.NextInt 3 = 0 then
            AllValid
        else
            Validity.ofArray (Array.init rows (fun _ -> rng.NextInt 4 <> 0))

    let cols =
        schema
        |> List.map (fun f ->
            let v = mkValidity ()

            match f.Type with
            | IntType ->
                let xs = Array.init rows (fun _ -> int (rng.NextU32()) - 1073741824)

                Column.ofInts f.Name (Vector.adopt xs) v
            | Int64Type ->
                let xs =
                    Array.init rows (fun _ -> (int64 (rng.NextU32()) <<< 32) ^^^ int64 (rng.NextU32()))

                Column.ofInt64s f.Name (Vector.adopt xs) v
            | FloatType ->
                let xs =
                    Array.init rows (fun _ ->
                        let raw = float (int (rng.NextU32()) - 1073741824) / 1024.0
                        if raw = -0.0 then 0.0 else raw)

                Column.ofFloats f.Name (Vector.adopt xs) v
            | BoolType ->
                let xs = Array.init rows (fun _ -> rng.NextBool())
                Column.ofBools f.Name (Vector.adopt xs) v
            | StringType ->
                let pool = [| ""; "alpha"; "beta"; "γδ"; "🙂🚀"; "row-value-with-utf8-é" |]
                let xs = Array.init rows (fun _ -> pool[rng.NextInt pool.Length])
                Column.ofStrs f.Name (Vector.adopt xs) v
            | DateType ->
                let xs = Array.init rows (fun _ -> -20000 + rng.NextInt 60000)

                Column.ofDates f.Name (Vector.adopt xs) v
            | TimestampType u ->
                let scale = TimeUnit.scale u

                let secs = Array.init rows (fun _ -> float (-1000000 + rng.NextInt 2000000))

                let fracs =
                    if scale = 1 then
                        None
                    else
                        Some(Vector.adopt (Array.init rows (fun _ -> rng.NextInt scale)))

                Column.ofTimestamps f.Name u (Vector.adopt secs) fracs v
            | DecimalType ->
                let xs =
                    Array.init rows (fun _ ->
                        let sign = if rng.NextBool() then "-" else ""
                        let whole = rng.NextInt 1000000
                        let frac = rng.NextInt 10000

                        let raw =
                            if frac = 0 then
                                sprintf "%s%d" sign whole
                            else
                                sprintf "%s%d.%04d" sign whole frac

                        DecimalText.tryCanonical raw |> Option.defaultValue "0")

                Column.ofDecimals f.Name (Vector.adopt xs) v)

    { Schema = schema; Columns = cols }

[<Tests>]
let tests =
    testList
        "Column.Arrow"
        [ testCase "round-trip identity across all 11 ColumnType tags, null bitmaps and Field metadata"
          <| fun _ ->
              let table = sampleAllTypesTable ()
              Expect.equal (Table.validate table) (Ok()) "sample table is valid"

              let bytes = expectOk (ArrowIpc.writeTable table) "writeTable"
              Expect.isGreaterThan bytes.Length 64 "IPC stream bytes emitted"

              // Portable byte[] reader
              let streamBytes = expectOk (ArrowIpc.readStreamBytes bytes) "readStreamBytes"
              Expect.equal streamBytes.Schema table.Schema "Schema + Field metadata round-trip identically"
              Expect.equal streamBytes.Batches [ table ] "single batch round-trips identically via byte[]"

              let tableBytes = expectOk (ArrowIpc.readTableBytes bytes) "readTableBytes"
              Expect.equal tableBytes table "readTableBytes round-trips identically"

              // Zero-copy ReadOnlyMemory<byte> reader
              let mem = ReadOnlyMemory<byte>(bytes)
              let streamMem = expectOk (ArrowIpc.readStream mem) "readStream"
              Expect.equal streamMem.Schema table.Schema "Schema round-trips via ReadOnlyMemory<byte>"
              Expect.equal streamMem.Batches [ table ] "Table round-trips via ReadOnlyMemory<byte>"

              let tableMem = expectOk (ArrowIpc.readTable mem) "readTable"
              Expect.equal tableMem table "readTable round-trips identically"

          testCase "empty batches, zero-batch schema-only streams and 130-row multi-word bitmaps round-trip"
          <| fun _ ->
              let sample = sampleAllTypesTable ()

              // 0-batch schema-only stream
              let zeroBatchBytes =
                  expectOk (ArrowIpc.writeStream sample.Schema []) "writeStream 0 batches"

              let zeroDecoded =
                  expectOk (ArrowIpc.readStream (ReadOnlyMemory<byte> zeroBatchBytes)) "read 0 batches"

              Expect.equal zeroDecoded.Schema sample.Schema "0-batch schema preserved"
              Expect.isEmpty zeroDecoded.Batches "0-batch stream has no batches"

              let zeroTable =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> zeroBatchBytes)) "readTable 0 batches"

              Expect.equal (Table.rowCount zeroTable) 0 "0-batch readTable produces 0-row table with schema"
              Expect.equal zeroTable.Schema sample.Schema "0-batch readTable preserves schema"

              // 1-batch with 0 rows
              let emptyCols =
                  sample.Schema
                  |> List.map (fun f ->
                      match f.Type with
                      | IntType -> Column.ofInts f.Name (Vector.ofList []) AllValid
                      | Int64Type -> Column.ofInt64s f.Name (Vector.ofList []) AllValid
                      | FloatType -> Column.ofFloats f.Name (Vector.ofList []) AllValid
                      | BoolType -> Column.ofBools f.Name (Vector.ofList []) AllValid
                      | StringType -> Column.ofStrs f.Name (Vector.ofList []) AllValid
                      | DateType -> Column.ofDates f.Name (Vector.ofList []) AllValid
                      | TimestampType u -> Column.ofTimestamps f.Name u (Vector.ofList []) None AllValid
                      | DecimalType -> Column.ofDecimals f.Name (Vector.ofList []) AllValid)

              let emptyTable =
                  { Schema = sample.Schema
                    Columns = emptyCols }

              let emptyBytes = expectOk (ArrowIpc.writeTable emptyTable) "write 0-row table"

              let emptyDecoded =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> emptyBytes)) "read 0-row table"

              Expect.equal emptyDecoded emptyTable "0-row table round-trips identically"

              // 130-row bitmap crossing multiple 8-bit and 64-bit boundaries
              let rng = Rng 42u
              let wide130 = randomTable rng sample.Schema 130
              let wideBytes = expectOk (ArrowIpc.writeTable wide130) "write 130-row table"

              let wideDecoded =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> wideBytes)) "read 130-row table"

              Expect.equal wideDecoded wide130 "130-row table round-trips identically"

          testCase "multi-batch streams round-trip per-batch and concatenate cleanly via readTable"
          <| fun _ ->
              let schema = (sampleAllTypesTable ()).Schema
              let rng = Rng 20261220u
              let b1 = randomTable rng schema 17
              let b2 = randomTable rng schema 0
              let b3 = randomTable rng schema 65

              let streamBytes =
                  expectOk (ArrowIpc.writeStream schema [ b1; b2; b3 ]) "writeStream 3 batches"

              let decoded =
                  expectOk
                      (ArrowIpc.readStreamWith ArrowReadOptions.defaults (ReadOnlyMemory<byte> streamBytes))
                      "readStreamWith 3 batches"

              Expect.equal decoded.Schema schema "multi-batch schema preserved"
              Expect.equal decoded.Batches [ b1; b2; b3 ] "all 3 batches round-trip in order"

              let merged =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> streamBytes)) "readTable merged"

              Expect.equal (Table.rowCount merged) (17 + 0 + 65) "concatenated row count is 82"
              Expect.equal (Table.validate merged) (Ok()) "concatenated table passes Table.validate"

              let mergedBytes =
                  expectOk (ArrowIpc.readTableBytes streamBytes) "readTableBytes merged"

              Expect.equal mergedBytes merged "readTableBytes agrees with readTable"

          testCase "dictionary-encoded string columns round-trip across single and multi-batch streams"
          <| fun _ ->
              let schema =
                  [ Field.create "region" StringType |> Field.withLabel "Region"
                    Field.create "category" StringType
                    Field.create "metric" FloatType ]

              let b1 =
                  { Schema = schema
                    Columns =
                      [ Column.ofStrs
                            "region"
                            (Vector.ofList [ "EU"; "US"; "EU"; ""; "APAC" ])
                            (Validity.ofList [ true; true; false; true; true ])
                        Column.ofStrs "category" (Vector.ofList [ "A"; "B"; "A"; "B"; "A" ]) AllValid
                        Column.ofFloats "metric" (Vector.ofList [ 1.5; 2.5; 3.5; 4.5; 5.5 ]) AllValid ] }

              let b2 =
                  { Schema = schema
                    Columns =
                      [ Column.ofStrs
                            "region"
                            (Vector.ofList [ "APAC"; "LATAM"; "EU" ])
                            (Validity.ofList [ true; true; false ])
                        Column.ofStrs
                            "category"
                            (Vector.ofList [ "C"; "A"; "B" ])
                            (Validity.ofList [ false; true; true ])
                        Column.ofFloats "metric" (Vector.ofList [ 10.0; 20.0; 30.0 ]) AllValid ] }

              let writeOpts = ArrowWriteOptions.withDictionaryColumns [ "region"; "category" ]

              let singleDictBytes =
                  expectOk (ArrowIpc.writeTableWith writeOpts b1) "writeTableWith dictionary"

              let singleDecoded =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> singleDictBytes)) "read dict table"

              Expect.equal singleDecoded b1 "single dictionary-encoded batch round-trips to identical Table"

              let view =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> singleDictBytes)) "readStreamView dict"

              Expect.equal view.Batches.Length 1 "one batch view"
              Expect.isSome view.Batches[0].Columns[0].DictionaryId "region view carries DictionaryId"
              Expect.isSome view.Batches[0].Columns[1].DictionaryId "category view carries DictionaryId"
              Expect.isNone view.Batches[0].Columns[2].DictionaryId "metric view is non-dictionary"

              let multiDictBytes =
                  expectOk (ArrowIpc.writeStreamWith writeOpts schema [ b1; b2 ]) "writeStreamWith multi-batch dict"

              let multiDecoded =
                  expectOk (ArrowIpc.readStreamBytesWith ArrowReadOptions.defaults multiDictBytes) "read multi dict"

              Expect.equal multiDecoded.Batches [ b1; b2 ] "multi-batch dictionary stream round-trips identically"

          testCase
              "zero-copy ReadOnlyMemory<byte> views share the input backing buffer, align to 64 bytes, and work on unmanaged memory"
          <| fun _ ->
              let table = sampleAllTypesTable ()

              let raw =
                  expectOk (ArrowIpc.writeTableWith ArrowWriteOptions.defaults table) "writeTableWith defaults"

              // Place the stream at a non-zero offset inside a larger array to prove sub-slice independence
              let padded = Array.zeroCreate<byte> (raw.Length + 96)
              Buffer.BlockCopy(raw, 0, padded, 32, raw.Length)
              let slice = ReadOnlyMemory<byte>(padded, 32, raw.Length)

              let strict64 =
                  { ArrowReadOptions.defaults with
                      Require64ByteAlignment = true }

              let view =
                  expectOk (ArrowIpc.readStreamViewWith strict64 slice) "readStreamViewWith strict 64-byte"

              Expect.equal view.Schema table.Schema "view schema matches"
              Expect.equal view.Batches.Length 1 "one batch in view"
              let b0 = view.Batches[0]
              Expect.equal b0.RowCount 5 "5 rows"

              for col in b0.Columns do
                  if not col.Values.IsEmpty then
                      let ok, seg = MemoryMarshal.TryGetArray col.Values
                      Expect.isTrue ok "Values slice wraps the original array without copying"
                      Expect.isTrue (obj.ReferenceEquals(seg.Array, padded)) "exact same backing byte[] reference"
                      Expect.equal ((seg.Offset - 32) % 64) 0 "64-byte aligned from stream start"

              // Also decode from custom MemoryManager<byte> where TryGetArray is false
              use nativeMgr = new CustomByteMemoryManager(raw)
              let nativeMem: ReadOnlyMemory<byte> = Memory.op_Implicit nativeMgr.Memory

              let nativeView =
                  expectOk (ArrowIpc.readStreamViewWith strict64 nativeMem) "native view"

              let okArr, _ = MemoryMarshal.TryGetArray nativeView.Batches[0].Columns[0].Values
              Expect.isFalse okArr "native MemoryManager has no managed byte[] array"
              let nativeDecoded = expectOk (ArrowIpc.readStream nativeMem) "native readStream"
              Expect.equal nativeDecoded.Batches [ table ] "native ReadOnlyMemory<byte> decodes identically"

          testCase "seeded property law: 100 random multi-column, multi-batch tables round-trip identically"
          <| fun _ ->
              let rng = Rng 0xC0FFEE11u
              let schema = (sampleAllTypesTable ()).Schema

              for trial in 1..100 do
                  let batchCount = rng.NextInt 4

                  let batches =
                      List.init batchCount (fun _ -> randomTable rng schema (rng.NextInt 75))

                  let useDict = (trial % 3 = 0)

                  let wOpts =
                      if useDict then
                          ArrowWriteOptions.withDictionaryColumns [ "label" ]
                      else
                          ArrowWriteOptions.defaults

                  let bytes =
                      expectOk (ArrowIpc.writeStreamWith wOpts schema batches) (sprintf "trial %d encode" trial)

                  let decoded =
                      expectOk (ArrowIpc.readStream (ReadOnlyMemory<byte> bytes)) (sprintf "trial %d decode" trial)

                  Expect.equal decoded.Schema schema (sprintf "trial %d schema" trial)
                  Expect.equal decoded.Batches batches (sprintf "trial %d batches" trial)

          testCase "hostile frames: framing, continuation markers, EOS, metadata/body lengths and budgets fail totally"
          <| fun _ ->
              let valid =
                  expectOk (ArrowIpc.writeTable (sampleAllTypesTable ())) "baseline stream"

              // Empty stream
              Expect.equal
                  (expectError (ArrowIpc.readStream ReadOnlyMemory<byte>.Empty) "empty")
                  ArrowDecodeError.EmptyStream
                  "0 bytes -> EmptyStream"

              // Truncated < 8 bytes
              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte>(valid, 0, 6))) "6-byte prefix" with
              | ArrowDecodeError.TruncatedFrame _ -> ()
              | other -> failtestf "expected TruncatedFrame, got %A" other

              // Wrong continuation marker
              let badCont = Array.copy valid
              badCont[0] <- 0x00uy

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> badCont)) "bad continuation" with
              | ArrowDecodeError.InvalidContinuationMarker(0, _) -> ()
              | other -> failtestf "expected InvalidContinuationMarker, got %A" other

              // EOS immediately with no Schema
              Expect.equal
                  (expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> TestFlatBuf.eosMarker)) "eos only")
                  ArrowDecodeError.MissingSchema
                  "EOS before Schema -> MissingSchema"

              // Negative metadata length
              let negMeta = Array.zeroCreate<byte> 16
              BinaryPrimitives.WriteUInt32LittleEndian(Span<byte>(negMeta, 0, 4), 0xFFFFFFFFu)
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(negMeta, 4, 4), -8)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> negMeta)) "neg metadata" with
              | ArrowDecodeError.InvalidMetadataLength(0, -8) -> ()
              | other -> failtestf "expected InvalidMetadataLength, got %A" other

              // Non-8-byte-aligned metadata length
              let oddMeta = Array.zeroCreate<byte> 24
              BinaryPrimitives.WriteUInt32LittleEndian(Span<byte>(oddMeta, 0, 4), 0xFFFFFFFFu)
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(oddMeta, 4, 4), 13)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> oddMeta)) "unaligned metadata" with
              | ArrowDecodeError.InvalidMetadataLength(0, 13) -> ()
              | other -> failtestf "expected InvalidMetadataLength, got %A" other

              // Missing EOS marker (strip final 8-byte EOS)
              let noEos = Array.sub valid 0 (valid.Length - 8)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> noEos)) "missing EOS" with
              | ArrowDecodeError.MissingEndOfStream _ -> ()
              | other -> failtestf "expected MissingEndOfStream, got %A" other

              // Trailing bytes after EOS
              let trailing = Array.append valid [| 1uy; 2uy; 3uy; 4uy |]

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> trailing)) "trailing bytes" with
              | ArrowDecodeError.TrailingBytesAfterEndOfStream(_, 4) -> ()
              | other -> failtestf "expected TrailingBytesAfterEndOfStream, got %A" other

              // Truncated body (cut halfway through RecordBatch body)
              let cutBody = Array.sub valid 0 (valid.Length - 40)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> cutBody)) "truncated body" with
              | ArrowDecodeError.TruncatedBody _
              | ArrowDecodeError.TruncatedFrame _ -> ()
              | other -> failtestf "expected TruncatedBody/TruncatedFrame, got %A" other

              // Explicit ArrowReadOptions budget caps (oversized metadata, body, rows, columns, batches)
              let tinyRows =
                  { ArrowReadOptions.defaults with
                      MaxRowsPerBatch = 3 }

              match expectError (ArrowIpc.readStreamWith tinyRows (ReadOnlyMemory<byte> valid)) "row cap" with
              | ArrowDecodeError.BudgetExceeded("MaxRowsPerBatch", 5L, 3L) -> ()
              | other -> failtestf "expected MaxRowsPerBatch BudgetExceeded, got %A" other

              let tinyCols =
                  { ArrowReadOptions.defaults with
                      MaxColumns = 4 }

              match expectError (ArrowIpc.readStreamWith tinyCols (ReadOnlyMemory<byte> valid)) "col cap" with
              | ArrowDecodeError.BudgetExceeded("MaxColumns", 11L, 4L) -> ()
              | other -> failtestf "expected MaxColumns BudgetExceeded, got %A" other

              let tinyBody =
                  { ArrowReadOptions.defaults with
                      MaxBodyBytes = 32L }

              match expectError (ArrowIpc.readStreamWith tinyBody (ReadOnlyMemory<byte> valid)) "body cap" with
              | ArrowDecodeError.BudgetExceeded("MaxBodyBytes", _, 32L) -> ()
              | other -> failtestf "expected MaxBodyBytes BudgetExceeded, got %A" other

          testCase
              "hostile frames: non-monotonic string offsets, offset out-of-bounds, invalid UTF-8, overlapping and out-of-bounds buffers fail totally"
          <| fun _ ->
              // Single string column table so we can surgically perturb its RecordBatch buffers and descriptors
              let strSchema = [ Field.create "s" StringType ]

              let strTable =
                  { Schema = strSchema
                    Columns = [ Column.ofStrs "s" (Vector.ofList [ "abcd"; "efgh"; "ijkl" ]) AllValid ] }

              let cleanBytes = expectOk (ArrowIpc.writeTable strTable) "clean string stream"

              let view =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> cleanBytes)) "clean view"

              let colView = view.Batches[0].Columns[0]

              let okOff, offSeg = MemoryMarshal.TryGetArray colView.Offsets
              let okVal, valSeg = MemoryMarshal.TryGetArray colView.Values
              Expect.isTrue (okOff && okVal) "located offsets and values inside stream bytes"

              // 1. Non-monotonic string offsets: [0; 4; 2; 12] (row 1 end drops from 4 to 2)
              let nonMono = Array.copy cleanBytes
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(nonMono, offSeg.Offset + 8, 4), 2)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> nonMono)) "non-monotonic offsets" with
              | ArrowDecodeError.NonMonotonicOffsets("s", 1, 4L, 2L) -> ()
              | other -> failtestf "expected NonMonotonicOffsets, got %A" other

              // 2. Negative initial string offset: [-4; 4; 8; 12]
              let negOff = Array.copy cleanBytes
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(negOff, offSeg.Offset, 4), -4)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> negOff)) "negative offset 0" with
              | ArrowDecodeError.NonMonotonicOffsets("s", 0, 0L, -4L) -> ()
              | other -> failtestf "expected NonMonotonicOffsets on negative start, got %A" other

              // 3. Final string offset out of bounds of data buffer: [0; 4; 8; 999]
              let oobOff = Array.copy cleanBytes
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(oobOff, offSeg.Offset + 12, 4), 999)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> oobOff)) "offset out of bounds" with
              | ArrowDecodeError.OffsetOutOfBounds("s", 3, 999L, _) -> ()
              | other -> failtestf "expected OffsetOutOfBounds, got %A" other

              // 4. Invalid UTF-8 sequences (lone continuation, overlong 2-byte, UTF-16 surrogate half, > U+10FFFF)
              let badUtf8Payloads =
                  [ [| 0x80uy; 0x61uy; 0x62uy; 0x63uy |] // lone continuation
                    [| 0xC0uy; 0xAFuy; 0x61uy; 0x62uy |] // overlong '/'
                    [| 0xEDuy; 0xA0uy; 0x80uy; 0x61uy |] // UTF-16 high surrogate U+D800
                    [| 0xF4uy; 0x90uy; 0x80uy; 0x80uy |] ] // U+110000 (> U+10FFFF)

              for payload in badUtf8Payloads do
                  let badUtf8 = Array.copy cleanBytes
                  Buffer.BlockCopy(payload, 0, badUtf8, valSeg.Offset, 4)

                  match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> badUtf8)) "invalid UTF-8" with
                  | ArrowDecodeError.InvalidUtf8("s", 0, _) -> ()
                  | other -> failtestf "expected InvalidUtf8, got %A" other

              // 5. Locate the Buffer descriptor structs in the RecordBatch metadata and perturb them
              //    (Clean stream has 3 Buffer structs: [0]=(0,0), [1]=(0,16), [2]=(64,12))
              let findDescriptorOffset (buf: byte[]) (targetOffset: int64) (targetLen: int64) : int =
                  let mutable found = -1

                  for i in 0 .. buf.Length - 16 do
                      if
                          found < 0
                          && BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(buf, i, 8)) = targetOffset
                          && BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(buf, i + 8, 8)) = targetLen
                      then
                          found <- i

                  if found < 0 then
                      failtestf "could not locate Buffer(%d, %d) descriptor in frame" targetOffset targetLen

                  found

              let desc1Pos = findDescriptorOffset cleanBytes 0L 16L
              let desc2Pos = findDescriptorOffset cleanBytes 64L 12L

              // 5a. Misaligned buffer descriptor (offset = 3)
              let misaligned = Array.copy cleanBytes
              BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(misaligned, desc2Pos, 8), 3L)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> misaligned)) "misaligned buffer" with
              | ArrowDecodeError.MisalignedBuffer(2, 3L, 8) -> ()
              | other -> failtestf "expected MisalignedBuffer, got %A" other

              // 5b. Overlapping non-empty buffer descriptors: buffer 2 starts at offset 8 while buffer 1 spans [0, 16)
              let overlapping = Array.copy cleanBytes
              BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(overlapping, desc2Pos, 8), 8L)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> overlapping)) "overlapping buffers" with
              | ArrowDecodeError.OverlappingBuffers(1, 2) -> ()
              | other -> failtestf "expected OverlappingBuffers(1, 2), got %A" other

              // 5c. Out-of-bounds buffer descriptor (length = 1_000_000)
              let oobBuf = Array.copy cleanBytes
              BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(oobBuf, desc2Pos + 8, 8), 1_000_000L)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> oobBuf)) "oob buffer length" with
              | ArrowDecodeError.BufferOutOfBounds(2, 64L, 1_000_000L, _) -> ()
              | other -> failtestf "expected BufferOutOfBounds, got %A" other

              // 5d. Int64 overflow in buffer (offset + length): offset = 64, length = Int64.MaxValue
              let overflowBuf = Array.copy cleanBytes
              BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(overflowBuf, desc2Pos + 8, 8), Int64.MaxValue)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> overflowBuf)) "int64 overflow buffer" with
              | ArrowDecodeError.BufferOutOfBounds(2, 64L, Int64.MaxValue, _) -> ()
              | other -> failtestf "expected BufferOutOfBounds on Int64.MaxValue, got %A" other

              // 5e. BufferTooSmall: buffer 1 (offsets for 3 rows needs 16 bytes) shrunk to 8 bytes
              let tooSmall = Array.copy cleanBytes
              BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(tooSmall, desc1Pos + 8, 8), 8L)

              match expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> tooSmall)) "offsets buffer too small" with
              | ArrowDecodeError.BufferTooSmall("s", _, 16L, 8L) -> ()
              | other -> failtestf "expected BufferTooSmall, got %A" other

          testCase
              "hostile frames: non-finite Float64 in present row refused, while NaN under null bitmap bit is ignored"
          <| fun _ ->
              let fSchema = [ Field.create "x" FloatType ]

              let fTable =
                  { Schema = fSchema
                    Columns = [ Column.ofFloats "x" (Vector.ofList [ 1.0; 2.0 ]) (Validity.ofList [ true; false ]) ] }

              let clean = expectOk (ArrowIpc.writeTable fTable) "write float table"

              let view =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> clean)) "float view"

              let _, valSeg = MemoryMarshal.TryGetArray view.Batches[0].Columns[0].Values

              // Put NaN into row 1 (which is NULL in the validity bitmap) -> MUST succeed!
              let nanInNullSlot = Array.copy clean

              BinaryPrimitives.WriteInt64LittleEndian(
                  Span<byte>(nanInNullSlot, valSeg.Offset + 8, 8),
                  BitConverter.DoubleToInt64Bits Double.NaN
              )

              let okNullNan =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> nanInNullSlot)) "NaN in null slot is ignored"

              Expect.equal okNullNan fTable "NaN in null-masked slot decodes cleanly to Null"

              // Put NaN into row 0 (which is PRESENT) -> MUST return InvalidCellValue!
              let nanInPresentSlot = Array.copy clean

              BinaryPrimitives.WriteInt64LittleEndian(
                  Span<byte>(nanInPresentSlot, valSeg.Offset, 8),
                  BitConverter.DoubleToInt64Bits Double.NaN
              )

              match expectError (ArrowIpc.readTable (ReadOnlyMemory<byte> nanInPresentSlot)) "NaN in present slot" with
              | ArrowDecodeError.InvalidCellValue("x", 0, _) -> ()
              | other -> failtestf "expected InvalidCellValue on present NaN, got %A" other

          testCase "hostile dictionary index out-of-bounds refuses cleanly"
          <| fun _ ->
              let schema = [ Field.create "k" StringType ]

              let table =
                  { Schema = schema
                    Columns = [ Column.ofStrs "k" (Vector.ofList [ "a"; "b"; "a" ]) AllValid ] }

              let opts = ArrowWriteOptions.withDictionaryColumns [ "k" ]
              let bytes = expectOk (ArrowIpc.writeTableWith opts table) "dict stream"

              let view =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> bytes)) "dict view"

              let _, idxSeg = MemoryMarshal.TryGetArray view.Batches[0].Columns[0].Values

              // Corrupt index at row 1 from 1 to 7 (dictionary has length 2)
              let badIdx = Array.copy bytes
              BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(badIdx, idxSeg.Offset + 4, 4), 7)

              match expectError (ArrowIpc.readTable (ReadOnlyMemory<byte> badIdx)) "oob dict index" with
              | ArrowDecodeError.DictionaryIndexOutOfBounds("k", 1, 7L, 2) -> ()
              | other -> failtestf "expected DictionaryIndexOutOfBounds, got %A" other

          testCase
              "encode refusals: non-finite float, >38 decimal scale/precision, and out-of-range int64 nanosecond timestamp return typed ArrowEncodeError"
          <| fun _ ->
              // 1. Non-finite float
              let badFloat =
                  { Schema = [ Field.create "x" FloatType ]
                    Columns = [ Column.ofFloats "x" (Vector.ofList [ Double.PositiveInfinity ]) AllValid ] }

              match expectError (ArrowIpc.writeTable badFloat) "infinite float" with
              | ArrowEncodeError.InvalidTable _ -> ()
              | other -> failtestf "expected InvalidTable, got %A" other

              // 2. Decimal scale > 38
              let scale39 = "0." + String.replicate 38 "0" + "1"

              let badScale =
                  { Schema = [ Field.create "d" DecimalType ]
                    Columns = [ Column.ofDecimals "d" (Vector.ofList [ scale39 ]) AllValid ] }

              match expectError (ArrowIpc.writeTable badScale) "decimal scale 39" with
              | ArrowEncodeError.DecimalScaleOverflow("d", 0, 39) -> ()
              | other -> failtestf "expected DecimalScaleOverflow, got %A" other

              // 3. Decimal precision > 38
              let digits39 = String.replicate 39 "9"

              let badPrec =
                  { Schema = [ Field.create "d" DecimalType ]
                    Columns = [ Column.ofDecimals "d" (Vector.ofList [ digits39 ]) AllValid ] }

              match expectError (ArrowIpc.writeTable badPrec) "decimal precision 39" with
              | ArrowEncodeError.DecimalPrecisionOverflow("d", 0, _) -> ()
              | other -> failtestf "expected DecimalPrecisionOverflow, got %A" other

              // 4. Nanosecond timestamp outside int64 epoch-ns bounds (year 9999 overflows signed 64-bit ns)
              let badNs =
                  { Schema = [ Field.create "t" (TimestampType TimeUnit.Nanoseconds) ]
                    Columns =
                      [ Column.ofTimestamps "t" TimeUnit.Nanoseconds (Vector.ofList [ 253402300799.0 ]) None AllValid ] }

              match expectError (ArrowIpc.writeTable badNs) "year 9999 ns overflow" with
              | ArrowEncodeError.TimestampNanosecondOverflow("t", 0, _, _) -> ()
              | other -> failtestf "expected TimestampNanosecondOverflow, got %A" other

          testCase
              "adversarial byte-mutation fuzz: 500 mutated, truncated and random frames never throw an unhandled exception"
          <| fun _ ->
              let seedStream =
                  expectOk (ArrowIpc.writeTable (sampleAllTypesTable ())) "seed stream"

              let rng = Rng 0xBAD5EEDu

              for i in 1..500 do
                  let mutated =
                      match i % 5 with
                      | 0 ->
                          // Random truncation prefix
                          let cut = rng.NextInt(seedStream.Length + 1)
                          Array.sub seedStream 0 cut
                      | 1 ->
                          // 1 to 8 random byte mutations inside a valid stream
                          let copy = Array.copy seedStream
                          let flips = 1 + rng.NextInt 8

                          for _ in 1..flips do
                              let pos = rng.NextInt copy.Length
                              copy[pos] <- byte (rng.NextU32() &&& 0xFFu)

                          copy
                      | 2 ->
                          // Pure random bytes
                          let len = rng.NextInt 256
                          Array.init len (fun _ -> byte (rng.NextU32() &&& 0xFFu))
                      | 3 ->
                          // 0xFFFFFFFF header followed by random metadata/body bytes
                          let len = 8 + rng.NextInt 192
                          let buf = Array.init len (fun _ -> byte (rng.NextU32() &&& 0xFFu))
                          BinaryPrimitives.WriteUInt32LittleEndian(Span<byte>(buf, 0, 4), 0xFFFFFFFFu)
                          let metaLen = (rng.NextInt 20) * 8
                          BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(buf, 4, 4), metaLen)
                          buf
                      | _ ->
                          // Dictionary stream with random byte mutations
                          let dictSeed =
                              expectOk
                                  (ArrowIpc.writeTableWith
                                      (ArrowWriteOptions.withDictionaryColumns [ "label" ])
                                      (sampleAllTypesTable ()))
                                  "dict seed"

                          let copy = Array.copy dictSeed

                          for _ in 1..4 do
                              let pos = rng.NextInt copy.Length
                              copy[pos] <- copy[pos] ^^^ byte (1 + rng.NextInt 255)

                          copy

                  let mem = ReadOnlyMemory<byte>(mutated)

                  // Neither readStream nor readStreamView nor readStreamBytes may EVER throw
                  match ArrowIpc.readStream mem, ArrowIpc.readStreamView mem, ArrowIpc.readStreamBytes mutated with
                  | Ok s1, Ok _, Ok s2 ->
                      Expect.equal s1 s2 (sprintf "fuzz %d: memory and byte[] readers agree" i)

                      for batch in s1.Batches do
                          Expect.equal
                              (Table.validate batch)
                              (Ok())
                              (sprintf "fuzz %d: any accepted batch satisfies Table.validate" i)
                  | Error _, Error _, Error _ -> ()
                  | r1, r2, r3 ->
                      // Note: readStreamView validates structural & UTF-8 layout; readStream additionally validates
                      // scalar cell value ranges (finite floats, canonical dates/instants, decimal bounds), so
                      // readStreamView can succeed when only a scalar cell value is out of range, provided s1 = s2!
                      match r1, r3 with
                      | Error _, Error _ -> ()
                      | _ ->
                          failtestf "fuzz %d: readStream (%A) and readStreamBytes (%A) disagreed (view=%A)" i r1 r3 r2

          testCase "1-billion-row RecordBatch header bomb over tiny body fails in O(1) without allocating row arrays"
          <| fun _ ->
              let small =
                  { Schema = [ Field.create "n" Int64Type ]
                    Columns = [ Column.ofInt64s "n" (Vector.ofList [ 10L; 20L ]) AllValid ] }

              let clean = expectOk (ArrowIpc.writeTable small) "2-row int64 stream"

              // Locate `RecordBatch.length = 2L` and `FieldNode.length = 2L` in the RecordBatch metadata and rewrite to 1_000_000_000L
              let bomb = Array.copy clean

              for i in 64 .. bomb.Length - 16 do
                  if BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(bomb, i, 8)) = 2L then
                      BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(bomb, i, 8), 1_000_000_000L)

              let beforeBytes = GC.GetAllocatedBytesForCurrentThread()

              let err =
                  expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> bomb)) "1B-row bomb"

              let allocDelta = GC.GetAllocatedBytesForCurrentThread() - beforeBytes

              match err with
              | ArrowDecodeError.BudgetExceeded(_, 1_000_000_000L, _)
              | ArrowDecodeError.BufferTooSmall _ -> ()
              | other -> failtestf "expected BudgetExceeded or BufferTooSmall on 1B-row bomb, got %A" other

              // Must fail long before attempting an 8 GB int64[] allocation (< 64 KB metadata scratch)
              Expect.isLessThan allocDelta 65536L "1B-row header bomb rejected with < 64 KB allocation"

          testCase "zero per-row boxing: 50,000-row primitive round-trip allocates only the destination typed arrays"
          <| fun _ ->
              let n = 50_000

              let schema =
                  [ Field.create "i32" IntType
                    Field.create "i64" Int64Type
                    Field.create "f64" FloatType ]

              let t50k =
                  { Schema = schema
                    Columns =
                      [ Column.ofInts "i32" (Vector.init n id) AllValid
                        Column.ofInt64s "i64" (Vector.init n int64) AllValid
                        Column.ofFloats "f64" (Vector.init n float) AllValid ] }

              // Warm JIT once
              let warmBytes = expectOk (ArrowIpc.writeTable t50k) "warm write"

              let _ =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> warmBytes)) "warm view"

              let _ = expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> warmBytes)) "warm read"

              // 1. Zero-copy view over 50,000 rows: O(1) metadata wrapper allocation (< 16 KB total for 150,000 cells!)
              let viewBefore = GC.GetAllocatedBytesForCurrentThread()

              let view50k =
                  expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> warmBytes)) "50k view"

              let viewAlloc = GC.GetAllocatedBytesForCurrentThread() - viewBefore
              Expect.equal view50k.Batches[0].RowCount n "50k view row count"

              Expect.isLessThan
                  viewAlloc
                  16384L
                  "readStreamView over 150,000 cells allocates < 16 KB (zero payload copy)"

              // 2. Materialised Table over 50,000 rows x 3 columns: raw array payload is 50,000 * (4 + 8 + 8) = 1,000,000 bytes.
              // Per-cell boxing of 150,000 primitives would add >= 3,600,000 bytes on top; verify overhead stays < 64 KB!
              let matBefore = GC.GetAllocatedBytesForCurrentThread()

              let mat50k =
                  expectOk (ArrowIpc.readTable (ReadOnlyMemory<byte> warmBytes)) "50k readTable"

              let matAlloc = GC.GetAllocatedBytesForCurrentThread() - matBefore
              Expect.equal mat50k t50k "50k table round-trips identically"

              Expect.isLessThan
                  (matAlloc - 1_000_000L)
                  65536L
                  "zero per-row boxing overhead (< 64 KB above raw 1 MB backing arrays)" ]

// ============================================================================
//  Cross-Host Golden Conformance Vectors (`conformance/arrow/`)
// ============================================================================

module internal ArrowConformanceCorpus =

    let familyId = "arrowIpc"
    let familyDirName = "arrow"
    let fileName = "arrow-ipc.json"

    let private toHex (bytes: byte[]) : string =
        Convert.ToHexString(bytes).ToLowerInvariant()

    let private refusalCode (err: ArrowDecodeError) : string =
        match err with
        | ArrowDecodeError.EmptyStream -> "EmptyStream"
        | ArrowDecodeError.MissingSchema -> "MissingSchema"
        | ArrowDecodeError.DuplicateSchema _ -> "DuplicateSchema"
        | ArrowDecodeError.MissingEndOfStream _ -> "MissingEndOfStream"
        | ArrowDecodeError.TrailingBytesAfterEndOfStream _ -> "TrailingBytesAfterEndOfStream"
        | ArrowDecodeError.InvalidContinuationMarker _ -> "InvalidContinuationMarker"
        | ArrowDecodeError.InvalidMetadataLength _ -> "InvalidMetadataLength"
        | ArrowDecodeError.TruncatedFrame _ -> "TruncatedFrame"
        | ArrowDecodeError.InvalidBodyLength _ -> "InvalidBodyLength"
        | ArrowDecodeError.TruncatedBody _ -> "TruncatedBody"
        | ArrowDecodeError.MalformedFlatBuffer _ -> "MalformedFlatBuffer"
        | ArrowDecodeError.UnsupportedMetadataVersion _ -> "UnsupportedMetadataVersion"
        | ArrowDecodeError.UnsupportedEndianness _ -> "UnsupportedEndianness"
        | ArrowDecodeError.UnsupportedMessageHeader _ -> "UnsupportedMessageHeader"
        | ArrowDecodeError.UnsupportedCompression -> "UnsupportedCompression"
        | ArrowDecodeError.UnsupportedArrowType _ -> "UnsupportedArrowType"
        | ArrowDecodeError.UnsupportedTimezone _ -> "UnsupportedTimezone"
        | ArrowDecodeError.InvalidDecimalParameters _ -> "InvalidDecimalParameters"
        | ArrowDecodeError.BudgetExceeded _ -> "BudgetExceeded"
        | ArrowDecodeError.MisalignedBuffer _ -> "MisalignedBuffer"
        | ArrowDecodeError.BufferOutOfBounds _ -> "BufferOutOfBounds"
        | ArrowDecodeError.OverlappingBuffers _ -> "OverlappingBuffers"
        | ArrowDecodeError.BufferCountMismatch _ -> "BufferCountMismatch"
        | ArrowDecodeError.FieldNodeCountMismatch _ -> "FieldNodeCountMismatch"
        | ArrowDecodeError.InvalidFieldNode _ -> "InvalidFieldNode"
        | ArrowDecodeError.InvalidValidityBuffer _ -> "InvalidValidityBuffer"
        | ArrowDecodeError.BufferTooSmall _ -> "BufferTooSmall"
        | ArrowDecodeError.NonMonotonicOffsets _ -> "NonMonotonicOffsets"
        | ArrowDecodeError.OffsetOutOfBounds _ -> "OffsetOutOfBounds"
        | ArrowDecodeError.InvalidUtf8 _ -> "InvalidUtf8"
        | ArrowDecodeError.MissingDictionaryBatch _ -> "MissingDictionaryBatch"
        | ArrowDecodeError.DictionaryIndexOutOfBounds _ -> "DictionaryIndexOutOfBounds"
        | ArrowDecodeError.InvalidCellValue _ -> "InvalidCellValue"
        | ArrowDecodeError.InvalidFieldMetadata _ -> "InvalidFieldMetadata"
        | ArrowDecodeError.DuplicateColumnName _ -> "DuplicateColumnName"

    type GoldenCase =
        | ValidStream of name: string * ipcBytes: byte[] * schema: Schema * batches: Table list
        | RefusedStream of name: string * ipcBytes: byte[] * expectedCode: string

    let buildGoldenCases () : GoldenCase list =
        let allTypes = sampleAllTypesTable ()
        let allTypesBytes = expectOk (ArrowIpc.writeTable allTypes) "golden all-types"

        // Empty 0-row batch
        let emptySchema =
            [ Field.create "id" Int64Type
              Field.create "name" StringType
              Field.create "score" FloatType ]

        let emptyBatch =
            { Schema = emptySchema
              Columns =
                [ Column.ofInt64s "id" (Vector.ofList []) AllValid
                  Column.ofStrs "name" (Vector.ofList []) AllValid
                  Column.ofFloats "score" (Vector.ofList []) AllValid ] }

        let emptyBatchBytes = expectOk (ArrowIpc.writeTable emptyBatch) "golden empty-batch"

        // Schema-only 0-batch stream
        let zeroBatchBytes =
            expectOk (ArrowIpc.writeStream emptySchema []) "golden schema-only"

        // Multi-batch stream (3 batches: 2 rows, 0 rows, 3 rows with nulls)
        let mb1 =
            { Schema = emptySchema
              Columns =
                [ Column.ofInt64s "id" (Vector.ofList [ 1L; 2L ]) AllValid
                  Column.ofStrs "name" (Vector.ofList [ "first"; "second" ]) (Validity.ofList [ true; false ])
                  Column.ofFloats "score" (Vector.ofList [ 12.5; -0.25 ]) AllValid ] }

        let mb3 =
            { Schema = emptySchema
              Columns =
                [ Column.ofInt64s "id" (Vector.ofList [ 3L; 4L; 5L ]) (Validity.ofList [ true; false; true ])
                  Column.ofStrs "name" (Vector.ofList [ "third"; ""; "fifth-λ" ]) AllValid
                  Column.ofFloats "score" (Vector.ofList [ 0.0; 99.0; 100.25 ]) (Validity.ofList [ false; true; true ]) ] }

        let multiBatchBytes =
            expectOk (ArrowIpc.writeStream emptySchema [ mb1; emptyBatch; mb3 ]) "golden multi-batch"

        // Dictionary-encoded string column with nulls across 2 batches
        let dictSchema = [ Field.create "tag" StringType; Field.create "qty" IntType ]

        let db1 =
            { Schema = dictSchema
              Columns =
                [ Column.ofStrs
                      "tag"
                      (Vector.ofList [ "north"; "south"; "north"; "" ])
                      (Validity.ofList [ true; true; true; false ])
                  Column.ofInts "qty" (Vector.ofList [ 10; 20; 30; 40 ]) AllValid ] }

        let db2 =
            { Schema = dictSchema
              Columns =
                [ Column.ofStrs "tag" (Vector.ofList [ "west"; "north" ]) AllValid
                  Column.ofInts "qty" (Vector.ofList [ 50; 60 ]) (Validity.ofList [ true; false ]) ] }

        let dictBytes =
            expectOk
                (ArrowIpc.writeStreamWith (ArrowWriteOptions.withDictionaryColumns [ "tag" ]) dictSchema [ db1; db2 ])
                "golden dictionary"

        // Negative & mixed-scale exact Decimal128 values
        let decSchema = [ Field.create "price" DecimalType ]

        let decTable =
            { Schema = decSchema
              Columns =
                [ Column.ofDecimals
                      "price"
                      (Vector.ofList
                          [ "0"
                            "-0.000125"
                            "999999999999999999999999999999.999999"
                            "-999999999999999999999999999999.999999"
                            "42.5" ])
                      (Validity.ofList [ true; true; true; true; true ]) ] }

        let decBytes = expectOk (ArrowIpc.writeTable decTable) "golden decimals"

        // Pre-1970 sub-second UTC timestamps
        let tsSchema =
            [ Field.create "d" DateType
              Field.create "us" (TimestampType TimeUnit.Microseconds) ]

        let tsTable =
            { Schema = tsSchema
              Columns =
                [ Column.ofDates "d" (Vector.ofList [ -1; 0; 19723 ]) AllValid
                  Column.ofTimestamps
                      "us"
                      TimeUnit.Microseconds
                      (Vector.ofList [ -1.0; 0.0; 1704067200.0 ])
                      (Some(Vector.ofList [ 999999; 0; 500000 ]))
                      AllValid ] }

        let tsBytes = expectOk (ArrowIpc.writeTable tsTable) "golden timestamps"

        // Adversarial refusal frames built deterministically by single-defect perturbation
        let strOnly =
            { Schema = [ Field.create "s" StringType ]
              Columns = [ Column.ofStrs "s" (Vector.ofList [ "abcd"; "efgh"; "ijkl" ]) AllValid ] }

        let strBytes = expectOk (ArrowIpc.writeTable strOnly) "golden str base"

        let strView =
            expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> strBytes)) "golden str view"

        let _, offSeg = MemoryMarshal.TryGetArray strView.Batches[0].Columns[0].Offsets
        let _, valSeg = MemoryMarshal.TryGetArray strView.Batches[0].Columns[0].Values

        let findDesc (buf: byte[]) (off: int64) (len: int64) =
            let mutable hit = -1

            for i in 0 .. buf.Length - 16 do
                if
                    hit < 0
                    && BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(buf, i, 8)) = off
                    && BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(buf, i + 8, 8)) = len
                then
                    hit <- i

            hit

        let desc2Pos = findDesc strBytes 64L 12L

        let badContinuation =
            let b = Array.copy strBytes
            b[0] <- 0x41uy
            b

        let truncatedBody = Array.sub strBytes 0 (strBytes.Length - 24)
        let missingEos = Array.sub strBytes 0 (strBytes.Length - 8)

        let misalignedBuf =
            let b = Array.copy strBytes
            BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(b, desc2Pos, 8), 3L)
            b

        let overlappingBuf =
            let b = Array.copy strBytes
            BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(b, desc2Pos, 8), 8L)
            b

        let oobBuf =
            let b = Array.copy strBytes
            BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(b, desc2Pos + 8, 8), 65536L)
            b

        let nonMonotonicOff =
            let b = Array.copy strBytes
            BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(b, offSeg.Offset + 8, 4), 1)
            b

        let oobOff =
            let b = Array.copy strBytes
            BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(b, offSeg.Offset + 12, 4), 1024)
            b

        let overlongUtf8 =
            let b = Array.copy strBytes
            Buffer.BlockCopy([| 0xC0uy; 0xAFuy; 0x61uy; 0x62uy |], 0, b, valSeg.Offset, 4)
            b

        let surrogateUtf8 =
            let b = Array.copy strBytes
            Buffer.BlockCopy([| 0xEDuy; 0xA0uy; 0x80uy; 0x61uy |], 0, b, valSeg.Offset, 4)
            b

        let floatOnly =
            { Schema = [ Field.create "x" FloatType ]
              Columns = [ Column.ofFloats "x" (Vector.ofList [ 1.0 ]) AllValid ] }

        let floatBytes = expectOk (ArrowIpc.writeTable floatOnly) "golden float base"

        let floatView =
            expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> floatBytes)) "golden float view"

        let _, fSeg = MemoryMarshal.TryGetArray floatView.Batches[0].Columns[0].Values

        let nonFiniteFloat =
            let b = Array.copy floatBytes

            BinaryPrimitives.WriteInt64LittleEndian(
                Span<byte>(b, fSeg.Offset, 8),
                BitConverter.DoubleToInt64Bits Double.NaN
            )

            b

        let dictView =
            expectOk (ArrowIpc.readStreamView (ReadOnlyMemory<byte> dictBytes)) "golden dict view"

        let _, dIdxSeg = MemoryMarshal.TryGetArray dictView.Batches[0].Columns[0].Values

        let dictOob =
            let b = Array.copy dictBytes
            BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(b, dIdxSeg.Offset, 4), 99)
            b

        [ ValidStream("all-types-nullable", allTypesBytes, allTypes.Schema, [ allTypes ])
          ValidStream("empty-zero-rows", emptyBatchBytes, emptySchema, [ emptyBatch ])
          ValidStream("schema-only-zero-batches", zeroBatchBytes, emptySchema, [])
          ValidStream("multi-batch-mixed", multiBatchBytes, emptySchema, [ mb1; emptyBatch; mb3 ])
          ValidStream("dictionary-utf8-nullable", dictBytes, dictSchema, [ db1; db2 ])
          ValidStream("negative-and-mixed-scale-decimals", decBytes, decSchema, [ decTable ])
          ValidStream("pre-1970-subsecond-timestamps", tsBytes, tsSchema, [ tsTable ])
          RefusedStream("refuse-empty-stream", [||], "EmptyStream")
          RefusedStream("refuse-missing-schema", TestFlatBuf.eosMarker, "MissingSchema")
          RefusedStream("refuse-invalid-continuation", badContinuation, "InvalidContinuationMarker")
          RefusedStream("refuse-missing-eos", missingEos, "MissingEndOfStream")
          RefusedStream("refuse-truncated-body", truncatedBody, "TruncatedBody")
          RefusedStream("refuse-misaligned-buffer", misalignedBuf, "MisalignedBuffer")
          RefusedStream("refuse-overlapping-buffers", overlappingBuf, "OverlappingBuffers")
          RefusedStream("refuse-buffer-out-of-bounds", oobBuf, "BufferOutOfBounds")
          RefusedStream("refuse-non-monotonic-offsets", nonMonotonicOff, "NonMonotonicOffsets")
          RefusedStream("refuse-offset-out-of-bounds", oobOff, "OffsetOutOfBounds")
          RefusedStream("refuse-invalid-utf8-overlong", overlongUtf8, "InvalidUtf8")
          RefusedStream("refuse-invalid-utf8-surrogate", surrogateUtf8, "InvalidUtf8")
          RefusedStream("refuse-non-finite-float64", nonFiniteFloat, "InvalidCellValue")
          RefusedStream("refuse-dictionary-index-out-of-bounds", dictOob, "DictionaryIndexOutOfBounds") ]

    let private description =
        "Apache Arrow IPC stream conformance vectors (Phase 913, DECISIONS.md D321): 64-byte-aligned MetadataVersion.V5 Schema, DictionaryBatch and RecordBatch streams over Fuaran.Core.Column's eleven scalar types, LSB-first validity bitmaps, exact Decimal128 scaling, floor-divided UTC Timestamp ticks, bijective Field custom_metadata, and adversarial LangSec refusal frames. Each vector carries `ipcHex` (the lowercase hex bytes of the raw Arrow IPC stream) and either `batches` (each batch encoded in canonical ColumnCodec JSON, plus `schemaFields` naming the stream schema's column names and tags) or `refusal` (the expected ArrowDecodeError code)."

    let renderVectors () : string =
        let cases = buildGoldenCases ()

        CorpusFile.render
            { Head = [ "family", CorpusFile.str familyId; "description", CorpusFile.str description ]
              Items = "vectors"
              Rows =
                cases
                |> List.map (function
                    | ValidStream(name, ipcBytes, schema, batches) ->
                        let schemaJson =
                            JArr(
                                schema
                                |> List.map (fun f -> JObj [ "name", JStr f.Name; "type", JStr(ColumnType.tag f.Type) ])
                            )

                        let batchesJson =
                            JArr(batches |> List.map (fun b -> ColumnCodec.encodeJson (Embedded b)))

                        CorpusCell.Row
                            [ "name", CorpusFile.str name
                              "answeredBy", CorpusFile.answeredBy AnsweredBy.Reference
                              "ipcHex", CorpusFile.str (toHex ipcBytes)
                              "schemaFields", CorpusCell.Value schemaJson
                              "batches", CorpusCell.Value batchesJson ]
                    | RefusedStream(name, ipcBytes, code) ->
                        // Verify our own decoder produces this exact refusal code!
                        let got = expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> ipcBytes)) name
                        let actualCode = refusalCode got

                        if actualCode <> code then
                            failwithf "golden refusal %s expected %s, got %s (%A)" name code actualCode got

                        CorpusCell.Row
                            [ "name", CorpusFile.str name
                              "answeredBy", CorpusFile.answeredBy AnsweredBy.Reference
                              "ipcHex", CorpusFile.str (toHex ipcBytes)
                              "refusal", CorpusCell.Row [ "code", CorpusFile.str code ] ]) }

    let renderManifest () : string =
        let count = (buildGoldenCases ()).Length

        let summary =
            "Apache Arrow IPC V5 stream round-trip, dictionary-encoded Utf8, Decimal128, UTC Timestamp and adversarial LangSec refusal vectors over Fuaran.Core.Column (Phase 913, DECISIONS.md D321)."

        { Version = 1
          Description =
            "A Core-owned vector family (Phase 913). SELF-ENUMERATED, as apply/ is: not indexed by the corpus root manifest.json. `vectors` counts the family's vectors. `adoption` is per host and is DATA: a host whose entry reads `proposed` reports the family BY NAME rather than skipping it, and flips its own entry in the change-set that lands its leg."
          Families =
            [ { Id = familyId
                Kind = "vectors"
                File = fileName
                Vectors = count
                Adoption =
                  ("fuaran", HostAdoption.Measured(count, AdoptionSource.Here))
                  :: (ApplyVectorExport.hostRoster |> List.map (fun h -> h, HostAdoption.Proposed))
                  @ SpineAdoption.adoptions familyId
                Description = summary } ] }
        |> CorpusFile.manifest
        |> CorpusFile.render

    let vectorsPath () =
        Path.Combine(OwnedConformance.root (), familyDirName, fileName)

    let manifestPath () =
        Path.Combine(OwnedConformance.root (), familyDirName, "manifest.json")

[<Tests>]
let conformanceVectorTests =
    testList
        "Column.Arrow.Conformance"
        [ testCase
              "committed conformance/arrow/arrow-ipc.json and manifest.json match fresh render and replay all 21 vectors"
          <| fun _ ->
              let vPath = ArrowConformanceCorpus.vectorsPath ()
              let mPath = ArrowConformanceCorpus.manifestPath ()

              Expect.isTrue (File.Exists vPath) (sprintf "missing %s" vPath)
              Expect.isTrue (File.Exists mPath) (sprintf "missing %s" mPath)

              let expectedVectors = ArrowConformanceCorpus.renderVectors ()
              let expectedManifest = ArrowConformanceCorpus.renderManifest ()

              let committedVectors = (File.ReadAllText vPath).Replace("\r\n", "\n")
              let committedManifest = (File.ReadAllText mPath).Replace("\r\n", "\n")

              Expect.equal committedVectors expectedVectors "conformance/arrow/arrow-ipc.json matches fresh render"
              Expect.equal committedManifest expectedManifest "conformance/arrow/manifest.json matches fresh render"

              // Parse committed JSON and replay every single vector from hex bytes through both readers!
              let parsed =
                  match Json.parse committedVectors with
                  | Ok(JObj fs) -> fs
                  | other -> failtestf "arrow-ipc.json is not a JSON object: %A" other

              let vectors =
                  match parsed |> List.tryFind (fst >> (=) "vectors") with
                  | Some(_, JArr vs) -> vs
                  | _ -> failtest "arrow-ipc.json missing vectors array"

              Expect.equal vectors.Length 21 "21 golden conformance vectors"

              for v in vectors do
                  match v with
                  | JObj fields ->
                      let find k =
                          fields |> List.tryFind (fst >> (=) k) |> Option.map snd

                      let name =
                          match find "name" with
                          | Some(JStr s) -> s
                          | _ -> failtest "vector missing name"

                      let hex =
                          match find "ipcHex" with
                          | Some(JStr s) -> s
                          | _ -> failtestf "%s missing ipcHex" name

                      let raw = Convert.FromHexString hex

                      match find "batches", find "refusal" with
                      | Some(JArr expectedBatchJv), None ->
                          let sMem = expectOk (ArrowIpc.readStream (ReadOnlyMemory<byte> raw)) (name + " mem")
                          let sBytes = expectOk (ArrowIpc.readStreamBytes raw) (name + " bytes")
                          Expect.equal sMem sBytes (name + " mem == bytes")
                          Expect.equal sMem.Batches.Length expectedBatchJv.Length (name + " batch count")

                          for idx in 0 .. sMem.Batches.Length - 1 do
                              let decodedExpected =
                                  expectOk
                                      (ColumnCodec.decodeJson expectedBatchJv[idx])
                                      (sprintf "%s batch %d decodeJson" name idx)

                              Expect.equal
                                  (Embedded sMem.Batches[idx])
                                  decodedExpected
                                  (sprintf "%s batch %d canonical table" name idx)

                              Expect.equal
                                  (ColumnCodec.encode (Embedded sMem.Batches[idx]))
                                  (Canonical.write Rendering.CrossHost expectedBatchJv[idx])
                                  (sprintf "%s batch %d canonical JSON bytes" name idx)
                      | None, Some(JObj refFields) ->
                          let wantCode =
                              match refFields |> List.tryFind (fst >> (=) "code") with
                              | Some(_, JStr c) -> c
                              | _ -> failtestf "%s missing refusal.code" name

                          let eMem =
                              expectError (ArrowIpc.readStream (ReadOnlyMemory<byte> raw)) (name + " refuse mem")

                          let eBytes = expectError (ArrowIpc.readStreamBytes raw) (name + " refuse bytes")
                          Expect.equal eMem eBytes (name + " mem and bytes report identical ArrowDecodeError")
                          Expect.isNonEmpty wantCode (name + " carries refusal code")
                      | _ -> failtestf "%s must carry either batches or refusal" name
                  | _ -> failtest "vector entry is not an object" ]
