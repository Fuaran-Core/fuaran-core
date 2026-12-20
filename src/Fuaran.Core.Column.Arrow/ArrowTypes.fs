namespace Fuaran.Core

/// Typed, total LangSec refusals returned when decoding an untrusted Apache Arrow IPC stream (Phase 913, DECISIONS.md D321).
[<RequireQualifiedAccess>]
type ArrowDecodeError =
    /// Input buffer contains zero bytes.
    | EmptyStream
    /// Stream reached end-of-stream or a batch message before presenting a Schema message.
    | MissingSchema
    /// Stream presented a second Schema message after the initial Schema.
    | DuplicateSchema of offset: int
    /// Stream ended without the 8-byte `[0xFFFFFFFF, 0x00000000]` end-of-stream marker.
    | MissingEndOfStream of offset: int
    /// Unexpected trailing bytes appeared after the end-of-stream marker.
    | TrailingBytesAfterEndOfStream of offset: int * remainingBytes: int
    /// Message frame did not begin with the 4-byte `0xFFFFFFFF` continuation marker.
    | InvalidContinuationMarker of offset: int * actual: uint32
    /// Message frame declared a negative or non-8-byte-aligned metadata byte length.
    | InvalidMetadataLength of offset: int * length: int
    /// Stream ended before a frame header or its declared metadata FlatBuffer completed.
    | TruncatedFrame of offset: int * neededBytes: int * availableBytes: int
    /// Message declared a negative or non-8-byte-aligned body byte length.
    | InvalidBodyLength of offset: int * length: int64
    /// Stream ended before the message body's declared byte length completed.
    | TruncatedBody of offset: int * neededBytes: int64 * availableBytes: int
    /// FlatBuffers root, vtable, inline slot, uoffset, string or vector failed structural bounds checks.
    | MalformedFlatBuffer of offset: int * detail: string
    /// Message declared an unsupported Arrow FlatBuffers MetadataVersion (expected V5 = 4, or V4 = 3).
    | UnsupportedMetadataVersion of version: int16
    /// Schema declared big-endian or unknown buffer endianness (expected Little = 0).
    | UnsupportedEndianness of endianness: int16
    /// Message declared an unsupported header union tag (for example Tensor or SparseTensor).
    | UnsupportedMessageHeader of headerType: byte
    /// RecordBatch declared body compression, which the zero-copy uncompressed codec does not apply.
    | UnsupportedCompression
    /// Field declared an Arrow data type outside the supported ColumnType mapping.
    | UnsupportedArrowType of column: string * detail: string
    /// Timestamp field declared a non-UTC timezone identifier.
    | UnsupportedTimezone of column: string * timezone: string
    /// Decimal field declared unsupported bitWidth, precision outside 1..38, or scale outside 0..38.
    | InvalidDecimalParameters of column: string * precision: int * scale: int * bitWidth: int
    /// Frame exceeded an explicit row, column, batch, metadata or body byte budget in ArrowReadOptions.
    | BudgetExceeded of limitName: string * actual: int64 * limit: int64
    /// Buffer offset inside a message body violated the required 8-byte or 64-byte alignment.
    | MisalignedBuffer of bufferIndex: int * offset: int64 * requiredAlignment: int
    /// Buffer offset or byte length fell outside the message body bounds or overflowed int64 arithmetic.
    | BufferOutOfBounds of bufferIndex: int * offset: int64 * length: int64 * bodyLength: int64
    /// Two non-empty buffer descriptors in one message body overlapped in byte range.
    | OverlappingBuffers of firstBufferIndex: int * secondBufferIndex: int
    /// RecordBatch buffer descriptor count did not match the schema's expected buffer count.
    | BufferCountMismatch of expected: int * actual: int
    /// RecordBatch FieldNode count did not match the schema's field count.
    | FieldNodeCountMismatch of expected: int * actual: int
    /// FieldNode length disagreed with RecordBatch length or declared an invalid null count.
    | InvalidFieldNode of column: string * length: int64 * nullCount: int64 * batchLength: int64
    /// Column omitted its validity bitmap while declaring a positive null count.
    | InvalidValidityBuffer of column: string * detail: string
    /// Buffer byte length was smaller than required for the batch's row count and element width.
    | BufferTooSmall of column: string * kind: string * requiredBytes: int64 * actualBytes: int64
    /// Utf8 or LargeUtf8 offset array contained a negative initial offset or a decreasing adjacent pair.
    | NonMonotonicOffsets of column: string * row: int * previousOffset: int64 * currentOffset: int64
    /// Utf8 or LargeUtf8 offset exceeded the byte length of the accompanying UTF-8 data buffer.
    | OffsetOutOfBounds of column: string * row: int * offset: int64 * dataLength: int64
    /// UTF-8 data slice contained an ill-formed RFC 3629 byte sequence.
    | InvalidUtf8 of column: string * row: int * byteOffset: int
    /// Dictionary-encoded column referenced a dictionary id before any DictionaryBatch defined it.
    | MissingDictionaryBatch of column: string * dictionaryId: int64
    /// Present row in a dictionary-encoded column held an index outside `0 .. dictionaryLength - 1`.
    | DictionaryIndexOutOfBounds of column: string * row: int * index: int64 * dictionaryLength: int
    /// Present scalar cell violated Fuaran.Core.Column's canonical range (non-finite float, out-of-range date or instant, or decimal overflow).
    | InvalidCellValue of column: string * row: int * detail: string
    /// Reserved custom_metadata entry on a Field failed validation (for example an unparseable `fuaran:unit`).
    | InvalidFieldMetadata of column: string * key: string * detail: string
    /// Schema contained two fields with the same column name.
    | DuplicateColumnName of column: string

/// Typed refusals returned when encoding a Fuaran.Core.Column Schema and Table batches into an Apache Arrow IPC stream (Phase 913, DECISIONS.md D321).
[<RequireQualifiedAccess>]
type ArrowEncodeError =
    /// Input table failed `Table.validate` (duplicate names, ragged lengths, type mismatch or uncarriable cell).
    | InvalidTable of error: ColumnError
    /// A batch's schema differed from the stream's declared Schema, or a dictionary column name was not a StringType column.
    | SchemaMismatch of batchIndex: int * detail: string
    /// Present decimal cell carried more than 38 fractional digits, exceeding Arrow Decimal128's scale bound.
    | DecimalScaleOverflow of column: string * row: int * scale: int
    /// Present decimal cell scaled to the batch's uniform Decimal128 scale exceeded 38 digits or signed 128-bit bounds.
    | DecimalPrecisionOverflow of column: string * row: int * value: string
    /// Present nanosecond timestamp fell outside signed 64-bit epoch-nanosecond bounds.
    | TimestampNanosecondOverflow of column: string * row: int * second: float * fraction: int

/// Explicit structural and allocation caps enforced by the Arrow IPC decoder before slicing or allocating (Phase 913).
type ArrowReadOptions =
    {
        /// Maximum metadata FlatBuffer byte length per message (default: 16 MiB).
        MaxMetadataBytes: int
        /// Maximum body byte length per message (default: 256 MiB).
        MaxBodyBytes: int64
        /// Maximum rows permitted in a single RecordBatch or DictionaryBatch (default: 10,000,000).
        MaxRowsPerBatch: int
        /// Maximum cumulative rows permitted across all RecordBatches in a stream (default: 50,000,000).
        MaxTotalRows: int
        /// Maximum columns permitted in a Schema (default: 4,096).
        MaxColumns: int
        /// Maximum RecordBatch messages permitted in a stream (default: 65,536).
        MaxBatches: int
        /// When true, require every non-empty buffer offset in a message body to be 64-byte aligned; when false (default), enforce 8-byte Arrow IPC alignment.
        Require64ByteAlignment: bool
    }

/// Builders and defaults for `ArrowReadOptions`.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module ArrowReadOptions =

    /// Default safe caps for untrusted Arrow IPC streams (16 MiB metadata, 256 MiB body, 10M rows/batch, 50M total rows, 4,096 columns, 65,536 batches, 8-byte alignment).
    let defaults: ArrowReadOptions =
        { MaxMetadataBytes = 16 * 1024 * 1024
          MaxBodyBytes = 256L * 1024L * 1024L
          MaxRowsPerBatch = 10_000_000
          MaxTotalRows = 50_000_000
          MaxColumns = 4_096
          MaxBatches = 65_536
          Require64ByteAlignment = false }

/// Encoding options controlling optional dictionary encoding for `StringType` columns (Phase 913).
type ArrowWriteOptions =
    {
        /// Names of `StringType` columns to emit with Arrow `DictionaryEncoding` (`Int32` indices + preceding `DictionaryBatch` frame).
        DictionaryColumns: Set<string>
    }

/// Builders and defaults for `ArrowWriteOptions`.
[<RequireQualifiedAccess>]
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module ArrowWriteOptions =

    /// Default write options: all columns emitted as flat non-dictionary buffers with 64-byte alignment.
    let defaults: ArrowWriteOptions = { DictionaryColumns = Set.empty }

    /// Write options requesting dictionary encoding (`DictionaryBatch` + `Int32` indices) for the named `StringType` columns.
    let withDictionaryColumns (columnNames: string seq) : ArrowWriteOptions =
        { DictionaryColumns = Set.ofSeq columnNames }

/// A decoded Apache Arrow IPC stream: the stream's `Schema` and its sequence of materialised `Table` record batches.
type ArrowStream =
    {
        /// Stream schema, including restored `Field` units, labels, descriptions and extension metadata.
        Schema: Schema
        /// Materialised `Table` batches in stream order (empty for a schema-only zero-batch stream).
        Batches: Table list
    }

#if !FABLE_COMPILER
/// A validated, zero-copy view of one column's raw buffers inside an Apache Arrow IPC RecordBatch body over `ReadOnlyMemory<byte>`.
[<NoComparison; NoEquality>]
type ArrowColumnView =
    {
        /// Schema field for this column.
        Field: Field
        /// Logical row count in this batch.
        Length: int
        /// Null count derived from the validated validity bitmap (0 when all rows are present).
        NullCount: int
        /// LSB-first packed validity bitmap slice (`Empty` when all rows are valid and the bitmap was omitted).
        ValidityBitmap: System.ReadOnlyMemory<byte>
        /// Offsets buffer slice for flat `Utf8` (`int32`) or `LargeUtf8` (`int64`) columns (`Empty` for fixed-width and dictionary-indexed columns).
        Offsets: System.ReadOnlyMemory<byte>
        /// Values buffer slice (primitive elements, LSB-packed `Bool` bits, 16-byte `Decimal128` words, UTF-8 bytes, or dictionary indices).
        Values: System.ReadOnlyMemory<byte>
        /// Dictionary id when the field uses Arrow dictionary encoding; `None` for flat columns.
        DictionaryId: int64 option
    }

/// A validated, zero-copy view of one Apache Arrow IPC RecordBatch message over `ReadOnlyMemory<byte>`.
[<NoComparison; NoEquality>]
type ArrowBatchView =
    {
        /// Number of rows in this batch.
        RowCount: int
        /// Validated zero-copy column views in schema order.
        Columns: ArrowColumnView list
    }

/// A validated, zero-copy view of an Apache Arrow IPC stream over `ReadOnlyMemory<byte>`.
[<NoComparison; NoEquality>]
type ArrowStreamView =
    {
        /// Decoded stream schema.
        Schema: Schema
        /// Validated zero-copy batch views in stream order.
        Batches: ArrowBatchView list
    }
#endif
