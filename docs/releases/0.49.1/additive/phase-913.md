- **Zero-copy Apache Arrow IPC `V5` stream codec and cross-host golden vectors** (Phase 913, DECISIONS.md D321;
  `Fuaran.Core.Column.Arrow`, new package; `api/Fuaran.Core.Column.Arrow.txt`, first baseline;
  `conformance/arrow/arrow-ipc.json` and `conformance/arrow/manifest.json`) — class **additive**: a new packable
  package, no change to any existing `api/` or `api/wire/` baseline. `Fuaran.Core.Column.Arrow` reads and writes
  64-byte-aligned Apache Arrow IPC `MetadataVersion.V5` streams (`Schema`, `DictionaryBatch` and `RecordBatch`
  encapsulated frames plus the 8-byte end-of-stream marker) across all eleven `ColumnType` tags (`int`, `int64`,
  `float`, `bool`, `string` including `LargeUtf8` and dictionary-encoded `Utf8`, `date` as `Date32`, all four UTC
  `Timestamp` resolutions with floor-divided pre-1970 ticks, and exact two's-complement `Decimal128` with derived
  per-column scale `0..38`), LSB-first validity bitmaps, and bijective `Field` custom metadata (`Unit`, `Label`,
  `Description`, `Ext`). On `.NET`, `ArrowIpc.readStreamView` / `readStreamViewWith` validate untrusted frames and
  slice `ValidityBitmap`, `Offsets` and `Values` directly over `ReadOnlyMemory<byte>` with zero payload copies, and
  `ArrowIpc.readStream` / `readTable` materialise `Table` batches via `Vector.adopt` with zero per-row boxing;
  portable `byte[]` entry points (`readStreamBytes`, `readTableBytes`, `writeStream`, `writeTable` and their
  options variants) ship in the `fable/` source distribution with zero third-party dependencies. Hostile or
  truncated frames (bad continuation markers, negative or misaligned lengths, overlapping or out-of-bounds buffer
  descriptors, non-monotonic string offsets, ill-formed RFC 3629 UTF-8, out-of-bounds dictionary indices, non-finite
  present floats and explicit row/byte budget overruns) return typed `ArrowDecodeError` values with zero unhandled
  exceptions.
