- **The column model gains a 64-bit integer** (Phase 893, `Fuaran.Core.Column`, `Fuaran.Core.Query`,
  `Fuaran.Core.Validator`, `Fuaran.Core.Conformance`, DECISIONS.md D311) — class **breaking**: `ColumnType.Int64Type`
  (tag `int64`, last in `ColumnType.all`), `Cell.Int64`, `ColumnData.Int64s`, `Column.ofInt64s` / `tryInt64s` and
  `Int64Text.isCanonical` / `tryParse`. Every value in [-2^63, 2^63-1] is held exactly on both pipelines and crosses
  as the JSON string of its canonical digits; a JSON number, a text out of shape and a text out of range are refused
  by name. `int` widens into `int64` and `int64` into `decimal`; neither widens to or from `float`. `Sum` over an
  int64 column is an exact `Int64`, refused as `AggregateOverflow` past 64 bits; `Count` is an `Int`, and the float
  statistics read each value at its nearest double. A numeric aggregate's refusal names `int64` beside the other
  numeric types. No existing column or cell byte moves. `laws/int64-laws.json` is a new law family, and the parity
  table gains its `int64` rows. **Migration:** give every exhaustive match over `ColumnType`, `Cell` and `ColumnData`
  an `Int64` arm.
