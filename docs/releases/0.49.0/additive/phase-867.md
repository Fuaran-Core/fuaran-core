- **The compare-and-append takes a batch** (Phase 867, `Fuaran.Core.OpStream`, `Fuaran.Core.Conformance`,
  DECISIONS.md D317) — class **additive**. `OpStream.appendManyIf` chains several ops, all or none, under one expected
  head: at the head it is `appendMany`, at any other head `StaleHead` naming both, and an op the witness refuses
  part-way refuses the batch as `Domain (index, rejection)`, chaining nothing. `OpStream.appendManyIdempotentIf` is the
  keyed form: a key the index holds is `Duplicate` whatever the head, and a fresh key binds to the batch's first record.
  `Compacted.appendManyIfTo` and `Compacted.appendManyIdempotentIfTo` are the compacted twins. An empty batch is the
  stream unchanged at the head and `StaleHead` elsewhere. `Conformance.casLaws` gains five cells and
  `Conformance.idempotencyLaws` four, so their `cases` cells in `docs/conformance-families.json` move 600 → 1600 and
  800 → 1600; the `refused op` guard of `casLaws` also counts the batches refused part-way. No existing verb's
  signature or answer changes.
