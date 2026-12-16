- **The compare-and-append, the idempotent append and total replay are proved** (Phase 868, `proofs/Chain.fst`,
  `proofs.json`) — class **internal**: no `api/` row, wire byte, verb or answer moves. Section 9 of the chain model
  states `OpStream.appendIf` / `appendManyIf`, their keyed forms and the compacted twins over an anchor (genesis or a
  snapshot's boundary) and proves four claims: `cas-append` (at the head the verb is `append`, at any other head
  `StaleHead` naming both with nothing appended; the batch all or none, an empty batch decided by the head; the
  compacted verbs answer as the whole stream's), `cas-no-lost-update` (of two writers from one head the second is
  refused, in either order, under the named premise that an append moves the head), `idempotent-append-converges` (a
  held key is its own entry under any head and changes nothing; a fresh key is the compare-and-append, binding the
  first record) and `total-witness-replays` (a never-refusing witness replays every stream, and compacts it, to the
  fold). The tested row `cas-differential` runs the extracted model beside every shipped verb over generated counter
  streams. `Compacted.appendIfTo` and `Compacted.appendIdempotentTo` leave the coverage exclusions for the ladder.
  The proof kit's asset carries the grown `Chain.fst`, so `copies.json`'s `proofsKit.sha256` moves with it.
