- **`Ops.footprintIn` keeps its promise under a grammar, references and a keyed scope** (Phase 676, DECISIONS.md
  D327, amending D262.3) — class **breaking** for a reader of its verdict; no `api/` row and no wire byte moves. A pair
  it calls independent now commutes from the base under every policy and scope. Under a `Grammar` a rewrite reads its
  structural parent; under `Refs` a rewrite or a removal content-writes each declaration it drops, by name; under a
  keyed scope a rewrite content-writes the ids of the keyed subtrees it replaces. Four pairs become dependent: a
  rewrite beside a rewrite of its structural parent, under a grammar; a rewrite that drops a declaration beside a
  rewrite that refers to it, and a removal of a declaring node beside the same, under references; and a rewrite of a
  holder beside a rewrite of a node in the keyed subtree it replaces, under a keyed scope. Every pair that collides for
  one of those reasons moves with them, two ops that each drop a declaration of one name included. No pair moves the
  other way, and `Policy.none` over an unkeyed scope answers as before, as does the pure `footprint` everywhere.
  `Arbitration.arbitrateIn`, `Dag.conflictsIn`, `reconcileIn` and `reconcileManyIn` serialise the same pairs under a
  policy or a keyed scope. `Conformance.footprintLaws` returns five results where it returned four: the new law draws
  script pairs under each configuration and demands one independent pair of each. **Migration:** a caller that pinned
  one of these pairs as independent, or the number of results `footprintLaws` returns, updates the pin; a caller that
  arbitrates under a policy can see a proposal deferred that it used to accept and could not apply.
