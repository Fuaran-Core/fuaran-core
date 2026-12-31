- **A DAG whose nodes do not all drain is broken, whatever its ids recompute to** (Phase 824, DECISIONS.md D324, D302.2)
  — class **breaking**; no node id, hash or wire byte moves. `DagBreakReason` gains `Cyclic`, spelled `cyclic history`.
  `Dag.firstBreak` answers it once no node fails a check of its own: the break names the ordinally smallest node on or
  below a cycle, with an empty `Expected` and, as `Got`, that node's first parent that never drains either. So
  `Dag.verifyDag`, `Dag.fromJsonlVerified`, `Dag.verifyLanes`, `Dag.loadLanesVerified`, `Dag.rehash` and
  `Dag.rehashLanes` refuse a cyclic store, and `Dag.firstBreakFrom` / `firstBreakFromIn` answer the same break from a
  checkpoint. Until now a cycle whose ids recompute verified, and under `OpStream.defaultHash` one is found in under a
  second. `Dag.RehashFault.Cyclic` is removed: `rehash` verifies its source first, so a cycle is `Unverified`.
  `Conformance.dagBreakReasonLaws` builds a cycle each iteration. **Migration:** a match on `DagBreakReason` gains a
  `Cyclic` arm, and one on `Dag.RehashFault` loses its `Cyclic` arm. A store written by `append` or `merge` holds no
  cycle and verifies as before; a hand-built or edited store that does is refused where it was accepted.
