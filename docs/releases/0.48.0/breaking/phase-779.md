- **A DAG write refuses a parent id carrying a `|`, and every reader is total over its input** (Phase 779,
  `Fuaran.Core.OpStream.Dag`, `Fuaran.Core.Wire`, DECISIONS.md D301) — class **breaking**: `DagAppendFault` gains
  `PipeInParentId`, judged after `CommaInParentId` and before the parent is looked up, by every write (`append`,
  `merge`, `appendOn`, `mergeAll` and the lane and script forms). The canonical `HashFn`s hash the sorted parents, a
  `|`, the actor, a `|` and the op, so a parent id holding a `|` moved the cut after the parents and two node
  descriptions shared one id. No hash function, node id, key or vector moves: every id the DAG mints is hex. The
  readers: `JDoc.reading` keeps its open containers on an explicit stack, so its depth cap refuses by name on a
  256 KB thread where the recursive reading ended the process; a null input to any reader is read as the empty text
  and refused at position 0, where it threw; and the re-scan after a shape mismatch looks each admitted token up in a
  set, where it was quadratic in them. No answer to a non-null input moves, and an erased member null still counts
  toward no bound (D159.2). **Migration:** a host matching `DagAppendFault` exhaustively adds the case. A write that
  named a parent id holding a `|` is refused; no id the DAG built carries one.
