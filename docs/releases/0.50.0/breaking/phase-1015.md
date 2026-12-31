- **A lock on a node in a keyed position refuses a rewrite of its holder** (Phase 1015, DECISIONS.md D329, amending
  D118.5) — class **breaking** by behaviour; no `api/` row and no wire byte moves. Under a keyed scope an `UpdateNode`
  replaces every keyed subtree its node holds, and `WriteGate` named only the ids the payload carries, so a rewrite that
  left a locked keyed child out was admitted and the child was gone. `WriteGate.targetsOf` now names the ids of those
  subtrees too, and `decide` and `applyGated` answer `Locked` where they answered `Ok`. A lock on a structural child of
  the rewritten node does not refuse, because a rewrite keeps its node's structural children. No allow-list admits or
  refuses anything it did not before, though a denial can name another target: the first in id order may now be a keyed
  descendant. A scope that declares no keyed position answers as before. `Conformance.keyedApplyLawsAt` returns one result
  more, a law that a gated script leaves every locked subtree as it was, and its guard demands two arms more.
  **Migration:** an actor that must edit a node holding a locked keyed child needs that lock lifted; a payload that
  carries the child unchanged is refused, as it already was. A domain with keyed positions passes `OpScope.keyed` to the
  gate, since a plain scope cannot see them.
