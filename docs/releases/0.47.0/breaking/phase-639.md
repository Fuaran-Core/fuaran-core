- **A tuple that reaches a node through a recursive reference's arguments is refused at its declaration** (Phase
  639's tuple rule, `Fuaran.Core.Idl`, DECISIONS.md D251) — class **breaking**: no public signature moves, and a
  vocabulary that loaded at `0.46.0` is refused. The rule that a tuple holds data, never a node, a bare kind or a
  tree op at any depth read a reference's type arguments only the first time the walk met its declaration, so a
  reference met again inside that declaration answered "holds no tree" without reading them: a field of type
  `(Box<str>, int)`, where `Box<T>` declares `value: T` and `next: Box<node>`, was admitted though a value of it
  holds a node. A reference's arguments are now read wherever it stands, and the walk into a declaration's members
  alone is guarded against cycles. `Declare.errors`, and so `Artifact.ofJson` and `Proposal.applyDelta`, refuse
  such a field as `<at>: a tuple holds data, never a node, a bare kind or a tree op at any depth; a tree is held by
  a list, a record or a union, which every traversal walks`. The declaration check's four type walkers now match
  one internal shape that names every case of `IdlType`, so a new case cannot be given a walker's default answer
  (D287.3); every other answer is unchanged. **Migration:** a vocabulary refused here moves the tree out of the
  tuple, into a record or a union member, as the refusal says.
