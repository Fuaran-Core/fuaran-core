- **The F\* model's refusal of a presence condition over a member it does not hold is deleted** (Phase 878,
  `Fuaran.Core.Idl.Codegen`, DECISIONS.md D303.2) — class **internal**: no `api/` row, generated text, wire byte or
  verdict moves. The refusal ("the presence condition of member … which the model does not hold as a member of its
  own") was unreachable: every entry of the target takes a `CheckedIdl`, and the declaration check refuses each
  condition that could reach it, over a sibling that is undeclared, host-only or holds an inline record or a
  presence-keyed union, and one on a member of an inline declaration. A drawn property shows it: of 840 drawn
  vocabularies, one condition each over every kind of sibling a holder declares, the check admits only those over an
  optional, defaulted or required sibling, and every constructor of each admitted vocabulary's model holds the
  sibling its condition reads as a member of its own. The check's refusal of a condition over a host-only sibling
  and over a field holding an inline declaration is pinned by sentence. **Migration:** none.
