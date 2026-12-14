- **A contract method's argument and result types stay judged as written** (Phase 880, `Fuaran.Core.Idl.Codegen`,
  DECISIONS.md D311) — class **internal**: no `api/` row, generated text, wire byte or verdict moves. D303.4 set out
  to judge them at the instantiation, as a field's type is judged, so that a generic declaration restated with every
  reference rewritten would read as restated rather than breaking. Measured first, the restatement moves no document,
  but it does move the capability projected from the method, whose argument and result spaces carry the written
  type. A pipeline type check, a content pack load and a registry search by signature each refuse the restated
  method against what was made from the old one. So the rows stay as D260.16 states them: a move of either type is
  breaking. Tests pin the classifier's reading of the restatement on a field, an argument and a result, each seam's
  refusal, and a drawn property: where the classifier does not read a contract pair as breaking, every seam accepts
  it. **Migration:** none.
