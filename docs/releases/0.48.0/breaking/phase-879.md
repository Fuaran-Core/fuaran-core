- **The F\* target refuses a presence-keyed form past the certified bound, by name** (Phase 879,
  `Fuaran.Core.Idl.Codegen`, DECISIONS.md D303.3) — class **breaking**, behavioural: no `api/` row moves. The
  certified bound is what the certification vocabularies declare: a presence-keyed union of up to four cases, a
  key two cases synthesise, and a union held by a kind, a plain record, a tagged case or a type-parameterised
  union's case. A kind reaching a union of five or more cases, a key three or more cases synthesise, or a
  presence-keyed union held by a type-parameterised record was modelled and given a proof script no prover had
  checked. It is now refused with `CodegenError.UnmodellableInFStar`, naming the form, the bound and the field
  that holds it: `FStarTarget.partition` carries the refusal for that kind and models the rest, `proofKinds`
  leaves it out, and `vocabularyModule(From)`, `proofsModule(From)` and `vectorsModule(With)` refuse a selection
  that reaches it. A presence-keyed union on an op reaches no model, as before. The committed F\* modules and the
  generated text of every vocabulary inside the bound do not move. **Migration:** a caller whose vocabulary holds
  such a form selects the other kinds, or splits the union or moves its holder inside the bound. Moving the
  bound is a certification run: a certification vocabulary declaring the form, its model and proofs checked by
  the proof leg, and the bound raised to match.
