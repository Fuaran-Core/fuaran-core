- **Every generator entry takes a `CheckedIdl`, which only the declaration check mints** (Phase 877,
  `Fuaran.Core.Idl` and `Fuaran.Core.Idl.Codegen`, DECISIONS.md D310) — class **breaking**: `retype` on the
  public surface, and behavioural where a vocabulary the check refuses reached an entry; the generated text of an
  admitted vocabulary and the wire do not move. (1) `CheckedIdl` is new, read through `.Idl`, and
  `Declare.check : Idl -> Result<CheckedIdl, VocabularyFault list>` is its only constructor. (2) `Artifact.parse`,
  `parseDetailed`, `ofJson` and `ofJsonDetailed` answer a `CheckedIdl`. `Artifact.codec` and `codecWith` stay
  `Codec<Idl>`, and their decode side answers an `Idl`, which no generator entry accepts. (3) Every `Gen` and
  `FStarTarget` entry takes a `CheckedIdl`, and so do `Trust.scaffoldFSharp`, `ContractProjection.capabilityOf` and
  `ContractProjection.capabilities`. `VectorModel.Idl` holds one. (4) `ContractProjection.capabilities` answers a
  `Capability list` with no `Result`: its only refusal was the check's. (5) `Proposal.applyDelta` takes and answers
  a `CheckedIdl`. (6) `FStarTarget.contractTypes` answers `Result<CheckedIdl * string list, CodegenError>`, and
  checks the vocabulary it derives. (7) A vocabulary the check refuses now has no generated text; before this
  change some reached generated text from the F#, TypeScript, schema and codec-only entries. Among them: an alias
  spelt as a key its object carries, a declared default that is not canonical, and a host-only member not typed
  `TFn`. **Migration:** read a vocabulary through `Artifact.parse`, or pass a built one through `Declare.check`, and
  hand the `CheckedIdl` to the entries. Where a caller matched on `capabilities`' `Result`, take the list. Where it
  read `VectorModel.Idl` as an `Idl`, read `.Idl.Idl`.
