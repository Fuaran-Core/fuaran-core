- **A capability declaration does not say where its body runs** (Phase 711, DECISIONS.md D333) — class **breaking**; the
  types `Placement` and `IslandKind`, the field `Capability.Placement` and the document's `placement` member are removed.
  Core read the value nowhere. `Capability.create` and, in `Fuaran.Core.Idl`, `ContractProjection.capabilityOf` and
  `ContractProjection.capabilities` lose the argument; `CapabilitySeamCodec` loses `encodePlacement`, `decodePlacement` and
  `decodePlacementStrict`. A declaration document that still carries `placement` is refused `UndeclaredMember` at that
  member, under `Lenient` and `Strict` alike and before any other fault. The capability vectors are written without the
  member, `capability-laws.json` gains `declaration-with-placement` and `declaration-with-placement-first` (146 vectors),
  and `seam-refusals.json` loses the union's fourteen (131). **Migration:** drop the third argument of
  `Capability.create id signature placement result` and the field from a record literal; the compiler names each site. A
  host that used the value keeps its own map from capability id to its own type, and reads it where it chooses the body
  (`docs/ADOPTION.md`, section 4c). **A repository that commits a generated capability file regenerates it**: the old file
  is refused.
