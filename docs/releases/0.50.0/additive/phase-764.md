- **`StreamConfig.canonical` and `OpStream.canonical` are `V2`'s bytes for good, and a profile maps to its config by
  name** (Phase 764, DECISIONS.md D323, D296.1 and D296.2) — class **additive**; no byte moves.
  `StreamConfig.ofProfile : EncodingProfile -> StreamConfig` joins `Fuaran.Core.OpStream`: `canonical` is `ofProfile
  EncodingProfile.V2` and `legacyEscape` is `ofProfile EncodingProfile.V1`. The two canonical names do not follow
  `EncodingProfile.current`, so a store that passes either keeps verifying when the live rule moves, and
  `EncodingProfileVectors` fails by name on a change that moves one. `Rendering.name : Rendering -> string option`
  and `Rendering.tryParse : string -> Rendering option` join `Fuaran.Core.Text` over `v1`, `v2`, `cross-host` and
  `declared`; a rendering nobody named has no name, and `EncodingProfile` gains no case. The committed vector table
  does not move. **Migration:** none; a consumer's own match from `EncodingProfile` to a config can become
  `StreamConfig.ofProfile`.
