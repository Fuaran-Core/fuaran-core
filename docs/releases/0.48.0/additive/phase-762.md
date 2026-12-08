- **The content pack's fingerprint, a slot tree's spelling and the registries' keyed journals take the encoding
  they hash under** (Phase 762, DECISIONS.md D300) — class **additive**: `ContentPack.signatureFingerprintIn`,
  `ContentPack.packIn`, `CapabilityCodec.decodeArgsJsonIn` and `decodeArgsIn` (each taking an `EncodingProfile`),
  and `Seam.dispatchCapturedIn`, `CapabilityRegistry.dispatchCapturedIn`, `QueryRegistry.dispatchCapturedIn`,
  `dispatchPageCapturedIn`, `dispatchCapturedWithIn`, `dispatchPageCapturedWithIn` and `settleCapturedIn` (each
  taking a `StreamConfig`) join the surface beside the entries they twin, which keep their signatures and delegate
  under a literal `EncodingProfile.V2` or `StreamConfig.canonical`, so every byte they wrote they still write. A
  pack records the encoding its fingerprint was minted under in `BaseSignatureVersion`, as `v1:<fingerprint>`, and
  nothing for `v2`; `ContentPack.load` reads a version with no name, or a name it does not know, as `v2`. A tree
  argument is still handed on as authored (D298); the profile names only its strings' escape. The keys
  (`Capability.invocationKey`, `invocationPreimage`, `Query.invocationKey`, `Cell.token`,
  `CapabilityPipeline.nodeInvocationKey`) keep the names they have. **Migration:** none. A pack minted under
  `0.30.0` to `0.32.0` over a schema with a line feed, carriage return or tab, which no release since `0.33.0` loads,
  loads once `v1:` is written before its fingerprint. A reader older than `0.48.0` refuses every pack whose version
  names an encoding: it fails closed.
