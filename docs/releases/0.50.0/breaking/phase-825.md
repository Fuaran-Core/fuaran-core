- **The keyed capture journal binds the invocation, not its key** (Phase 825, DECISIONS.md D325, D302.3) — class
  **breaking**; no key, hash function or stored journal moves. An invocation key ends in a 32-bit hash, so a second
  invocation with the first one's key is found in under a second, and its replay was answered with the first one's value.
  An attempt now carries the SHA-256 of its invocation's pre-image as its value, where it carried `null`. A replay for
  another invocation under that key is `KeyedCaptureFault.IdentityMismatch`, and so is a `QueryRegistry.settleCaptured`
  with another invocation's ticket. Every captured verb of `CapabilityRegistry`, `QueryRegistry` and `Seam` passes the
  identity, a paged read's page included. `SeamCapture` gains `Identity`; `KeyedCapture.beginEffectKeyed`,
  `captureEffectKeyed` and `replayEffectKeyed` take the invocation's pre-image after the key; `KeyedCapture.checkInvocation`
  and `Query.invocationPreimagePage` are new. `Conformance.keyedCaptureLaws` holds the refusal over keys that really
  collide, and `conformance/laws/keyed-capture-laws.json` (family `keyedCaptureLaws`, 18 vectors, every host `proposed`)
  pins it. **Migration:** a match on `KeyedCaptureFault` gains an `IdentityMismatch` arm. A host's own `SeamCapture` gives
  as `Identity` the text its `Key` hashes, with the declaration's id and no hash taken. A direct call to one of the three
  verbs passes `Capability.invocationPreimage`, `Query.invocationPreimagePage` or its own injective text. A host that
  journals through `EffectCapture` threads the pre-image as `eff` in place of the key. A journal written before `0.50.0`
  verifies, replays and extends with no change, its attempts unchecked; one written now has other hashes than the same
  session had, since an attempt's value is in its hash.
