- **The keyed capture journal crosses from one encoding to another** (Phase 761, DECISIONS.md D330) — class
  **additive**; no byte any existing entry writes moves. `KeyedCapture.rehash : StreamConfig -> StreamConfig -> HashFn ->
  KeyedCapture list -> Result<KeyedCapture list, KeyedRehashFault>` joins `Fuaran.Core.OpStream`. It holds its source to
  what `KeyedCapture.verifyKeyedCaptures` holds it to, refuses a broken chain as `KeyedRehashFault.Unverified` and a broken
  pairing as `Unpaired`, naming the record, and re-mints the hashes under the second config. It was the one chain here
  with no such route. **Only the chain moves:** every key and every attempt's identity is carried as recorded, so an
  invocation spelled as it was replays as it did and its effect does not run again.
  `StoredIdentity.keyedCaptureLaws` joins the stored-identity families in `Fuaran.Core.Conformance`, and
  `EncodingProfileVectors` moves a journal between the two profiles. **Migration:** none for a journal that stays where
  it is. A host that moves one keeps reading a recorded invocation's slot-tree arguments under the profile it recorded them
  under (`CapabilityCodec.decodeArgsJsonIn`). Read under the other, a tree holding a line feed, carriage return or tab asks
  for another key, and the replay is `KeyedCaptureFault.NoCapture`: that refusal is not leave to run the effect.
