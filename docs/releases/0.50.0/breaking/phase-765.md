- **An attestation names the encoding and the chain hash it was made under, and none is minted under `fnv1a-32`** (Phase
  765, DECISIONS.md D326, D296, D302.1) — class **breaking**; no hash function, chain, seal or `v2` subject moves. The new
  `ChainHash` (`fnv1a-32`, `sha256`) names the two hashes Core ships, and `OpStream.defaultHash` and `sha256Hash` are
  defined through it. `Attestation.attestHead`, `attestHeadAs`, `ofDescriptor` and `Dag.attestHead` take an
  `EncodingProfile` and a `ChainHash` in place of the config and the hash, with the op's encoder where there is a chain to
  read, and answer `Result<NamedAttestation option, _>`: the sink's `Attestation` with the two names. They refuse
  `fnv1a-32` (`AttestRefusal.LegacyChainHash`), under which another chain with the signed head is found in under a second,
  and a chain, node or seal that does not recompute under the names (`NotUnderNames`), a host's own `HashFn` included.
  `AttestationDescriptor.seal` takes the names in place of the stream and refuses `fnv1a-32`. `Dag.DagAttestFault` gains
  `Refused`. `Attestation.verifyNamed`, `verifyNamedAs`, `verifyNamedDescriptor` and `Dag.verifyNamed` read the names off the
  record; each refuses `fnv1a-32` and has a twin ending in `AcceptingLegacyHash` that does not. An absent encoding reads `v2`
  and an absent hash `fnv1a-32`, for good. `Conformance.attestationLawsAt` mints under `sha256`, so a run handed any other
  hash fails its round trip. `conformance/laws/named-attestation-laws.json` (family `namedAttestation`, 43 vectors, every
  host `proposed`) pins it. **Migration:** `attestHead sink cfg records` is
  `attestHead sink EncodingProfile.V2 ChainHash.Sha256 encode records`, whose `Ok(Some named)` holds the old record as
  `named.Attestation`; persist `named.Encoding` and `named.ChainHash` beside it. A chain under the default hash is moved with
  `OpStream.rehash` (`Dag.rehash`) before it is attested. A sink does not change. A record made before `0.50.0` verifies with no
  change through the verb that verified it: `verifyAttestation`, `verifyAttestationAs`, `verifyDescriptor` and
  `Dag.verifyAttestation` read no name. **A reader older than `0.50.0` reads a named record as an unnamed one.** Over a bare
  head that changes nothing. For a record naming anything but `v2`, a party's subject is recomputed as `v2` spells it, so a
  party holding a line feed, carriage return or tab is refused and any other verifies; nothing is accepted that was not
  signed. Such a reader does not see the hash's name either.
