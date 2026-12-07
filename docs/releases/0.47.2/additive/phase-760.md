- **The attestation descriptor, the attestation subject and the checkpoint walk take the encoding they hash under**
  (Phase 760, DECISIONS.md D299) — class **additive**: `AttestationDescriptor.encodeIn`,
  `Attestation.attestationSubjectIn` (each taking a `StreamConfig`) and `Dag.firstBreakFromIn` (taking a `Stream`)
  join the surface beside `encode`, `attestationSubject` and `firstBreakFrom`, which keep their signatures and
  delegate under `StreamConfig.canonical`, so every byte they wrote they still write. A DAG compacted under
  `StreamConfig.legacyEscape` now verifies from its checkpoint under a stream over that config
  (`Dag.firstBreakFromIn`), and is refused under the canonical one where an actor holds a line feed, carriage return
  or tab. `AttestationDescriptor.seal` and `firstFault` spell the claim as their stream's config does: over a stream
  `OpStream.canonical` built nothing moves. The party-bound attestation verbs (`Attestation.attestHeadAs`,
  `verifyAttestationAs`, `Dag.attestHead`, `Dag.verifyAttestation`) still sign the canonical subject. The
  encoding-profile vectors gain checks for each path under `v1` and `v2`, and the committed table does not move.
  **Migration:** none over a canonical stream. A descriptor sealed before `0.47.2` over a stream whose config is not
  `canonical`, whose claim holds a line feed, carriage return or tab, no longer recomputes, and is re-sealed under
  its stream (D299.2).
