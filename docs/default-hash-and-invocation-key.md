# Whether the default chain hash and the invocation key move to SHA-256

**Status.** A design, written for fuaran-core#782. It measures what the default chain hash
(`OpStream.defaultHash`) and the invocation key (`Capability.invocationKey` and the keys built the same way) protect
today, sets out the choice with its costs, and recommends. **Ruled 2026-12-08 as [D302](../DECISIONS.md)**, as
recommended. Where this document and D302 differ, D302 governs. Nothing here changes code: no hash, key, vector,
public surface or version moves, and the build the ruling implies is listed at the end and not started.

Checked against the tree at `80150259` (the `0.48.0` draft slot, cut from `v0.47.1`, with fuaran-core#760, #762
and #779 landed). Every site is cited as `src/<path>.fs` and the symbol; a line number is a reading aid and goes
stale.

## The question

A security review asks that `Capability.invocationKey` and the op-stream's default chain hash stop using 32-bit
FNV-1a, because a collision is cheap to find and a forged or cyclic DAG can then verify. Three recorded positions
stand against a swap made on that sentence alone:

- `STABILITY.md` ("Hash-chain integrity posture") says the default is deliberately unchanged since a SHA-256
  digest shipped in `0.5.0`: `OpStream.defaultHash` stays FNV-1a "because changing it would silently invalidate
  every persisted chain", and a host that wants tamper evidence passes `OpStream.sha256Hash` through the `HashFn`
  seam. It names two regimes that are never interchanged: a cache fingerprint (`fnv1a`) and a crypto digest
  (`sha256*`).
- D296.4 fixes the content pack fingerprint's hash as `Hash.fnv1a` and has the attestation, and only the
  attestation, name its chain hash (`ChainHash`: `fnv1a-32`, `sha256`), an unnamed one reading as `fnv1a-32`.
- D296.2 and D300.4 keep the keys' bytes: `Capability.invocationKey` and `invocationPreimage`,
  `Query.invocationKey`, `invocationKeyPage` and `invocationPreimage`, `Cell.token` and
  `CapabilityPipeline.nodeInvocationKey` keep the names and the bytes they have.

The review's wording also names a symbol that does not exist, `Dag.defaultHash`. There is one default,
`OpStream.defaultHash` in `src/Fuaran.Core.OpStream/Chain.fs`: `Hash.fnv1a (prev + "|" + payload)`. The DAG has no
default of its own. It takes the `HashFn` of the `Stream` it is handed, and the review's `verifyDag` is
`Dag.verifyDag` over `Dag.firstBreak` in `src/Fuaran.Core.OpStream.Dag/DagOpStream.fs`.

**Nothing in Core picks a hash for its caller.** `OpStream.defaultHash` is a named value. Every chain and DAG verb
takes a `Stream`, and a `Stream` is built from a `HashFn` the caller passes (`OpStream.canonical hashFn w`,
`OpStream.ofConfig`). "The default" is therefore the name a consumer chose to pass, plus the hash the
conformance families sample under when a consumer names none. That decides what each option below can and cannot
move.
