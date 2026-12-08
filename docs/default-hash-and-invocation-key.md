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

## Measured: the chain and the DAG under the default

Each case below was built as code against this tree's Release build and run. The code is kept outside the
repository (it would pin a defect as expected behaviour, and the posture law below already pins the primitive);
its kernel is quoted at the end of this section. Every count is of FNV-1a steps (one UTF-16 code unit folded, or
unfolded), and every time is wall-clock on one desktop core, the search included.

**The primitive is a targeted second pre-image, not only a collision.** `Hash.fnv1a32` folds each UTF-16 code
unit as `h <- (h ^^^ unit) * 16777619u`. The prime is odd, so the step inverts:
`h = (h' * 16777619u^-1) ^^^ unit`. Given a fixed prefix, a fixed suffix and a target hash, a meet in the middle
over six free alphanumeric characters (three folded forward from the prefix, three unfolded back from the target
through the suffix, 62^3 = 238,328 each way) finds the middle that lands the target. A plain birthday search for
an untargeted collision is slower on structured text than the 2^16 rule suggests, and still cheap.

| Case | What was built | Work | Time | Under `OpStream.sha256Hash` |
|---|---|---|---|---|
| 1 | two op payloads, one prev, one `defaultHash` (`{"seq":0,"op":"pay-512789"}` and `pay-749192`) | 749,193 payloads; over 20 prevs median 1,105,891, range 312,383 to 1,959,821 | 0.7 s | no collision in 2,000,000 (3.9 s) |
| 2 | a three-record chain with record 0 rewritten and record 2's note ground so the tip lands on the honest head `251883a0` | 717,149 steps | 0.10 s | the forged head differs |
| 3 | a node `0badc0de` whose one parent is itself, its op ground so its id recomputes | 762,409 steps | 0.15 s | `verifyDag` is `false` |
| 4 | an honest genesis and child; the genesis op replaced (`grant-read` to `grant-admin-WeUl3T`) under the same id | 852,205 steps | 0.12 s | `verifyDag` is `false` |

What each one verifies as:

- **Case 2:** `OpStream.verifyChain` is `true` over the forged records and `OpStream.head` is the pinned head. Any
  signature over that head (`Attestation.attestHead`, `attestHeadAs` through `attestationSubject`) covers the
  forgery, because the subject is a function of the head alone.
- **Case 3:** `Dag.verifyDag` is `true`, `Dag.fromJsonlVerified` answers `Ok`, and `Dag.isAcyclic` is `false`. The
  walk drains the DAG topologically and checks the undrained nodes' ids too, but an undrained node is not itself
  a break, so a cycle whose ids recompute passes. `proofs/Chain.fst` says a cycle "needs a collision"; under
  32-bit FNV-1a a self-loop is a fixed point found in a sixth of a second.
- **Case 4:** `Dag.verifyDag` is `true` and the child's id still recomputes, so a store's history was rewritten
  below a node every replica already holds.

**The falsifier.** Each case was run under `OpStream.sha256Hash` with the same inputs, and each fails there as
the table says. Case 1's search was given the same budget under SHA-256 and found nothing. So the measured
property is the hash's, not the walker's.

**What the hash buys depends on whether a head is pinned.** With no head held outside the store, a forger who
can write records rewrites the chain end to end and every link recomputes, under SHA-256 exactly as under FNV-1a:
the cost is one hash per record either way. The hash's strength matters only where something the forger cannot
rewrite pins a value the chain must reproduce: a signature over a head or a seal (case 2), a node id another
replica or lane already holds (case 4), or a node id that names itself through its parents (case 3, where the
pin is the node's own id). Case 3 is the one that needs no outside pin at all, and it is also the one a check
that reads no hash closes: a DAG whose nodes do not all drain is not a DAG, whatever its ids say.

**The posture law already measures the primitive.** `Conformance.hashFnAdversarialLaws` asserts, over a
500,000-pre-image budget, that a wide stand-in admits no collision and that `OpStream.defaultHash` admits one,
"so a silent widening of the default would be flagged as a posture regression". The cases above add what the
law does not: that the collision is targeted, that it lands under a real verifier (`verifyChain`, `verifyDag`,
`fromJsonlVerified`), and what each landing breaks.

The kernel, as run (the forward table and the backward probe; `solve` returns the middle and the step count):

```fsharp
let fwd (h: uint32) (s: string) = s |> Seq.fold (fun h c -> (h ^^^ uint32 c) * P) h
let back (h: uint32) (s: string) = s |> Seq.rev |> Seq.fold (fun h c -> (h * Pinv) ^^^ uint32 c) h

let solve (prefix: string) (suffix: string) (target: uint32) (k: int) =
    let h0 = Hash.fnv1a32 prefix
    let table = Dictionary<uint32, string>()
    for a in words k do table[fwd h0 a] <- a
    let need = back target suffix
    words k |> Seq.tryPick (fun b ->
        match table.TryGetValue(back need b) with
        | true, a -> Some(a + b)
        | _ -> None)
```

Each case reads its prefix and suffix from the verb itself: a stream whose `HashFn` answers its own pre-image
(`fun prev payload -> prev + "|" + payload`) is handed to `OpStream.append` or `Dag.nodeId` with a marker in the
op, and the text is cut at the marker. So the pre-image solved is the one the verifier hashes, not a model of it.
