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

## Measured: the invocation key

Four keys share one builder, `Hash.keyedBy prefix fields` (`src/Fuaran.Core.Text/Hash.fs`): the prefix, `#`, then
`Hash.fnv1a` of the fields' canonical pre-image (`Hash.canonicalFields`). They are `Capability.invocationKey`,
`Query.invocationKey`, `Query.invocationKeyPage` and `CapabilityPipeline.nodeInvocationKey`. The prefix is the
capability, query or node id, so two keys collide only within one declaration. `Cell.token` is not a hash: it is
an injective text token (`i:`, `f:`, `s:` and so on) that enters `Query.invocationKey`'s pre-image as a field, and
it is in D296.2's list for its float spelling, not for any hash.

**Case 5.** A capability `lookup` with one `AnyString` hole `q`; invocation A binds `q = account-alice` and keys
as `lookup#4359b30a`. The meet in the middle over the pre-image's text (read from `Hash.canonicalFields`, and held
equal to `Capability.invocationKey` before the search was trusted) found B, `q = acct-h7UbhB`, with the same key,
in 727,903 steps and 0.12 s. The attacker needs the target key only, not A's arguments: the key is what a journal
stores. What B then reaches:

| Reader of the key | What a colliding B gets | Boundary or lookup |
|---|---|---|
| A `Grant` (`Capability.grant`, `Query.grant`) | nothing: a grant is `Grant.ofInvocation` of the pre-image, which differs (measured: preimages and grants unequal). `PolicySeamLaws` certifies that a grant built from a key is not honoured. | the grant is the boundary, and it reads no hash (Phase 638) |
| The keyed journal's replay (`KeyedCapture.replayEffectKeyed`, reached by `Seam`, `CapabilityRegistry` and `QueryRegistry` `dispatchReplayed`) | A's recorded answer: with A captured, replaying B answers `alice-balance-1000`. With both captured, a B-first replay gives B A's answer and A B's. | lookup; B is admitted under its own grant first |
| The keyed journal's occurrence count (`attemptsOf`) and the ticket `(key, occurrence)` a pending dispatch returns | one counter for both: in record order each settles and replays as its own, so the cross-answer needs a replay order that differs from the record order, which the keyed journal exists to permit | lookup |
| The positional journal's identity guard (`EffectCapture.replayEffect` and `replayEffectStrict`, when a consumer threads the key as `eff`) | A's value at A's position instead of `IdentityMismatch` | lookup; it turns a detected divergence into a wrong value |
| A pipeline's node keys (`PipelineSeamLaws`, "no two of its nodes share a `nodeInvocationKey`") | a pipeline holding a colliding pair fails the law; the law samples a domain's generator and refuses nothing at run time | lookup |

So **the key is a lookup key at every reader, and a security boundary at none.** Phase 638 moved the one place
where a key decided an authorisation (the grant) onto the pre-image; `Function.memoKey` had already stopped hashing
for the same reason and keys its cache on the whole pre-image. What a second pre-image still buys is a wrong
answer in a replay: the journal answers by key, and the key does not determine the invocation. The party who
receives a replay's answers is the host replaying its own journal, not the attacker, so this is an integrity
defect of reproduction rather than a disclosure, unless a host serves a live session from a replayed journal.

## Every reader of the default

### Call sites in `src/`

No production verb calls `OpStream.defaultHash`: the one production site is its definition. Every other site
is a conformance family that samples under it when the consumer names no hash, or a vector that pins it.

| Site | What it is |
|---|---|
| `OpStream.defaultHash` (`Chain.fs`) | the definition, `Hash.fnv1a (prev + "|" + payload)` |
| `CapabilitySeamLaws`, `ChainStreamLaws`, `DagStreamLaws`, `PipelineSeamLaws` (two), `PolicySeamLaws`, `QuerySeamLaws` | the `HashFn` each family's default form samples under |
| `ConcurrencyLaws.reconcileLaws`, `FoldConfluence.laneFoldLaws` | the default forms of the `…With` families, which take the hash |
| `EncodingProfileVectors` (two) | the stream the profile vectors and the unnamed checkpoint walk are pinned over |
| `IntegrityLaws.hashFnAdversarialLaws` | the posture law: the default must admit a collision in budget |
| `ParityVectors` (`chain`, `defaultHash/genesis`, `hashSweep`) and `Families` (the roster) | the value vectors and the surface roster |

`Hash.fnv1a` has seven production call sites, and one of them is a chain: `Hash.keyedBy` (the four keys above),
`Tree.contentHash` and `Tree.encodeHash`, `Projection.digestOf`, `Schema.fingerprint`,
`ContentPack.signatureFingerprintIn` (always FNV-1a, D296.4) and `OpStream.defaultHash` itself. Each of the others
is a cache fingerprint or a lookup key in `Hash.fs`'s own vocabulary, and the cryptographic paths (`Tree.ownDigest`,
`Tree.frameDigest`, `Tree.digests`, `Validator.encodeVerdict`, `ContentAddress`) already take SHA-256.

### Vectors, law files and the hosts that answer them

| Pin | Values | Answered by |
|---|---|---|
| `ParityVectors`: `fnv1a/*` (6), `fnv1a32/*` (3), `defaultHash/genesis`, `chain/hash-0`, `chain/prev-1`, `chain/hash-1` | 13 rows | this library's .NET and Fable pipelines (the value leg) |
| `ParityVectors`: `hashSweep/000` to `123` | the FNV-1a and the default-chain column of 124 rows | the same two pipelines |
| `conformance/laws/capability-laws.json`, `capability-document-laws.json` | 14 `invocationKey` values | `fuaran-core-rs` (adopted), with twins of the key in `fuaran-ts` and `fuaran-go` |
| `conformance/laws/field-laws.json` (`fingerprint`) | `Schema.fingerprint` values | `fuaran-core-rs` (adopted); `fuaran-py`, `fuaran-rs` and `fuaran-go` carry the fingerprint |
| `conformance/chain`, `conformance/dag`, `conformance/identity` | **SHA-256 only, no FNV-1a value** | `fuaran-core-rs`, `fuaran-core-go`, `fuaran-core-py` (adopted) |

The host chain spines do not run the default at all: the Rust spine's chain is `sha256Hex(prevHash ++ "|" ++
payload)` with no hash parameter, and the chain and DAG corpora every Core spine certifies against are SHA-256.
A chain written under the .NET default is already one no other spine reproduces. On the .NET side the default
reaches 371 references in 43 test files, through the law families above and the suite's own fixtures.

### Persisted stores written under the default

Named by the public package that writes them. A consumer that is not public is counted by kind and not named.

| Writer | What it writes under the default |
|---|---|
| `Fuaran.UI.ServerDriven` (`GridEditLog`) | an edit log chained over `OpStream.canonical OpStream.defaultHash`; held in memory, persisted only where a host writes it |
| `Fuaran.Modelling` (`ReferenceBackend`) | artifact references `ref:<defaultHash of the fit key>` and derived diagnostic values; a value derivation, not a chain |
| `Fuaran.UI.OpStream.Abstractions`, `Fuaran.UI.OpStream.Dag.Merge` | nothing: their chains and checkpoints run under `OpStream.sha256Hash` |
| five domain packages that are not public | each domain's op stream is built over the default; whether it persists is its host's choice |
| two applications that are not public | an op-DAG store and a session stream, each persisted as JSONL and read back verified |
| a planning store that is not public | frozen legacy streams from before it moved to SHA-256, accepted by verifying under the default as a fallback |
| every attestation, seal and ledger writer found | nothing: each one found runs its chain under SHA-256, so no estate attestation covers a default-hash head |

What a changed default (option (a) below) does to each kind of store:

| Store | Under a changed `OpStream.defaultHash` |
|---|---|
| a linear stream read back verified | **refuses**: the walk breaks at record 0 |
| a DAG read back verified | **refuses**: every node is `ContentIdMismatch` |
| a DAG appended to without verification | **silently forks**: content already held mints a second id, so convergence by content fails |
| a frozen legacy stream accepted by the fallback | **refuses** its own history: the fallback now verifies under SHA-256 |
| a reference derived from the default (`ref:` names) | **silently forks**: the same fit names a new artifact |
| a keyed or positional capture journal | its chain **refuses**; its keys do not move, since they are `Hash.keyedBy`, not the default |
| an in-memory edit log | nothing persisted moves |

No store **still verifies** under a changed default, except one that never verified. That is the price the
`STABILITY.md` posture names, measured.
