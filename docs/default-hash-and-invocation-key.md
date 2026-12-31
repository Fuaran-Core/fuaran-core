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
| five packages that are not public | each one's op stream is built over the default; whether it persists is its host's choice |
| two applications that are not public | an op-DAG store and a session stream, each persisted as JSONL and read back verified |
| a planning store that is not public | frozen legacy streams from before it moved to SHA-256, accepted by verifying under the default as a fallback |
| every attestation, seal and ledger writer found | nothing: each one found runs its chain under SHA-256, so no attestation found covers a default-hash head |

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

## The options for the chain hash

**(a) The default becomes SHA-256, and FNV-1a stays as a named legacy hash.** `OpStream.defaultHash` would hash
`prev + "|" + payload` under `Hash.sha256Hex`, and a new name would keep FNV-1a for stores written before.

- *Moves:* the value of a name every consumer above passes. Each store in the table refuses or silently forks
  until its writer switches to the legacy name, and a writer that does not hear of the change forks rather than
  fails. `hashFnAdversarialLaws` loses its admitting arm, whose whole point is that the default admits a collision.
- *Cost:* breaking (`STABILITY.md`: a hash's values are the contract, so a value change is breaking though no
  signature moves); one additive line in `api/Fuaran.Core.OpStream.txt` for the legacy name. 128 parity values
  move (`defaultHash/genesis`, the three `chain/*` rows, the default column of the 124 `hashSweep` rows), on the
  .NET and Fable pipelines; no corpus file moves and no other host's vector moves, since their chains are
  SHA-256 already. Every consumer that persists under the default raises and chooses a name, in the same cohort
  sweep, and Core cuts a breaking minor.
- *Buys:* a consumer that passed the default by habit gets SHA-256. Measured, that is only worth something where a
  head is pinned (cases 2 and 4), and every writer that pins one, the attestation and ledger writers, already
  passes `OpStream.sha256Hash`.

**(b) The default stays, and the verifying entries refuse a non-cryptographic `HashFn` unless the caller names
it.** `HashFn` is `string -> string -> string`: Core cannot tell a cryptographic one from another, and a host's
own digest (an HSM's, or a platform `SHA256.HashData` chain such as a ledger's) has no name.

- *Moves:* every `Stream` would carry a hash name (a `ChainHash`, or a host case beside it), so every
  `OpStream.canonical` / `ofConfig` call, every verify verb and every journal verb changes signature. The cache
  streams (edit logs, in-memory sessions), whose verification guards against accidental corruption only, must
  name the legacy hash to keep verifying.
- *Cost:* breaking across `api/Fuaran.Core.OpStream.txt`, `Fuaran.Core.OpStream.Dag.txt`,
  `Fuaran.Core.Function.txt` and the conformance kit; no byte moves, so no vector moves; every consumer that
  builds a `Stream` raises. It amends D296.4 ("the axes vary independently, so no composite name is minted"
  stays, but the hash name moves onto the stream) and Phase 516's one-value stream gains a second identity field.
- *Buys:* a loud refusal where a cache stream is verified, which is where SHA-256 buys nothing.

**(c) The default stays, and the tamper-evident paths are the ones required to take a cryptographic digest.** A
path is tamper-evident when a signature or another party's record pins a value the chain must reproduce: an
attestation of a head (`Attestation.attestHead`, `attestHeadAs`, `Dag.attestHead`), and a descriptor's seal
(`AttestationDescriptor.seal`, `Attestation.ofDescriptor`). fuaran-core#765 gives the attestation the closed
`ChainHash` name D296.4 rules (`fnv1a-32`, `sha256`). Under (c) minting an attestation or a sealed descriptor
under `fnv1a-32` is refused, and a record that names `fnv1a-32`, or names none and so reads as `fnv1a-32`, verifies
only through a verb whose name says it accepts the legacy hash.

- *Moves:* no hash, id, key or stored byte. What moves is a verb's answer: an attestation over a default-hash
  head, which binds nothing against a forger (case 2), is no longer mintable by name, and an old one is read only
  by a caller who asks for the legacy verb. The verbs that take a raw `HashFn` stay for a host's own digest, as
  D296.4 already has them.
- *Cost:* breaking behavioural, on the slot fuaran-core#765 already makes breaking (its record gains two names);
  one refusal case and one legacy verb in `api/Fuaran.Core.OpStream.txt` and `Fuaran.Core.OpStream.Dag.txt`. No
  existing vector moves: 765's planned attestation vectors gain the refusal and the legacy read. No host has
  adopted an attestation vector yet. No consumer found has to change: every attestation and seal writer in the
  table runs under SHA-256. A consumer not read for this design that attested a default-hash head reads it back
  through the legacy verb, named, rather than silently.
- *Buys:* case 2 closed where it matters, the one path whose purpose is adversarial; and case 4 closed wherever the
  held id is the one a party signed. Case 4 elsewhere, a node id another replica holds unsigned, stays the stream's
  choice of hash, as the posture already says.

**(d) The posture stands as recorded.** Nothing moves. Case 2 stays open on the attestation path, where a host
can sign a default-hash head and nothing tells it that the signature binds nothing; and case 3 stays open on
every hash that is not collision-resistant.

**A complement that no option above supplies: a cycle is a break whatever the hash.** Case 3 needs no pinned head.
`Dag.firstBreak` already drains the DAG and holds the undrained nodes (those on or below a cycle) in hand, and a
store built through `Dag.append` / `Dag.merge` can never hold one. Naming the earliest undrained node as a break
closes case 3 under every `HashFn`, a host's own included, and moves no byte. Its cost is one `DagBreakReason`
case (a closed union, so breaking), its wire string, the `dagBreakReasonLaws` roster, and the Rust spine's twin.

## The options for the invocation key

**(K1) The keys move to SHA-256.** `Hash.keyedBy` would end in `Hash.sha256Hex`.

- *Moves:* every key, so every journalled session's replay answers `NoCapture` for every invocation (a typed
  refusal, never a wrong value) and every pending ticket in flight cannot settle. D296.2 and D300.4 are reversed.
- *Cost:* breaking; no signature moves. 14 law-corpus values move (`capability-laws.json`,
  `capability-document-laws.json`) and `fuaran-core-rs`'s adoption of both families, with the twins in
  `fuaran-ts` and `fuaran-go`. The capture-key laws and the Phase 225 theorem are unchanged: they are about the
  pre-image.
- *Buys:* case 5's cross-answer becomes infeasible.

**(K2) The key stays, and the keyed journal binds the invocation rather than its key.** The attempt record a
captured dispatch journals carries `null` as its value today. It would carry the invocation's identity
(`invocationPreimage`, or its SHA-256 digest; the build chooses), and a replay whose identity differs from the
attempt's under one key is a typed refusal, never another invocation's answer. A record with no identity (every
journal written before) reads as unchecked, as D296.3 reads an absent name.

- *Moves:* the value bytes of attempt records written after the change; no key, no existing record, no chain
  already written. `KeyedCaptureFault` gains a case and the replay verbs take the identity, which the seam
  already holds (the declaration and the arguments).
- *Cost:* breaking (a closed union gains a case); additive or breaking in `api/Fuaran.Core.OpStream.txt` and
  `Fuaran.Core.Function.txt` by how the replay verbs take the identity. No law-corpus value moves; a keyed-capture
  vector for the refusal is new. Hosts: none adopts the keyed journal as a corpus family today.
- *Buys:* case 5 closed whatever the key's width, by the same move Phase 638 made for grants and `Function.memoKey`
  made for the memo cache: the 32-bit hash finds the record, and the exact identity decides it.

**(K3) The key stands as recorded.** Nothing moves; case 5 stays a defect of reproduction, documented.

## The relation to the identity-encoding rulings

D296 ruled what a hashed path names about its **encoding**. This document is about its **hash function**, the
other axis D296.4 says varies independently. What each part of D296 has built, or will, and where the hash enters:

- **D296.1** (a chain path takes the rule inside its `Stream`): built by fuaran-core#760 (D299: the attestation
  descriptor and subject take a `StreamConfig`, the checkpoint walk a `Stream`) and #762 (D300: the fingerprint
  and the slot-tree spelling take an `EncodingProfile`, the registry journals the caller's `StreamConfig`). A
  `Stream` is one value of three fields, the config, the `HashFn` and the witness (Phase 516), so every chain path
  #760 and #762 touched already takes its hash from the same value as its encoding. Nothing here moves that.
- **D296.2** (the names in force; the keys keep their bytes): the cross-host names are fuaran-core#764's work, not
  started. D300.4 repeats the key rule for #762's verbs. K2 keeps it; K1 would supersede it for the keys.
- **D296.3** (a record with no name reads as `v2`): K2 reads a journal record with no identity the same way, as
  the state in force before the field existed (unchecked).
- **D296.4** (an encoding name covers the encoding; the attestation also names its chain hash): fuaran-core#765's
  work, not started. Under (c) it stands, and gains one rule: `fnv1a-32` stays in the vocabulary so old records
  can be read, minting under it is refused, and a record naming it, or naming none, verifies only through the
  legacy verb. Under (a) its sentence "an attestation with no hash name reads as `fnv1a-32`, the default in force
  before the field existed" would have to be pinned as a literal, as D296.3 pins `V2`, because "the default"
  would move. Under (b) its "no composite name" would survive while the hash name moved onto the stream.
- **D296.5** (no byte seam yet): unaffected. `HashFn` stays a text seam under every option here.

**Whether a hash name belongs beside the encoding name on a stream config: no.** `StreamConfig` holds the
encoding's rules: the payload, the quoting, the genesis and the actor's spelling. The hash is the `Stream`'s other
field, and a hash name on the config is option (b) under another title, with its cost. A hash name belongs on
the one kind of record a party reads without otherwise knowing the hash, the attestation, where D296.4 already
put it. The content pack and the keyed journals carry none, as D296.4 rules, because their reader fixes the hash.

## Recommendation

**The chain hash: (c), with the cycle complement.** The default stays FNV-1a. The tamper-evident paths, an
attestation of a head and a descriptor's seal, refuse to mint under `fnv1a-32` and read an `fnv1a-32` record only
through a verb that names the legacy hash. Separately, a DAG whose nodes do not all drain is a break under every
hash. The reasons, in order:

1. The measurement puts the loss exactly where a value is pinned against a forger (cases 2 and 4) and in a cycle
   (case 3). Where nothing is pinned, a forger rewrites the whole chain under SHA-256 as cheaply as under FNV-1a,
   so a stronger default there buys nothing and costs every persisted store.
2. (c) moves no persisted byte in any store found: every attestation, seal and ledger writer found already runs under
   SHA-256. (a) refuses or silently forks every store the default wrote (the table above) for a gain only those
   writers need, and they have it. (b) needs a hash name on every `Stream`, which Core cannot infer from a function
   and which a host's own digest does not have.
3. (c) rides fuaran-core#765, which already makes the attestation record breaking and gives it the `ChainHash`
   name: the refusal is one more rule on a record not yet minted, so no record is ever written under a named
   `fnv1a-32`. (d) leaves a signature over a forgeable head mintable with nothing to say so.
4. The cycle check reads no hash, so it closes case 3 for a host's own `HashFn` as well, which no choice of
   default can.

**The invocation key: (K2).** The keys keep their bytes (D296.2, D300.4), and the keyed journal binds the
invocation's identity in its attempt record, so a replay never answers one invocation with another's capture.
The key is a lookup key at every reader and a security boundary at none: the grant is the boundary and reads the
pre-image (Phase 638). K1 moves every journalled key and every corpus key to close a defect K2 closes without
moving any; K3 leaves a measured wrong answer in place, which this repository's debt posture does not admit.

**Neither choice is balanced on the measurement.** On the chain, (c) and (d) move the same persisted bytes (none),
and (c) closes a measured forgery; on the key, K2 moves fewer persisted bytes than K1 and closes what K3 leaves.

**What fuaran-core#781's hardware SHA-256 should assume.** No default swap follows: `OpStream.defaultHash` stays
FNV-1a, so the hot SHA-256 callers are the ones that chose it (`OpStream.sha256Hash` chains, the `Tree` digests,
`ContentAddress`), not every chain. The accelerated path must stay value-identical to the pure one on every
SHA-256 vector, including the U+FFFD replacement a lone surrogate gets (`OpStream.sha256Hash`'s documented
behaviour), and the pure path stays for Fable. If K2's identity is a SHA-256 digest, each captured dispatch hashes
once more, a caller #781 can measure.

## The build that follows

Candidates, none filed or started here. All of them sit on this library's side; no consumer has to change,
because no attestation or seal writer found runs under the default and K2 moves no key.

1. **The tamper-evident paths refuse `fnv1a-32`** (absorbed by fuaran-core#765 before it starts, or its
   successor): minting an attestation or a sealed descriptor under `fnv1a-32` refused by name; a legacy verb
   that reads an `fnv1a-32` or unnamed record and says so in its name; 765's vectors gain both;
   `STABILITY.md`'s "Hash-chain integrity posture" says which paths require a cryptographic digest and quotes the
   cases measured here. Breaking, on 765's slot. Built as D326 (fuaran-core#765): the names are a record around the
   attestation, and a named verification recomputes the signed tip under them.
2. **A cycle is a DAG break**: `DagBreakReason` gains the case, `Dag.firstBreak` names the earliest undrained
   node, `fromJsonlVerified` refuses a cyclic store, `dagBreakReasonLaws` and the roster follow, the Rust spine's
   `dag.rs` twin follows in the same phase (as fuaran-core#779 carried its), and `proofs/Chain.fst`'s sentence that
   a cycle "needs a collision" is stated as what it is, a consequence of `hash_injective`. Breaking. Built as D324
   (fuaran-core#824), which found that last clause wrong: a self-parented node is a fixed point, not a collision, and
   an injective hash can have one.
3. **The keyed journal binds the invocation** (K2): the attempt record's identity, the replay refusal, the seam
   verbs that pass the identity, and a keyed-capture vector for the refusal; the positional journal's guidance
   says to thread `invocationPreimage`, not the key, as `eff`. Breaking. Built as D325 (fuaran-core#825): the
   identity is the SHA-256 digest, carried in the attempt's value, and a paged read binds its page as well.

## Found while checking, outside this design

- `proofs/Chain.fst`'s header says a DAG whose ids all recompute cannot carry a cycle. That holds under the
  `hash_injective` premise the file states and is measured false under the default (case 3). Candidate 2 above.
  Corrected by D324.6: it does not hold under that premise either.
- `PipelineSeamLaws` holds a pipeline's node keys distinct by sampling a domain's generator, so "the per-node
  capture journal cannot hand one node another's recorded value". Nothing refuses a colliding pair at run time.
  Candidate 3 above closes the journal half for the keyed journal. A pipeline's nodes are captured in the positional
  one under `nodeInvocationKey`, which has no unhashed form yet to thread instead (D325.8).
- `STABILITY.md` lists what `verifyChain` / `verifyDag` detect (reordering, a dropped link, a bit flip) and says
  nothing about a cycle. Candidate 1's posture text is where that sentence is corrected. Corrected by D324, with the
  check itself.
