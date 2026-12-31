# What a hashed path names

**Status.** A design, written for fuaran-core#759. It records what the tree holds and answers five questions
with options and a recommendation each. **Ruled 2026-12-01 as
[D296](../DECISIONS.md)**: questions 1, 3 and 5 as recommended. Question 2 is ruled as option C, built now rather
than by the first record that needs it. Question 4 is ruled as option C now: the attestation names its chain hash
in a new `ChainHash` vocabulary beside `HashFn`, not in `DigestAlgorithm`. Where this document and D296 differ,
D296 governs. Nothing here changes code, and no phase that follows from it moves a byte: the encoding-profile
vectors stay byte-identical throughout.

Checked against the tree at `e7d6a7d1` (the `0.47.0` draft slot, cut from `v0.46.0`). Every site below is cited
as `src/<path>.fs` and the symbol; a line number is a reading aid and goes stale.

**Built since.** Phase 760 ([D299](../DECISIONS.md)) and Phase 762 ([D300](../DECISIONS.md)) have given each
path in [the live-rule table](#paths-that-name-the-live-rule) the rule it hashes under; the column "Built" there
names the entry each now has. Phase 764 ([D323](../DECISIONS.md)) has built the map from a name to the op stream's
config, `StreamConfig.ofProfile`, fixed the two canonical names, and named the cross-host and declared renderings
(`Rendering.name`, `tryParse`); where the text below says these are missing or written twice, it describes
`e7d6a7d1`. Phase 765 ([D326](../DECISIONS.md)) has built the attestation that names its encoding and its chain
hash. Phase 761 ([D330](../DECISIONS.md)) has built the keyed rehash, `KeyedCapture.rehash`.

## The question

A hashed path is any function whose output is a hash, or is folded into one, over text this repository renders:
a chain record's hash, a DAG node id, a capture's hash, a seal, an attestation's subject, a fingerprint, an
invocation key. Some of these paths are told which rule renders their text. Others name the live rule
(`Json.render`, `JsonString.quote`, `Actor.encode`, `StreamConfig.canonical`) directly. A path of the second
kind moves when the live rule moves, and nothing carries what it holds across the move.

The remedy, adopted for this work, is that each such path takes the rule it hashes under, with its existing
entry delegating to today's bytes. Before the first path changes, one thing has to be settled: **what the path
takes**. Two facts make that more than a choice of parameter.

1. `Rendering` is a record of three JSON-text axes (escape, member order, float rule), and `StreamConfig` is a
   text pre-image builder. A parameter of either type fits every JSON rule and no other encoding. A content
   identity over a deterministic binary encoding of the value is being measured by a spike (fuaran-core#766). If
   it is adopted, the seam should not have to be widened a second time.
2. Every identity seam is typed as text today (see [the seams](#the-seams-are-typed-as-text)). What is named
   now, and what is left for later, has to be said.

Three rules were adopted with this work and are taken as given here:

- **Every live-rule path takes a named encoding**, defaulting to the bytes it writes today, and the keyed
  capture chain gains a rehash. No byte moves.
- **A record signed or sealed over an encoding names it.** A reader that meets a name it does not know refuses
  the record, and a record with no name is read as the encoding in force when the field was introduced.
- **`StreamConfig.canonical` and `OpStream.canonical` never move again.** They are the names of `v2`'s bytes,
  and a later rule gets a versioned constructor.

## Inventory

### The names a store can declare

| Name | Declared by | What it names |
|---|---|---|
| `v1` | `EncodingProfile.name` / `tryParse` (`src/Fuaran.Core.Text/EncodingProfile.fs`) | The rendering of `0.30.0` through `0.32.0`: line feed, carriage return and tab spelled as the short escapes. Frozen. |
| `v2` | the same | The rendering since `0.33.0`: every control character spelled `\u00xx`. `EncodingProfile.current` is `V2`. |

These two strings are the whole vocabulary a record or a store can carry today. They already travel across
hosts: the `identity` family's line table carries a profile column (`conformance/identity/identity.json`), and
the encoding-profile vectors carry one column per profile (`conformance/encoding/encoding-profiles.json`).

What has no name a record can carry:

- **`Rendering.CrossHost` and `Rendering.Declared`** (`src/Fuaran.Core.Text/EncodingProfile.fs`) are named in
  code only. `Rendering` has `all` and `ofProfile` and no `name` or `tryParse`.
- **`StreamConfig.legacyActor`** (`src/Fuaran.Core.OpStream/Chain.fs`) is the config of a store written before
  the typed actor. It is a migration source, read through `Jsonl.readLegacyActor`, and needs no name.
- **A host's own `StreamConfig`** (a domain store's own payload format) is a record of functions with no name.
- **`$profile`** in a versioned envelope is not an encoding name. Since D188 `Versioning.Capability` is what it
  names, and "profile" means a byte rule.

### Where the name lives, and where its rules live

The type is already carried once. `EncodingProfile` and `Rendering` are both in `Fuaran.Core.Text`, the kernel
below `Tree`, `Wire` and `OpStream` (D199). `OpStream` lost its own profile type in Phase 516 (D188). The op
stream's two profiles are config constructors: `StreamConfig.legacyEscape` is `v1` and `StreamConfig.canonical`
is `v2`.

What is still written twice is the **map from a name to the op stream's config**. Nothing in `OpStream` maps
`EncodingProfile` to `StreamConfig`. The suite carries the map as a private two-case match
(`configOf` in `src/Fuaran.Core.Conformance/EncodingProfileVectors.fs`), and every consumer that holds a store's
declared name writes its own. `OpStream` references `Fuaran.Core.Text`, so the map can now live beside the
config. D120's "carried twice because D2 forbids once" no longer holds of anything but this map.

The value-rendering side already takes the name: `Json.renderWith`, `Codec.write` and `ContentAddress.ofValue`
each take an `EncodingProfile` and render through `Rendering.ofProfile`.

### Paths whose rule is the caller's

Each of these already has a route across a change of encoding. Nothing in this design changes them.

| Path | Site | Takes today |
|---|---|---|
| Linear chain rehash | `OpStream.rehash` (`src/Fuaran.Core.OpStream/Chain.fs`) | two `Stream`s, so two `StreamConfig`s and two witnesses |
| DAG rehash | `Dag.rehash`, `Dag.rehashLanes` (`src/Fuaran.Core.OpStream.Dag/DagOpStream.fs`) | two `Stream`s |
| Capture chain rehash | `EffectCapture.rehashCaptures` (`src/Fuaran.Core.OpStream/Capture.fs`) | two `StreamConfig`s |
| Content address | `ContentAddress.ofValue`, `ofCanonicalText` (`src/Fuaran.Core.ContentAddress/ContentAddress.fs`) | an `EncodingProfile` |
| Keyed capture chain | `KeyedCapture` (`src/Fuaran.Core.OpStream/Capture.fs`) | two `StreamConfig`s, through `KeyedCapture.rehash` (Phase 761, D330). At `e7d6a7d1` it had no rehash. |

### Paths that name the live rule

At `e7d6a7d1` each of these hashed text spelled by the live rule, had no route, and moved when the live rule
moved. "Takes today" is the type the path would take if it were given a parameter in the tree as it stood then.
"Built" names the entry that now takes it; each entry that names none delegates to the bytes it wrote before.

| Path | Site | Hashes | Held by | Takes today | Built |
|---|---|---|---|---|---|
| Signature fingerprint | `ContentPack.signatureFingerprint` (`src/Fuaran.Core.Function/ContentPack.fs`) | `Function.toSchema sg \|> Json.render \|> Hash.fnv1a` | a pack's `BaseSignatureVersion`; loading refuses a mismatch | `EncodingProfile`, rendering through `Json.renderWith` | Phase 762, D300.1–2: `ContentPack.signatureFingerprintIn`, and `packIn`, which records the name in `BaseSignatureVersion` |
| Attestation descriptor | `AttestationDescriptor.encode`, sealed by `AttestationDescriptor.seal` (`src/Fuaran.Core.OpStream/Capture.fs`) | every string through `JsonString.quote`, the party through `Actor.encode` | the descriptor's seal | `StreamConfig` (its `Quote` and `StreamConfig.spellActor`). `seal` already takes a `Stream`, so its config is in hand. | Phase 760, D299.1–2: `AttestationDescriptor.encodeIn`; `seal` spells under its stream's config. Phase 765, D326.3: `seal` takes the encoding by name |
| Attestation subject | `Attestation.attestationSubject` (`src/Fuaran.Core.OpStream/Capture.fs`) | `hashFn head ("attest\|" + Actor.encode party)` | a signature made by another party's key | `StreamConfig`: `attestHeadAs` and `verifyAttestationAs` already take one, for the head | Phase 760, D299.1 and D299.3: `Attestation.attestationSubjectIn`; the party-bound verbs keep the canonical subject. Phase 765, D326.7: `attestHeadAs` signs the subject of the encoding it is given by name; `verifyAttestationAs` keeps the canonical one |
| Checkpoint-rooted DAG | `Dag.firstBreakFrom` (`src/Fuaran.Core.OpStream.Dag/DagOpStream.fs`) | each node id recomputed by the private `nodeHash`, which is `nodeHashAs Actor.encode` | every node id of a DAG that begins at a checkpoint | a `Stream`, as `Dag.firstBreak` takes one and spells through `StreamConfig.spellActor s.Config` | Phase 760, D299.1 and D299.4: `Dag.firstBreakFromIn` |
| Keyed registry journal | `KeyedRegistry` (`src/Fuaran.Core.Function/KeyedRegistry.fs`), `KeyedCapture.captureEffectKeyed StreamConfig.canonical` | a keyed capture's chain | the journal's chain | `StreamConfig`, the type `KeyedCapture` takes | Phase 762, D300.3: `Seam.dispatchCapturedIn`, `CapabilityRegistry.dispatchCapturedIn` |
| Query registry journal | `QueryRegistry` (`src/Fuaran.Core.Query/QueryRegistry.fs`), `KeyedCapture.settleEffectKeyed StreamConfig.canonical` | the same | the journal's chain | `StreamConfig` | Phase 762, D300.3: `dispatchCapturedIn`, `dispatchPageCapturedIn`, `dispatchCapturedWithIn`, `dispatchPageCapturedWithIn`, `settleCapturedIn` |
| Slot-tree argument | `Function.readArgument` (`src/Fuaran.Core.Function/Function.fs`, internal) through `argumentForm`, whose `Spell` for a slot space is `Json.render` of the object; `Space.canonical` keeps that spelling as it is | the argument's spelling, which reaches `Capability.invocationKey` and `invocationPreimage` through `CapabilityCodec` | a capture journal's key, and a grant | `EncodingProfile` | Phase 762, D300.1 and D300.4: `CapabilityCodec.decodeArgsJsonIn`, `decodeArgsIn`; the keys keep their names |

Three notes on the inventory:

- **A document argument is not a live-rule path.** `argumentForm` spells it with `Json.render` too, but
  `Space.canonical` hands it to `Space.documentOf` (`src/Fuaran.Core.Function/Space.fs`), which parses the text
  and writes it again under `Rendering.CrossHost`. The live rule's escape is undone by the parse, so the key
  depends on the cross-host form only. Only the slot space keeps the live spelling.

- **`Dag.verifyCheckpoint` also names `StreamConfig.canonical`**, but it checks a seal with an empty tail, so no
  byte is hashed under the config. It is inert today, and a phase that gives the checkpoint path an encoding
  should know that the seal itself is computed by `stateEncode` and the hash alone.
- **The persistence writers spell the actor with `Actor.encode`** (`Jsonl.tryWrite`, the DAG's node line). That
  is storage text, not a pre-image: a reader reads the actor back and recomputes the id from it. They are not
  hashed paths.

D120's second premise bears on three rows: `attestationSubject` and the keyed capture were introduced after
`0.33.0`, so they have no `v1` history. A `v1` entry for them is a capability, not a recovery route for any
store that exists.

### The seams are typed as text

- `StreamWitness.Encode : 'Op -> string` and `Decode : string -> Result<'Op, string>`
  (`src/Fuaran.Core.OpStream/Chain.fs`).
- `type HashFn = string -> string -> string` (the same file). The two shipped instances, `OpStream.defaultHash`
  (32-bit FNV-1a) and `OpStream.sha256Hash`, both hash `prev + "|" + payload`, so the join is part of the hash
  function.
- `StreamConfig.Payload : int -> Actor -> string -> string`, and a snapshot's or checkpoint's
  `stateEncode : 'State -> string`.
- A DAG node id is `hashFn (sorted parents joined by ",") (actor text + "|" + encode op)` (`nodeHashAs`).

The kernel already hashes bytes: `Hash.sha256Bytes` and `Hash.sha256HexOfBytes` (`src/Fuaran.Core.Text/Hash.fs`)
take a `byte[]`, and are Fable-clean. Nothing above them takes bytes.

## The questions

### 1. What type a hashed path takes

**Options.**

- **A. `EncodingProfile` everywhere, as a parameter of its own**, including on the chain verbs. This is the
  letter of the adopted rule. Its cost is on the chain side. Phase 516 made a stream one value (`Stream`: config,
  hash and witness), so that a chain cannot be appended under one config and verified under another. A profile
  passed beside a `Stream` is a second source for the same fact, and the two can disagree.
- **B. The rule's own types: `StreamConfig` on the chain paths and `Rendering` on the value paths.** This is the
  shape the tree already has. Neither type can be carried by a record: a `StreamConfig` is a record of functions
  with no name, and is open, since a host builds its own. A `Rendering` is three JSON-text axes, so a later
  encoding that is not JSON text cannot be one.
- **C. A new type in the kernel** (an identity-encoding union beside `EncodingProfile`). It would hold the same
  two cases under the same two names. Any closed union that gains a case is a breaking change under STABILITY.md's
  version rule, so a new type does not avoid the break a later case brings. It only adds a second type for one
  vocabulary.
- **D. The name is `EncodingProfile`, and each path takes it where it can.** A value-rendering path takes the
  name directly, as `ContentAddress.ofValue`, `Json.renderWith` and `Codec.write` already do. A chain path takes
  the rule inside the `Stream` (or the `StreamConfig`, where its verb family takes a config), and the name enters
  where the stream is built, through one new map, `StreamConfig.ofProfile : EncodingProfile -> StreamConfig`, in
  `src/Fuaran.Core.OpStream/Chain.fs`. A verb that writes or reads a record carrying the name takes the name and
  derives the config from it, so the name recorded and the rule hashed cannot disagree.

**Recommendation: D.** The name type is `EncodingProfile`: one type, carried once since D199. It is already
what a store declares and what the content address takes, and it is a closed union of names, not a record of
JSON axes, so a later encoding of any kind is a new case at the same seam. `StreamConfig.ofProfile` replaces the
private match in the vectors and every consumer's copy of it. Option D departs from the adopted rule's letter on
the chain paths only. Those paths take the rule derived from a name, not the name, because Phase 516's
one-value stream is the durable property, and option A gives it up. **This is the point the ruling most needs to
settle.** If the ruling prefers the letter, option A is buildable, and each chain verb that takes both should
refuse a profile whose config is not its stream's.

What follows for the phases that depend on this ruling, under D:

| Phase | What it takes |
|---|---|
| fuaran-core#760 | `AttestationDescriptor.encode` and `attestationSubject` take a `StreamConfig`; `seal` passes its stream's. `Dag.firstBreakFrom` gains a `Stream`-taking form, as `Dag.firstBreak` has. Built as D299: `encodeIn`, `attestationSubjectIn`, `Dag.firstBreakFromIn`. |
| fuaran-core#761 | The keyed rehash takes two `StreamConfig`s, as `EffectCapture.rehashCaptures` does. An attempt's identity is carried byte for byte (D325.7), and so is its key. Built as D330: `KeyedCapture.rehash`. |
| fuaran-core#762 | `ContentPack.signatureFingerprint` and the slot-tree spelling take an `EncodingProfile`. The two registries take the journal's `StreamConfig` from the caller. Built as D300: `signatureFingerprintIn`, `packIn`, `CapabilityCodec.decodeArgsJsonIn` and `decodeArgsIn`, and the registries' `…In` verbs. |
| fuaran-core#764 | The versioned constructor is `StreamConfig.ofProfile EncodingProfile.V2`, so no new name is minted. `StreamConfig.canonical` is defined as it and documented as fixed, `StreamConfig.legacyEscape` as `ofProfile V1`, and only `EncodingProfile.current` moves. Built as D323. |
| fuaran-core#765 | The attestation record carries `EncodingProfile.name`. Verification reads it with `EncodingProfile.tryParse`, refuses `None` by a typed refusal, and computes the subject under `StreamConfig.ofProfile`. Built as D326: the record is `NamedAttestation`, and it names its chain hash too. |

### 2. Which names are in force, and whether the cross-host forms get one

**In force:** `v1` and `v2`, and only those. A path whose rule is `StreamConfig.legacyActor` or a host's own
config is a migration source and needs no name.

`Rendering.CrossHost` and `Rendering.Declared` hash under no name a record can carry. Inside this repository no
live-rule path hashes under them. Some keys spell part of their pre-image in the cross-host form or the canonical
float layout, directly or through `Space.canonical`: `Capability.invocationKey` and `invocationPreimage`,
`Query.invocationKey`, `invocationKeyPage` and `invocationPreimage`, `Cell.token`, and
`CapabilityPipeline.nodeInvocationKey`. Each of those keys keeps the name it has. A key is an identity nobody reads back,
and a grant that moved would ask for approval again. A record that hashes a tree written in the cross-host form
is downstream, and under the adopted rule it must name that encoding.

**Options.**

- **A. Leave them unnamed.** Nothing in Core needs the name yet. The cost is that the first downstream record
  mints its own spelling, which is a second vocabulary.
- **B. Add `CrossHost` and `Declared` cases to `EncodingProfile`.** This is one vocabulary in one type, but it is
  breaking, and it makes `StreamConfig.ofProfile` partial: no chain pre-image is written in the cross-host form,
  because its envelope is the op stream's own.
- **C. Name them on the rendering side, in the same string vocabulary.** `Rendering.name : Rendering -> string
  option` and `Rendering.tryParse`, spelling `v1` and `v2` as `EncodingProfile.name` does (a law: `Rendering.name
  (Rendering.ofProfile p) = Some (EncodingProfile.name p)`), plus `cross-host` and `declared`. This is additive.
  It gives one vocabulary of strings over two kinds of holder: a store or chain names an `EncodingProfile`, and a
  rendered value names a `Rendering`.

**Recommendation: C, built by the first phase that writes such a name into a record, with the spellings
`cross-host` and `declared` reserved by this design now** so that nothing else takes them. Building it before a
record carries it would ship a parser nobody calls. Leaving the spelling open is how a second vocabulary starts.

### 3. How a stored record with no name is read

**Options.**

- **A. As the encoding in force when the record's name field was introduced**, a constant fixed per record type.
  This is the adopted rule.
- **B. As `EncodingProfile.current`.** It is wrong by construction: `current` moves, and an unnamed record would
  be re-read under every later rule.
- **C. Refused.** It breaks every record written before the field, which is all of them.

**Recommendation: A, with the default written as a literal `EncodingProfile.V2` in each reader, never as
`current`, and pinned by a vector.** For every record that this work gives a name (the attestation, the content
pack's fingerprint, the keyed journal's caller), the default is `v2`:

- For the attestation subject and the keyed capture, `v2` is exact, not a guess. They have no `v1` history (D120).
- **The content pack has `v1` history.** D120 lists `signatureFingerprint` among the paths whose bytes moved at
  `0.33.0`. A pack minted under `0.30.0` to `0.32.0` over a signature whose schema spelled a line feed, carriage
  return or tab already fails to load today. Reading an unnamed pack as `v2` keeps that behaviour unchanged.
  Such a pack can be loaded again by recording `v1` on it, which the named field makes possible for the first
  time.
- **A reader older than the field** reads a named record as an unnamed one, so it verifies a record naming `v1`
  as if it were `v2`. For a signature that fails closed, because the subject does not recompute. Each phase that
  adds a field says so in its release entry, as fuaran-core#765 already plans to.

A store's declaration is not a record in this sense. Core reads no store declaration: the caller builds the
stream from what its store declares, and a store that declares nothing is the caller's question.

### 4. Whether the name covers the hash function

**Options.**

- **A. The name covers the encoding only.** The hash is a separate axis, named where it is carried.
- **B. One name for both** (a composite such as `v2` with SHA-256). The axes vary independently. Every store
  today pairs one of two encodings with one of at least two hashes (`OpStream.defaultHash` and
  `OpStream.sha256Hash`), so composite names multiply.
- **C. The name covers the encoding, and a record that carries a hash it does not fix names the hash beside it**,
  in the vocabulary `DigestAlgorithm` already has (`src/Fuaran.Core.Text/Hash.fs`: a `Digest` prints as
  `sha256:` and its hex).

**Recommendation: A now, and C when a record needs it.** No record in this work carries a hash it does not fix.
The content address's `Digest` names its algorithm by its prefix. A chain head is checked under the hash its
stream was built with. The attestation claim's `Algorithm` member names the signature algorithm, not the chain
hash. One boundary should be stated, because it moves under a binary encoding: `HashFn` hashes
`prev + "|" + payload`, so the join is part of the hash function today. If the pre-image becomes bytes, that join
has to be defined by the encoding's pre-image rule instead, and that is where it belongs.

### 5. Whether a seam that hands bytes to a hash is added now

**Options.**

- **A. Add it now**: a byte-taking hash seam and a witness that returns a value or bytes beside the one that
  returns text.
- **B. Leave room, and add nothing**: the paths take a name (question 1), and the text seams stay as they are.
- **C. Neither**: commit to text identity for good.

**Recommendation: B.** Whether a content identity over a binary encoding is adopted depends on the spike
(fuaran-core#766) and a ruling not yet taken. A seam with no caller is ceremony. Shipping it before that ruling
also risks fixing its shape before the spike says what the shape needs (a value or bytes, and where the numeric
rule sits). The room that is left:

- A path takes a **name**, not a JSON-axes rule, so a later case of `EncodingProfile` reaches every path without
  widening a parameter type.
- The kernel already hashes bytes, Fable-clean.
- A later non-text case needs an answer at every text-only map (`Rendering.ofProfile`, `StreamConfig.ofProfile`,
  `Json.renderWith`). Each would refuse it by a typed refusal or gain a byte twin. That choice belongs to the
  phase that adds the case, which is breaking anyway, because a closed union gains a case.

What is not left room for, and is stated here so it is not mistaken for room: `StreamWitness.Encode`, `HashFn`,
`StreamConfig.Payload`, `stateEncode` and the node id's pre-image are text. An identity over bytes is a second
set of these seams and a second definition of each pre-image, added beside them, not a new value of any type
named in this design.

## Found while checking, outside this design

- Two doc comments stated the layering before D199, in `src/Fuaran.Core.Text/EncodingProfile.fs` and
  `src/Fuaran.Core.ContentAddress/ContentAddress.fs`. Both were brought up to D199 while this design was in
  review.
- `Dag.verifyCheckpoint` passes `StreamConfig.canonical` to a walk with an empty tail, as noted above. It is
  harmless, and it is a site a roster of hashed paths (fuaran-core#763) should classify as inert rather than miss.
