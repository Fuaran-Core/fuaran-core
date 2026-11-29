# DRAFT decision record — the canonical form becomes RFC 8785

**This is a draft, not a ruling.** It is not in [`DECISIONS.md`](../../DECISIONS.md), it holds no
number, and nothing in the tree implements it. It is written in the form an entry takes so that, if it
is ruled, it can land with the phase that carries it. The next free number at the commit it was drafted
against (`2e12214`, 2026-11-28) is D294; the number is the phase's to hold. Section "Open, for the
ruling" lists what the drafter could not settle. Everything under "The premises" was checked against
this tree or against the RFC text unless it says otherwise.

---

## <date> — D<n>: the canonical form is RFC 8785's: five control characters take their short escape and a float takes the ECMAScript layout; the change ships as new named renderings and a `v3` profile, and nothing an existing name writes moves (amends D76, D90 and D120)

**Status:** Live

**Proposed for Phase <n>. `Fuaran.Core.Text`, `Fuaran.Core.Wire`, `Fuaran.Core.OpStream`,
`Fuaran.Core.OpStream.Dag`, the conformance kit and `proofs/WireCanon.fst`; the wire bytes move
(STABILITY.md, "A change to rendered bytes names the content-addressed consumers it moves"), so the
change is BREAKING and ships as a new profile case.**

*The finding.* The cross-host canonical form (`Rendering.CrossHost`, WIRE_FORMAT section 2) agrees with
the JSON Canonicalization Scheme (RFC 8785) on encoding, whitespace, member order and integers, and
differs from it on two rules. No entry of this file weighs either difference against the RFC: a search
of this repository and of the three program repositories for `RFC 8785` and `JCS` finds nothing but the
appendix that reported the difference. D76 chose the escape to make three dialects inside the spine one,
and took the hosts' spelling; the float layout is .NET's round-trip text (`FloatLayout.fs`), ported from
the UI host. So the canonical form is a published standard's in all but two rules, and the two were
never decided. A reader who knows the standard reads that as an oversight, and has no entry to be
shown otherwise.

The difference is narrow enough to hide, which is the part that costs. Measured against the program
wire specification's corpus, an RFC 8785 serializer reproduces 65 of its 67 round-trip vectors byte for
byte; the two it misses are the client-effect family's declaration-ordered documents. An implementer
who assumes the standard therefore passes that corpus and breaks on the first string that holds a line
feed.

*The premises, each with its verdict.*

1. *Encoding, whitespace, member order and array order already coincide.* HELD. RFC 8785 sections
   3.2.1, 3.2.3 and 3.2.4: no whitespace between tokens, members sorted recursively by UTF-16 code
   unit, arrays kept, UTF-8 out. `Rendering.CrossHost` is `MemberOrder.Sorted` and no rendering writes
   whitespace.
2. *The escape differs in exactly five characters.* HELD. RFC 8785 section 3.2.2.2 writes U+0008,
   U+0009, U+000A, U+000C and U+000D as `\b`, `\t`, `\n`, `\f` and `\r`, and every other control
   character as lower-case `\u00xx`. Against `conformance/escape/string-escape.json`, 27 of the 32
   control characters are spelled alike and those five are not. Neither form escapes `/` or anything
   above the control range.
3. *The float differs in layout and never in digits.* HELD on the vectors, and SHARPENED. Of the 163
   vectors of `conformance/premises/float-digits.json`, 61 are byte-identical under ECMAScript's
   layout (both zeros, and every magnitude from 1e-4 up to 1e17), 84 differ only in the exponent's
   spelling (`1E+21` here, `1e+21` there), and 18 differ in form, where the RFC writes fixed point
   and this layout an exponent (`0.00001` against `1E-05`). The RFC's window is 1e-6 up to 1e21; this
   layout's is 1e-4 up to 1e17. The sharpening: where two shortest digit strings read back to one
   double, RFC 8785 fixes the choice (section 3.2.2.3, ECMA-262's "Note 2": the closer, then the even
   one), and `host-float-digits` states only "shortest". Whether the reference always makes the
   RFC's choice is NOT CHECKED here; no vector of the family is such a double.
4. *Negative zero.* HELD for the cross-host form, REFUTED for the store renderings.
   `FloatRule.Canonical` writes `-0` as `0`, as the RFC does. `FloatRule.RoundTrip`, which `V1` and
   `V2` write, keeps the sign, and the RFC does not.
5. *A non-finite float.* HELD, as a matter of where the rule sits. The RFC refuses NaN and Infinity.
   `FloatRule.Canonical` writes WIRE_FORMAT section 7's quoted token, which is a JSON string by the
   time anything is serialized, so the two do not meet. Read from the doc comment in
   `EncodingProfile.fs`, not from section 7, which is not in this repository.
6. *The reader already reads what the RFC writes.* HELD for strings, REFUTED for numbers.
   `JsonSyntax.readString` reads the eight short escapes (D199.2), and the number grammar reads an
   exponent in either case. But D90 admits an integer token past 2^53 only when it is
   `FloatLayout.finite` of the double it reads as, and that layout leaves fixed point at 1e17. The
   RFC writes 1e17 as `100000000000000000`, which the reader refuses today.
7. *Every byte rule is a name, and a new rule is a new name.* HELD. `EncodingProfile.fs`: "a new byte
   rule is a NEW NAME, never an edit to one of these". STABILITY.md requires a change to rendered
   bytes to ship as a new `EncodingProfile` case with `current` moved to it.
8. *A store can cross.* HELD. `OpStream.rehash` re-links a linear chain between two streams,
   `Dag.rehash` and `Dag.rehashLanes` re-mint a DAG and answer the old-to-new id map, and
   `EffectCapture.rehashCaptures` carries a capture chain; each verifies its source first (D120, over two
   streams since Phase 516). A store holding none of the moved bytes has the same payloads under both
   configs, as `StreamConfig.legacyEscape`'s own comment records for the last crossing.
9. *The escape has one home.* HELD. Since D199 `JsonString` in `Fuaran.Core.Text` is the one escape,
   with `quoteLegacy` as `V1`'s frozen copy; D76's "one rule, three value-identical copies" no longer
   describes the tree.
10. *One host already holds the RFC's float layout.* HELD. Under Fable, `FloatLayout.reLay` takes
    JavaScript's `toString()` text, which is the RFC's layout, and re-lays it into .NET's. Under this
    ruling that host writes its native text and the .NET host re-lays.
11. *The hosts spell the control range as D76 found them spelling it.* NOT CHECKED. D76 records the UI
    host, its actor mirror and the TypeScript twin writing all thirty-two as `\u00xx`. Those sources
    are not in this repository.

*The ruling.*

**D<n>.1 — the cross-host canonical form is RFC 8785's.** A new `StringEscape` case writes the five
short forms and every other control character as lower-case `\u00xx`. A new `FloatRule` case writes a
finite double by ECMA-262's `Number::toString`: the shortest digits that read back, fixed point from
1e-6 up to 1e21, otherwise a lower-case `e`, a sign and no padding, and `-0` as `0`; its non-finite
arm is `FloatRule.Canonical`'s, unchanged. A new named `Rendering` pairs them with
`MemberOrder.Sorted`, and it is the form a `$type`-discriminated wire value, the IDL artifact and the
cross-host corpus are written in from this release. `Rendering.CrossHost` is not edited: it stays the
name of the bytes `0.30.0` through this release wrote, and `Canonical.isCanonical` keeps recognising
them under that name. `Rendering.Declared` gains a sibling in the same way. The names are the phase's.

What this claims, exactly: a value this rendering writes is that value's RFC 8785 canonical form. It
does not claim the converse for every JSON text. A wire that forbids `null`, bounds a document or
refuses an undeclared member keeps doing so above this layer, and RFC 8785 says nothing of any of it.

**D<n>.2 — the store renderings follow, as `v3`.** `EncodingProfile.V3` is `V2` with the new escape and
the new float layout, and `EncodingProfile.current` moves to it; `Json.render` writes it. It keeps
`MemberOrder.Authored`, and it keeps `RoundTrip`'s two value rules, the sign of a negative zero and
the bare non-finite token, because a store's rendering has to read back to the value that was
written. So `v3` takes RFC 8785's spelling of a string and of a finite non-zero float and is not
itself an RFC 8785 form; only D<n>.1's rendering is. `V1` and `V2` render what they render today.

*Changing the cross-host form alone was open, and is declined.* A chain hashes an author-ordered
rendering, which no sorting standard describes, so the stores could have stayed on `V2` and no store
would ever cross. But the spine would then hold two escapes for good, one for the wire and one for
the stores, and D76 exists because two escapes inside one package gave one actor three hashes while
every suite stayed green. One rule is worth the crossing.

**D<n>.3 — the reader's window widens with the layout (amends D90).** An integer token past 2^53 is
read exactly when it is the fixed-point layout, under D<n>.1's float rule, of the double it reads as.
Every token D90 admits is still admitted, since the two layouts write the same digits wherever both
are fixed point; the tokens added are those of magnitude 1e17 up to 1e21. D90's cost is this entry's
too, and larger by that window: an identifier written as a bare number whose digits happen to be a
canonical layout is read as a float. An identifier in that range travels as a string.

**D<n>.4 — the paths the bytes move through, and the route across each.** STABILITY.md asks for this
list by name. It was traced from the sinks, not from the writers: every call of `Hash.fnv1a`, of the
SHA-256 entry points, of a `Digest` constructor, of `ContentAddress` and of a `HashFn` under `src/`,
the conformance kit apart, each followed back to whatever spells its input. Every key that is not a
chain hash builds its pre-image through `Hash.canonicalFields`, whose doc comment is the roster and
which the `Hash.Roster` family holds to the tree both ways; that field encoding terminates on U+0001
and escapes with U+0010, is not a JSON escape, and does not move.

What decides a path's fate is which rule its call site NAMES, so the paths are sorted by that.

*(a) The rule is the caller's. Nothing moves until the caller names `v3`, and a route exists.*

| Path | Hashes | Route |
|---|---|---|
| the linear chain | the `{seq,actor,op}` payload under the stream's config, and the op encoder's text | `OpStream.rehash` from a stream over `V2`'s config to one over `v3`'s |
| a DAG node id (`Dag.nodeId`, `Dag.firstBreak`) | the actor as the stream's config spells it, and the op encoder's text | `Dag.rehash` / `Dag.rehashLanes`; the answer's `Ids` re-keys heads, checkpoints and attestations |
| the capture chain | the effect and determinism tags, quoted by the config's `Quote`; the value is the caller's encoder text, embedded as it stands | `EffectCapture.rehashCaptures` |
| the keyed capture chain | the key, determinism and phase tags, quoted the same way; the value likewise | none today: `KeyedCapture` has no `rehash`, and its `ChainShape` (`keyedShape`) is private, so a consumer cannot hand it to `ChainShape.rehash` either. The phase adds the verb |
| a content address | a value's text under the profile the caller names | none needed: a store that keeps naming `v2` keeps its digests |

*(b) The site names the LIVE rule. It moves the moment the live rule does, the caller is not asked,
and there is no route.* These are the finding of the trace. Each calls `Json.render`,
`JsonString.quote`, `Actor.encode` or `StreamConfig.canonical` directly, so for none of them can a
change "ship as a new profile case": there is no case to name.

| Path | Hashes | Moves when | Held by |
|---|---|---|---|
| `ContentPack.signatureFingerprint` | `Function.toSchema sg \|> Json.render`, under FNV-1a | a string in the signature's schema (its name, a hole's address or name, an enum's case) holds one of the five characters, or a number hole's bound lies outside the shared window | a pack's `BaseSignatureVersion`; loading recomputes it and refuses a mismatch, so such a pack stops loading |
| `AttestationDescriptor.encode`, sealed by `AttestationDescriptor.seal` | the claim, every string through `JsonString.quote` and the party through `Actor.encode` | the stream id, the party, the algorithm, `signedAt`, the key id or a claim id holds one | the descriptor's seal |
| `attestationSubject` | `hashFn head ("attest\|" + Actor.encode party)`, which is what a party SIGNS | the party's actor holds one | a signature made by someone else's key. D120 notes it "was born after `0.33.0`" and has no `V1` history, which is why it takes no config |
| `Dag.firstBreakFrom` | a node id recomputed with `Actor.encode`, not the stream's spelling | an actor holds one | every node id of a DAG that begins at a checkpoint: it verifies under the live spelling only |
| `KeyedRegistry` and `QueryRegistry` | a keyed capture under `StreamConfig.canonical`, passed by name | a capability or query id, which is the key's prefix, holds one | the journal's chain |
| a slot-tree argument's spelling | `Function.readArgument` spells the object with `Json.render`, and `Space.canonical` hands a slot tree's spelling on as it stands, into `Capability.invocationKey` | the tree holds one of the five characters or a float outside the window | a capture journal's key, and a grant |

`Dag.verifyCheckpoint` also names `StreamConfig.canonical`, and is inert: it walks an empty tail, so
the config spells nothing there. Three more sites write live text that nothing in Core hashes
(`Jsonl`'s record lines, `Dag.toJsonl`'s node line and `AiSurface.catalogueJson`); a reader takes
either spelling, and only a byte comparison of stored text would see them move.

*(c) The site names `Rendering.CrossHost` or `FloatLayout.canonical` inside a key's pre-image. It does
not move unless this phase edits it, and each is a choice between a key that stays put under the old
name for good and a key that moves.*

| Path | Moved bytes reach it through | Held by |
|---|---|---|
| `Capability.invocationKey`, `Capability.invocationPreimage` | `Space.canonical`: a number hole's `FloatLayout.canonical`, and a document hole's `Canonical.tryWrite Rendering.CrossHost`. A string or enum hole's value is its own text and does not move | a capture journal keyed on the first; a `Grant`, which is an approval, bound to the second |
| `Query.invocationKey`, `invocationKeyPage`, `invocationPreimage` | a float cell's `FloatLayout.canonical`, and a `Where` or `OrderBy` written as `Rendering.CrossHost` text | the same two |
| `Cell.token` | a float cell's `FloatLayout.canonical` | `ColumnValidator.ruleId "inRange"`, whose id carries both bounds; `keyText`, which lives for one validation; and the compute layer's `Distinct` and `GroupBy`, which are not in this repository and are not traced |
| `CapabilityPipeline.nodeInvocationKey` | nothing of its own: a literal is keyed as it was handed in | a pipeline's capture journal |

*(d) The text is a domain witness's, so Core cannot see whether it moves.* `Tree.encodeHash`,
`Tree.encodePreimage`, `Tree.ownDigest`, `Tree.frameDigest` and `Tree.digests`;
`Projection.digestOf` and `snapshotDigestOf`; the `stateEncode` a snapshot or a DAG checkpoint is
sealed over; a stream witness's `Encode`. Each moves exactly when the domain's encoder renders
through `Json.render`, in which case it moves with `current` and is a (b) path in the domain's own
repository. The chain and the DAG have their route, since a rehash reads each side's `Encode`. A
sealed state has none and is sealed again. `Function.memoKey` is of this kind and lives for one
process.

*(e) Not reached.* `Tree.contentHash` (kind tags and child counts); `Validator.canonicalCodes` and
`Validator.encodeVerdict` (codes, ids and tags as given); `Schema.fingerprint` and its metadata
pre-image (names, type tags, a unit's text, labels as given); `ColumnValidator.ruleId` for `notNull`,
`ofType` and `unique`.

*The forty-nine writers.* Forty-nine source files under `src/` write `Rendering.CrossHost` or
`Rendering.Declared` text: the IDL's encoders, artifact and code generators, the capability,
pipeline, query and column codecs and their seam codecs, and the kit. Two of them put that text into
a pre-image, `Query.fs` and `Space.fs`, and those are the first two rows of (c). The other
forty-seven write wire text that nothing in Core hashes, so what is hashed over it is a consumer's
to trace.

*(f) Downstream: the program packages.* Traced the same way in `fuaran-program-dotnet` and
`fuaran-program-rs`, at the commits beside this one. The .NET packages never call `Json.render`,
`JsonString` or a `StreamConfig`; every document they write goes through one function,
`ProgramWire.render`, which is `Canonical.write Rendering.CrossHost`. So none of their paths is a (b)
path, and the three kinds below are (c), (d) and one this repository does not have. The Rust crate
is noted after them: its renderer takes no rendering at all.

| Path | Hashes | Kind | Held by, and what a move does |
|---|---|---|---|
| `HandlerWire.contentAddress` | SHA-256 of the handler document as `ProgramWire.render` writes it | (c) | a signed envelope over a handler registration (`SignedEnvelope.signAddressed`); the signature stops verifying and the signer signs again |
| `Finding.subject` | SHA-256 of a finding's rendered document, its message included | (c) | a durable journal entry's subject. A resumed run compares the recorded subject with the recomputed one (`Durable.fs`, the divergence check) and refuses the run where they differ. A finding's message is prose and may well hold a line feed |
| `SignedEnvelope.treeHash` | SHA-256 of `state.Canonical root`, the domain witness's encoder | (d) | the signature. `verify` recomputes the hash and the pre-image and checks the signature over those, so once a domain's encoder moves, every envelope over an affected tree answers `BadSignature`. The record's `version` is the envelope format's; nothing in it names the rendering the tree was hashed under, so a verifier cannot tell an old envelope from a forged one |
| `Durable.opSubject` | SHA-256 of `state.Stream.Encode op` | (d) | a journal entry's subject, as for a finding: a run journaled before the encoder moves and resumed after is refused at that step |
| `DerivedView.ofContent`'s key | SHA-256 of the caller's `canonical input` | (d) | a derivation's journal subject (`<view>@<key>`), compared the same way |
| `Demanded.encode` and `SignedEnvelope.preimage` | nothing is hashed; this is the text a sink SIGNS | its own rule | see below |

*The demanded document is in a dialect of its own, and does not move with Core's.* It is built by
string concatenation in declaration order, writes `null` for an absent server tier, and escapes
through a private `Demanded.esc`: short forms for line feed, carriage return and tab, `\u00xx` for
every other control character. That is `V1`'s spelling, not `Rendering.CrossHost`'s and not
RFC 8785's (which also shortens U+0008 and U+000C). Every number it writes is an `int`, so no float
layout reaches it. The Rust crate's `envelope::esc` is a copy held to it byte for byte. Being a
private copy it moves only if someone edits it, and the signed pre-image moves with it.

*One path decides on bytes without hashing them.* The argument policy's `Ceiling` clause measures
`UTF8.GetByteCount (ProgramWire.render value)`, and each op's encoded text (`ServerEffect.payloadBytes`;
`policy::payload_bytes` in Rust, over `render_canonical`). A line feed is six bytes as `\u000a` and
two as `\n`, so under D<n>.1 the same payload measures smaller and a declared ceiling admits more
than it did. The ceiling travels in the signed demanded document, so a deployer reading "at most
64 KB" is reading a number whose unit has changed.

*Not reached.* The durable tier's decode memo (SHA-256 of the raw content a read answered, one
process long); `ContentDigest.ofBytes` / `ofText` (the bytes an effect wrote, as given);
`Journal`'s file names (SHA-256 of the run id); a `LogicTreeRef`'s `hash`, which these packages carry
and validate but do not compute. Journal and control entries are written by `ProgramWire.render` and
read back by `Json.parse`, as values, so a stored line in the old spelling still reads.

*The Rust crate, and what was not read.* Its hashed paths are `envelope::tree_hash` (the witness's
`canonical`, kind (d)) and the signed pre-image above. `profile::is_canonical`, the `canonical-bytes`
recogniser, compares a document against `escape_string` and `format_number` byte by byte, so a
device accepts exactly one form; its `Rendering` has an order axis and no escape or float axis. All
three of those functions, and `render_canonical`, are `fuaran-core-rs`'s, which is not checked out
beside this tree and was not read.

**So `current` does not move until every (b) path names its rule.** Each takes a config, a profile
or a rendering as the chain does, defaulting to what it writes today, and each gains its route or
says plainly that it has none. That work is owed whatever is ruled here: a (b) path breaks at the
next change to rendered bytes of any kind, and STABILITY.md's rule cannot be met for it as the tree
stands. "No known store holds one" is not a bound this entry may lean on; D120 records what that
sentence cost last time.

A crossing is never forced. A store names `v2`, verifies under it and stays there for as long as its
owner likes; `StoredIdentity` is the family it runs on its own data to learn, at the raise, whether a
single id would move.

**D<n>.5 — what a rehash cannot carry.** A signature or an attestation made over the old bytes by
someone else's key is not re-minted by any verb here; its signer signs again. For it to keep verifying
in the meantime, the record has to name the rendering its bytes were written under, and a reader that
meets one it does not know refuses it. Neither signed record traced in D<n>.4 does that today:
`attestationSubject` names nothing, and the program packages' signed envelope names the version of
its own format and not the rendering of the tree it hashes. An id that has left the store, in a log or in another system, moves
only where the id map is applied to it. Neither is residue of this change: each is a property of
hashing rendered bytes, met here for the second time.

**D<n>.6 — the corpus takes the RFC's own vectors.** `conformance/escape/` and
`conformance/encoding/` gain a column for each new rendering beside the existing ones, which do not
move. `host-float-digits` states the new layout and keeps the old one's vectors under the old
rendering's name. Two families are added from the RFC's text, so that the claim in D<n>.1 is held by
bytes the RFC wrote and not by this repository's reading of it: the number samples of its Appendix B,
and the sorting sample and the worked example of its section 3.2.3 and 3.2.4. The premise's digit
generator is unchanged: `proofs/WireCanon.fst`'s `float_round_trips` asks for the shortest digits
that read back, and both layouts are laid out from those. Premise 3's open question is settled here,
by a vector that is such a double (Appendix B carries one, `1424953923781206.2`).

**D<n>.7 — this entry does not move the specification the encoder is held to.** D90 declined to
change the float layout because WIRE_FORMAT section 2 rule 5 mandates it and every conformant host
emits it. That reasoning stands. So this ruling takes effect only with a change-set to the tree wire
specification's section 2 that states the same two rules, and the program wire specification follows
that one (its rules 7 and 8, and its appendix on RFC 8785, which then shrinks to a citation). Until
all three agree, Core's `current` does not move. The order is the specifications', then the reference,
then the hosts.

*What it costs, said plainly.* Line feed, carriage return and tab cross back. D76 moved them from the
short escapes to `\u00xx` at `0.33.0`, D120 built the profile and the rehash so that stores could
follow, and this entry moves the same three characters the other way with two more beside them. A
store that crossed to `v2` and holds one of them crosses again or stays. Every host rewrites its
escaper and its float re-lay; the host that held the layout natively changes places with the one that
did not. A device that recognises only canonical bytes accepts one form at a time, so it and whatever
writes to it change together. And for as long as any store stays on `v2`, two escapes are live in the
tree, each under its own name and its own column, which is the condition D76 found unguarded and
D120's vectors now guard.

*What it buys.* The canonical form becomes a citation and two restrictions in place of a restated
rule set. An implementer on any runtime with an RFC 8785 library has an encoder and a number
serializer that are already tested against the RFC's vectors. A reviewer's first question about the
form has a one-line answer. And the near-miss goes: there is no longer a second form that agrees with
this one on every document a first test is likely to try.

*Declined.*

- *Keep both rules and record a reason.* The reasons found were that one rule for the whole control
  range is simpler to recognise in a forward pass, and that the RFC's wider fixed-point window puts
  more integer-looking tokens past 2^53 in front of the reader. Both are true and neither was why the
  rules are what they are. Recording them now would be a rationale written after the fact for a
  difference that had none.
- *Keep both rules and only document the difference.* The cheapest course, and the right one if the
  ruling goes against this entry. It leaves the form different, documented and unexplained.
- *Move one rule and not the other.* The escape is the one that bites, since a float outside the
  shared window is rare on these wires. But a form that is the RFC's except for its floats is still
  not the RFC's, the citation is still unavailable, and the stores would cross once now and again
  later.

*What this does not decide.* When, relative to `1.0`: only that it is cheaper before than after. The
client-effect family's own envelope in the program wire specification, which matches neither form and
is that specification's exception to keep or retire. Whether any store must cross: none must.

### Open, for the ruling

1. **Is it adopted at all?** The entry above is written as if it were. The alternative that stands on
   its own is the second one under "Declined".
2. **Does `v3` exist (D<n>.2)?** Declining it removes every store crossing and leaves two escapes in
   the spine permanently.
3. **Does `v3` keep the sign of negative zero?** The draft says yes, for read-back fidelity, at the
   price that `v3` is not an RFC 8785 form.
4. **What happens to the names `StreamConfig.canonical` and `OpStream.canonical`?** At `0.33.0` they
   moved with `current`. They could move again, or give way to versioned names so that "canonical"
   never again changes what it writes.
5. **Premise 3's tie-break and premise 11's host spellings** are unchecked. D<n>.4's paths are traced
   in this repository and in the two program repositories; the compute layer's keys and the Rust Core
   crate's renderer are not.
6. **For each (c) path of D<n>.4, does the key move or keep the old name?** A grant is an approval; a
   key that moves asks for it again.
7. **Does a `Ceiling` keep its meaning?** Under D<n>.1 the same payload measures fewer bytes. Either
   the clause is restated over something a spelling cannot change, or every declared ceiling is
   re-read when the rendering moves.
8. **Who else holds bytes?** The downstream stores D120 found were found by counter-example. The same
   census is owed here before `current` moves.

### How the measurements were made

- The RFC text is `https://www.rfc-editor.org/rfc/rfc8785.txt` (June 2020, Informational, Independent
  Submission).
- Escapes: each `U+00xx` line of `conformance/escape/string-escape.json` compared with
  `JSON.stringify` of the same character under Node 22.
- Floats: each vector of `conformance/premises/float-digits.json` read from its `bits` and compared
  with `String(x)`, with `-0` written as `0`.
- The program corpus: every `round-trip` vector of the program wire specification's
  `wire-fixtures/manifest.json` parsed and re-serialized by the `canonicalize` package (5.1.0) and,
  separately, by a ten-line serializer written from the RFC; the two agreed on all 67.
