# Fuaran.Core — API stability

**Status:** the `0.x` line; the slot opened as `1.0.0` (Phase 386) is released as the minor `0.37.0`
(DECISIONS.md D147). The released version is single-sourced from `<Version>` in `Directory.Build.props`
(restated versions drift; the props file cannot). Through the `0.x` line a breaking move rides a
minor; from `1.0.0` it waits for the next major and the witness contracts are frozen (`OneDotZero`).

## Versioning policy

Per-release semver: `0.0.1-alpha` → `0.0.1-alpha.2` → … → `1.0.0`. Published to nuget.org
(`https://api.nuget.org/v3/index.json`, the one source the publish workflow pushes to) by the
tag workflow [`RELEASING.md`](RELEASING.md) describes (its gates, the Trusted Publishing policy, the
post-push registry probe). The publish workflow uses `--skip-duplicate`; bump `<Version>` in `Directory.Build.props` before tagging.

**Semantic versioning from `1.0.0`; obsolete forwards leave at a major, and `1.0.0` will be one (Phase
386, DECISIONS.md D133; still the `0.x` line at `0.37.0`, D147).** Through the `0.x` line a breaking
class (below) advances the MINOR and an additive one rides the standing draft slot. From `1.0.0` the
version is semver: a breaking class —
`removal`, `retype` or any `*-widening` — advances the MAJOR, an additive one the minor, and a change
that moves no public surface the patch. A member a minor retires stays as a `System.Obsolete` forward
naming its replacement, and every forward leaves at the next major: a major freezes with none
standing. The `OneDotZero` test family makes that a gate output. It reads the major of `<Version>`
and, from major 1, holds four laws — no public member of a shipped assembly carries
`System.ObsoleteAttribute`; `Conformance.unfrozenWitnesses` is empty; `Conformance.frozenWitnessFields`
is byte-equal to the list the major's `vN.0.0` tag carries (through the committed render
`tests/Fuaran.Core.Tests/frozen-witness-fields.txt`); and no `api/` baseline has moved by a breaking
class since the newest tag unless the major advanced past that tag's. At major 0 (`0.37.0` too) each
law reports itself vacuous by name; its go-red plants run at major 1 at every version (D147).

**Every version cut cites a green run of the Core Fable gate against the candidate (Phase 217,
DECISIONS.md D332).** This repository compiles its sources under Fable and never runs the result, so
before the release gesture the candidate packages are packed to a folder and `fuaran-dotnet`'s
`pwsh ./tests/core-fable/core-fable.ps1 -CoreVersion <candidate> -CoreFeed <folder>` is run against
them, and the release record names that run. It is the compile leg and the value leg at the
candidate — the value leg REQUIRED — so a value that differs under Fable is caught at the cut, before
any consumer can pin it, rather than when `fuaran-dotnet` next raises its pin. A cut whose run is red
is not released.

**What each version changed lives in the release ledger, one file per slot, and the gate refuses a
tag that has none (Phase 397, DECISIONS.md D130).** This document is the CONTRACT every version is
held to; [`docs/releases/<version>.md`](docs/releases/README.md) is the LEDGER — a file per version
slot, the released ones, the never-released ones and the standing draft alike — and
`docs/releases/README.md` is its index, RENDERED from each file's heading (Phase 503). The `Release
ledger` family parses the slot files once, reads `git tag` and holds the ledger to the releases the
repository made: every release tag has a file headed `released <date> as v<v>`, and the index is the
render of the files (`CORE_APPROVE_DOCS=ledger-index` rewrites it). Slots tagged before `0.25.0` predate the per-slot entries; their
files carry the tag, the note kept beside `<Version>` when they were cut and any section of this
document that recorded them, and say so rather than writing an entry after the fact. This document
is held to at most 1,500 lines, so a release's entry cannot drift back into it.

**A version's entries go in its ledger file.** Opening a draft slot creates `docs/releases/<v>.md`
headed `## <v> — DRAFT` and its re-rendered index in the same commit as the `<Version>` move, its stamps and
the corpus pin; the tool's `open-slot` does all of it in one act ([`RELEASING.md`](RELEASING.md), D218). Every change that rides the slot
adds its entry as a file of its own, `docs/releases/<v>/<class>/<name>.md` (`<class>` one of `breaking`, `additive` or `internal`), holding its bullet exactly as it will print, so two changes in flight never edit one file; the act that closes the slot, the release gesture below or `open-slot`'s advance, prints the entries into the slot's file, a section per class, and removes their files (DECISIONS.md D274).
A change to the contract itself — a new surface class, a new stability-critical surface, a moved posture — is edited here, and its slot's entry says so.

**"Released" is a gate output, not a heading's claim (Phase 392, DECISIONS.md D123).** The `Release
ledger` family reads every tag in the checked-out history and holds four things, each red by name: a
tag's ledger file is headed `## <v> — released <yyyy-mm-dd> as `v<v>`` (a title may sit between
the version and `released`), so a tagged version headed DRAFT fails; an entry headed `released` has its
tag, so a heading turned before the tag fails; the untagged standing `<Version>` is headed
`## <v> — DRAFT`; and every released slot from `0.31.0`, the first cut under D55, carries a
`**Release record` paragraph and a `**Receiving gate run:**` paragraph in one grammar —

    **Receiving gate run:** `fuaran-dotnet` at `<commit>`, `core-fable.ps1 -CoreVersion <v> -CoreFeed
    <folder>`; compile leg <n> packages green; value leg <m>/<m> vectors byte-identical.

— naming the host commit the gate ran at, the invocation and both legs' counts. `0.31.0` and `0.35.1`
were released without a cited run; their records say `none cited before the tag` beside D123, and the
family admits it only under a decision whose heading names the slot. The publish workflow runs `verify.ps1` before it packs,
so a release gesture without the heading and the record is refused there; `Directory.Build.props`
declares the ledger's index as the version's stability record (`<FuaranStabilityRecord>`) so a
downstream version check reads the same DRAFT marker.

**The release sequence the gate makes mandatory — the contract, however the act is performed.** In
this order, because each step reads the one before it:

1. If `<Version>` moved since the conformance corpus was last emitted, re-stamp it
   (`dotnet run --project tools/Fuaran.Core.Tools -- render laws`, then `render apply`; `docs/conformance-corpus.md`) and commit.
2. Pack every packable project from that clean commit into a folder, and run the receiving gate
   against it: `fuaran-dotnet`'s `pwsh ./tests/core-fable/core-fable.ps1 -CoreVersion <v> -CoreFeed
   <folder>`, green on both legs. A package this repository adds since the last release needs the
   host's candidate-only reference first, or the gate's membership check fails it by name.
3. Pack again from the clean tree for publication, so the packed surface is the one the gate measured.
4. In ONE commit: write the `**Release record` and `**Receiving gate run:**` paragraphs in the slot's ledger file, turn its heading to `released <date> as `v<v>``, print its entries into it and re-render the index
   (both with `CORE_APPROVE_DOCS=ledger-index`, which removes the entry files it prints, D274), and regenerate the README's version stamps (`dotnet run --project tests/Fuaran.Core.Tests -- --filter ReadmeClaims` with
   `CORE_APPROVE_README=1` set). The stamps are derived from the tags, so the regeneration runs under a provisional LOCAL tag on the candidate commit (its `api/` is the release's); delete that tag after the commit. By
   this commit `DECISIONS.md` holds no missing number, each one given up recorded `Never-minted` (D275).
   A repository's FIRST release, with no `vX.Y.Z` tag anywhere yet, also opens its slot's record with a paragraph starting `**First release.**` in step 4's commit: the `Release ledger` family then reads that commit as tagged `v<v>`, so steps 1–4 are gated green before the tag; unmarked, the tagless turned heading skips by name.
5. Tag THAT commit `v<v>` locally and run the gate on it (`verify.ps1`, the corpus leg asked): the clauses that read the tag together with the
   turned heading first run complete here. Fix a red gate by amending the release commit and moving the tag, which has not left your machine.
6. Only when that gate is green, push the commit and the tag together (`git push --atomic origin main v<v>`), so no CI run sees the turned heading
   without its tag: a push of the commit alone runs `main`'s CI red on the second clause until the tag exists, and a tag on any earlier commit is
   red in the publish workflow on the first.

**Adding a public operation now carries a coverage line (Phase 335).** The `Proofs.Coverage` family
reads the committed API baselines (`api/*.txt`) as its census of public operations, so the commit that
publishes a new method or function, and regenerates its baseline, reds the suite until the operation
is mapped in the same commit: named by a `proofs.json` row's `evidence.operations`, listed on a law
family's record (`LawFamily.Operations`), or entered in `proofs/coverage-exclusions.json`'s
`operations` block with a class (`trivial`, `forward`, `obsolete`, `host-seam`, `measured-elsewhere`)
and a one-line reason. Removing or renaming an operation reds the stale direction until its line goes.
The line is a record of what stands behind the operation, not a gate on its design; see
`proofs/README.md`, "Clause 4".

**A change to rendered bytes names the content-addressed consumers it moves (Phase 360).** A
content-addressed store keys its ids on bytes this package renders — an op encoder over `Json.render`,
the actor inside a chain payload or a DAG node id, the tags inside a capture — so a change to those
bytes is a change to every id such a store holds, whatever class the managed surface reports. The
entry that records such a change therefore lists, by name, every path that hashes the moved bytes
(the linear chain, `Dag.nodeId`, the capture chain, `ContentPack.signatureFingerprint`, ...) and, for
each, the route a store takes across it (`OpStream.rehash`, `Dag.rehash`, `EffectCapture.rehashCaptures` and, since `0.50.0`, `KeyedCapture.rehash`, Phase 761, additive, DECISIONS.md D330: it moves the chain and carries every key and identity as recorded, so an invocation goes on being spelled as it was; its `KeyedRehashFault` is closed); and the change ships as a NEW `EncodingProfile` case with
`EncodingProfile.current` moved to it, never as an edit to what an existing case renders. "No known
store holds one" is not a bound this document accepts: Phase 287 wrote it, and a downstream store
whose payload strings carried a newline could not verify its ids on the next release. **Since `0.39.0` every byte rule is a named `Rendering` (Phase 520, D188, breaking):** `V1`, `V2`, `CrossHost` (`Canon.render`'s bytes) and `Declared` (`Canon.renderOrdered`'s), written, guarded and recognised by `Canonical.write` / `tryWrite` / `isCanonical`, one guard (`Json.firstRenderFault`) under every guarded writer; `Canon` is removed and no rendered byte moved (`EncodingProfileVectors`' column per rendering). **Since `0.47.2` the content pack's fingerprint, a slot tree's spelling and the registries' keyed journals take the encoding they hash under (Phase 762, additive, DECISIONS.md D300):** `ContentPack.signatureFingerprintIn` / `packIn` and `CapabilityCodec.decodeArgsJsonIn` / `decodeArgsIn` take an `EncodingProfile`, and every captured registry verb's `…In` twin a `StreamConfig`; each entry that names none is its twin under a literal `V2` or `StreamConfig.canonical`. A pack names a non-`v2` encoding in `BaseSignatureVersion` (`v1:<fingerprint>`), and `load` reads no name, or one it does not know, as `v2`; changing that spelling or that default is breaking.

**`StreamConfig.canonical` and `OpStream.canonical` are `V2`'s bytes and do not move again (Phase 764, additive, DECISIONS.md D323).**
A store that passes either by name keeps verifying whatever the live rule does. A later rule is a new
`EncodingProfile` case with its config from `StreamConfig.ofProfile`, and only `EncodingProfile.current` moves to
it. `EncodingProfileVectors` holds both names to the `V2` column, so a change that moved one fails by name; there
is no class under which such a change ships. The names a record can declare a rendering by, `v1`, `v2`,
`cross-host` and `declared` (`Rendering.name` / `tryParse`), are as fixed as the bytes they name.

## Public-surface baselines — the class of a move is a gate output, not an argument (Phase 183)

Every packable package carries a committed baseline of its public contract at
[`api/<package>.txt`](api/), rendered from the built assembly's IL metadata: one ordinal-sorted
line per externally-visible type, member, record field and union case. The `Public surface` test
family renders each package afresh on every gate run and diffs it against its baseline.

**Field names are part of the surface (Phase 237).** A record field has always rendered by name.
A union case renders each field as `name: Type` in declaration order. A consumer that constructs or
matches a case by field name (`TargetNotAContainer(target = …)`) stops compiling when that name
changes. So a union field rename is a `retype`, which is breaking, and the report names the case
and both names. Before Phase 237 a case rendered its field types only, and a rename moved nothing.

**The attributes that decide what consumer source is legal are part of the surface (Phase 406).**
A type renders one `attribute <type> <Name>` line per such attribute it carries:
`RequireQualifiedAccess`, `AutoOpen`, `NoEquality`, `NoComparison`, `ReferenceEquality`,
`AllowNullLiteral`, `Sealed`, `AbstractClass`, `Measure`, and `Struct` (a value type). Adding or
removing one on a type both sides publish is a `retype`, which is breaking, and the report prints
what the move costs a consumer. The member- and parameter-level attributes that change call syntax
(`ParamArray`, optional arguments, `[<Extension>]`, `CompilerMessage`,
`RequiresExplicitTypeArguments`, `CompilationRepresentation` other than `ModuleSuffix`) are not
drawn: the surface refuses them, so the first one shipped is red until the renderer draws it.
Before Phase 406 qualifying a union moved nothing.

**The gate refuses an UNCLASSIFIED move, never a breaking one.** Additive or breaking, a move whose
baseline moved with it passes; what fails is a surface that moved while its baseline stood still.
The record-widening dispensation stands — widening is permitted, widening *in silence* is
not — and the class below is what a reviewer applies it to.

Regenerate with:

```
CORE_APPROVE_API=1 dotnet run --project tests/Fuaran.Core.Tests
CORE_APPROVE_API=Fuaran.Core.Wire dotnet run --project tests/Fuaran.Core.Tests
```

Every approval switch in the repository (`CORE_APPROVE_API`, `_WIRE`, `_README`, `_DOCS`
and `FUARAN_REGEN`) has one reading (`tests/Fuaran.Core.Tests.Fixtures/Approval.fs`, Phase 396): absent, empty,
`0` or `false` is no; `1` or `true` is every file the switch governs; any other value is a filter, a
comma-separated list of file stems (a package id here). A filter that matches nothing is red by name,
and each file a switch rewrites is printed. **Since `0.40.0` (Phase 532, DECISIONS.md D201, internal):** a switch rewrites only a projection its family holds; every other generated artefact (the corpus families, the generated F# modules, the classifier fixtures, the F\* models and the oracle project's `Compile` list) is written by the tool, `dotnet run --project tools/Fuaran.Core.Tools -- render <family>`, the test runner has no verb, and nothing a package ships moves. **Since `0.40.0` (Phase 533, internal):** `proofs/README.md` is the tool's render (`render proofs-readme`: the ladder summary, the contract and operation tables, and one section per model rendered from `proofs.json`'s rows and the model's header), held by the `Proofs.Ladder` family; the hand theorem sections, their numbering and the per-model PROVED / NOT CLAIMED header paragraphs are gone, each claim stated once on its row; `CORE_APPROVE_LADDER` is retired with the two suite writers it governed, and the projection registry refuses two rows naming one path. One generated sentence moves: `FStarTarget.proofsModuleFrom`'s header names Fuaran.Core's `vocabulary-round-trip` row where it named a README theorem number, so a consumer holding its generated proofs module to a fresh generation regenerates it (that sentence and the emission stamp are the only bytes that move).

**The hazard of the bare form is that it rewrites EVERY drifted
baseline, not the one you were looking at.** An unrelated drift sitting in the tree lands in your
commit silently. Name the package, or stage the baselines you meant to move BY NAME from the printed
list and read the rest back out.

### The classes, and what each costs a pinned consumer

The six are what the diff reports per move; the headline for a whole package is the most
informative of them present (a required record field widens the primary constructor too, so it
shows as `record-widening` beside a `retype`, and the headline names the cause rather than its side
effect).

| class | what moved | what it costs a consumer | ride or advance |
|---|---|---|---|
| `removal` | a baseline token with no counterpart — removed or renamed | call sites stop resolving | **advance `<Version>`** |
| `retype` | the same member rendered differently: a parameter or return type changed, or a record field's POSITION moved | call sites stop type-checking; positional construction binds the wrong slot | **advance** |
| `record-widening` | a field added to a record the baseline published | every full-literal construction fails, `FS0764` | **advance** |
| `union-widening` | a case added to a union the baseline published | every exhaustive `match` becomes incomplete — and against a stale same-version pack, an `InvalidCastException` at run time with no compile signal at all | **advance** |
| `interface-widening` | a member added to an interface the baseline published | every implementer stops compiling | **advance** |
| `additive` | a new type, a new module function, a new member on a class — and a field or case on a type the baseline never published | nothing: a pinned consumer compiles either way | may **ride** the standing draft slot |

The three middle rows are the reason this is not a plain token diff. A union case addition REMOVES
NOTHING — it emits a new factory, a new `IsCase` property and a new `Tags` literal — so a
removal-only differ reports it as ordinary growth. They are read off the
`CompilationMappingAttribute` the F# compiler already emits, which is what makes them computable
rather than arguable.

### What the gate prints, and what it does not claim

The family prints the class of every baseline moved **since the newest `vX.Y.Z` tag in HEAD's
history** — the "ride or advance" line that entries in this document wrote by hand until now. A
package whose baseline that tag does not carry is reported as a first snapshot, not as unchanged.

**A tag cut before Phase 237 is read without field names, and the report says so.** Its baselines
carry nameless union cases. Compared with today's named ones, they would report every carrying
case as a `retype` that no consumer ever saw. So when the tagged baseline predates the names, the
report strips them from the current surface before it classifies. It prints a line for that
package: a field rename since that tag is not visible to the comparison, just as it was invisible
to the gate then. **This normalisation expires by itself.** The first tag cut after Phase 237
carries named baselines, and nothing is stripped against it. **The live gate never normalises.** A
committed baseline without names reads as moved against today's render. So a stale baseline cannot
hide a rename.

Three boundaries, named rather than assumed:

- **Not semantics.** A function whose signature is unchanged and whose behaviour reversed is
  invisible here and always will be.
- **Not the Fable source half.** Every packable project also ships its `.fs` sources under `fable/`
  for a Fable consumer to compile; what is rendered is the managed assembly, which is the .NET
  consumer's contract.
- **Not internals.** An internal member cannot break a consumer in another assembly and is not in
  the surface to begin with.

## The wire surface — a canonical-encode change states its class in the same commit (Phase 214)

The managed baseline's first boundary is "not semantics", and the canonical BYTES a package emits sit
on the far side of it. Phase 213 moved them: a `project` step's `cols` became `columns`. That is
breaking for every consumer that pins canonical bytes, and the managed gate correctly reported
nothing. So the wire surface has a baseline of its own:
[`api/wire/<package>.txt`](api/wire/).

**What each file holds.** One file per wire-bearing package. It holds the canonical bytes of a
document set that reaches every member name and every discriminator the package emits. Each line
carries the sha256 of the emitted bytes and the document rendered canonically. The set is DERIVED by
reflection from each package's root document types, so a case added to a union is in the set without
anyone listing it (DECISIONS D53).

**What the gate does.** The `Wire surface` test family re-encodes the set on every gate run. A changed
byte fails it, naming the document and the member, until the baseline is regenerated:

```
CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Tests
```

**THE RULE: a wire-baseline change states its class in the same commit.** The regeneration writes the
class into the baseline's own header (`# class since <tag>: <class>`). A second test recomputes that
class against the tag the header names and fails if the statement is missing, stale or wrong. The
commit that moves a baseline therefore carries its class, and the class is checked rather than
asserted. Put the same word in the commit message and, for a published package, in the draft slot's
ledger entry.

The classes:

| class | what moved | ride or advance |
|---|---|---|
| `additive` | a new member, or a new case (a document added) | may **ride** the standing draft slot |
| `breaking` | a member renamed or removed; a discriminator changed; a document removed; the same structure emitted as different bytes | **advance `<Version>`** |

An F# case renamed with its wire bytes untouched is not a wire move; that one is the managed gate's.
A member reordering cannot occur in `Rendering.CrossHost` output, which sorts keys. The two emitters that are
not `Rendering.CrossHost` (the IDL artifact's indented form, `Artifact.codec`'s strict write and read since `0.40.0`, and the
hand-assembled stream envelopes) are pinned by the hash, and a layout move there is `breaking`.

**What it does not pin, named rather than assumed:**
- **Decode.** A consumer pins what a package EMITS. A decode alias is outside the baseline, and
  adding one moves nothing; a test holds that for the alias Phase 213 kept.
- **A domain's vocabulary.** A domain's values under its own IDL vocabulary, and the op payload
  embedded in a stream envelope, are the domain's to pin.
- **Semantics.** The same bytes meaning something new is invisible here, as it is to the managed
  gate.

**The hazard is the managed switch's.** The switch rewrites EVERY drifted wire baseline. Stage the
ones you meant to move BY NAME.

## The load-bearing invariant

`Fuaran.Core.*` is **a library of generic functions over domain-witness records, never a
base node type.** This is not a style choice — closed exhaustive `NodeKind` DUs with
total matching are load-bearing in every domain (the compiler-checked totality guarantee
no open base type can give). A shared base node type
in the core would destroy that property. Any change that introduces a concrete node/kind
type into a core package is a breaking architectural regression, not a feature.

## Vocabulary — the failure families, the exception postures, the argument order

These are rules the code already follows; written here so the next type lands in the right place
without a reader opening the code. A new public type or function that cannot be placed by them is a
reason to amend this section in the same commit, not to invent a further family.

**The failure families, by suffix.** Every typed failure in `Fuaran.Core.*` is one of eight, and the
suffix says which question it answers:

- **`…Rejection`** — the algebra or the domain refuses a well-formed request against the state it
  meets: the op algebra's `Rejection`, `AppendRejection`, `VerifiedAppendRejection`,
  `ArbitrationRejection`, `DagAppendRejection`, `DagAppendIfRejection`, `LaneRejection`. Retrying
  the same request against the same state is refused again; a different state may admit it.
- **`…Break`** — integrity: stored or received evidence does not verify (`ChainBreak`, `DagBreak`,
  `SnapshotBreak`, `CheckpointBreak`, `LaneBreak`, each detailed by a `…BreakReason` where it has
  several). A break means the material was altered or corrupted, never that a request was wrong.
- **`…Fault`** — an operation ran over the material it was given and could not complete, and the fault
  says where it stopped: a replay, a capture replay, a reconcile, a rehash, a checkpoint, a lane or
  JSONL load, a DAG append or attestation, a total order, a declaration set, and a host's own fetch
  answered through a seam (`ResolveFault`, the query resolver's account of a fetch that could not
  complete). A fault is typically translated into the calling seam's `…Error` at the boundary.
- **`…Error`** — the call itself is refused: its input does not parse or decode (`JsonError`,
  `DecodeError`), or it names what the seam does not hold or binds it wrongly — the seam unions a caller receives (`InvokeError`, `QueryError`, `PipelineError`, `ColumnError`, `SchemaError`, `RegistrationError`, …).
  **Since `0.39.0` there is ONE read surface (Phase 519, breaking):** `ReadOptions` (`Null`, `Limits`, and `Surrogates` since `0.50.0`; `ReadOptions.strict` / `tolerantOfNull` / `replacingSurrogates`) and four readers — `Json.read` (the parser's `JsonRefusal`), `Json.parse` (its one string form), `Reader.read` (out of `Json`, its refusal a `DecodeError`: a shape mismatch is `WrongKind` at the value's path) and `Decoder.parse`; `Decode` (the string-error twin), `Json.ReadError`, `DecodeError.ofJsonError`, `Decoder.parseWith` / `parseWithLimits` / `ofString` and the other `Json.parse*` entry points are removed (the 0.39.0 notes map each).
  A passed bound is `LimitExceeded` at the breach's path on every reader — the depth cap included, which the strict readers reported at the root before, and which since Phase 903 (D319) the IDL's readers reach on a 256-kilobyte stack, as its writers, check and printers take a value of any depth — and `Json.parse`'s sentences and every `ColumnError` are unmoved; moving a reader's refusal code or path is breaking (`conformance/decode/`, the generated hosts' differential). **Since Phase 520 (D99 amended, D188) a refusal's `Message` is a PROJECTION** — `DecodeError.sentence` of its code, expectation and detail, one form per code — and hosts certify on the code and the path: a sentence may be reworded between drafts (additive), its code or path may not. `reword`, `tagDispatchWith` and `oneOfWith` are removed; `Declare.errors` answers `VocabularyFault`s at their owners' paths; `Versioning.parse` answers a typed `EnvelopeRefusal`. **Since `0.40.2` `Reader` has a TOKEN surface (Phase 467, additive, DECISIONS.md D213; the entry is the `0.40.2` slot's):** `JsonToken` (`Null`, `Bool`, `Number`, `String`, `Array`, `Object`), `Reader.peek`, `Reader.path` and `Reader.readNull` — a `null` read on the host's own rule, so a wire host with position-dependent null rules reads through Core's reader alone; the readings that build `JVal`, both policies and every refusal are unmoved, and the canonical reading over the tokens is proved to be the strict parse (`proofs/JsonParse.fst`, `reader_rebuilds_the_parse`). `JsonToken` is a closed union a host matches exhaustively, so a case added to it is breaking. **Since `0.43.0` the surface reads a number as its token TEXT (Phase 640, additive, DECISIONS.md D252):** `Reader.numberText`, held to the grammar by the same scanner and read as no value; and the lossless document model sits beside `JVal` — `JDoc` (`DNull`, `DBool`, `DNum` of the token text, `DStr`, `DArr`, `DObj` in authored order), `JDoc.read` / `reading` (the one grammar, nothing erased), the guarded `JDoc.tryWrite` (compact; a number text outside the grammar, a lone surrogate and a repeated name refused at their paths), the accessors, `toJVal` (refuses a null `NotAdmitted` and a number `Json.read` refuses `OutOfRange`) and `ofJVal` (refuses a non-finite float), and `JDocDecoder`, the decode algebra over it. `Json.read`, the readings that build `JVal` and every `Decoder` signature are unmoved; reading a document then `toJVal` is proved to be the strict parse (`proofs/JsonDocument.fst`, `lossless_reader_rebuilds_the_parse`). `JDoc` is a closed union, so a case added to it is breaking. **Since `0.48.0` every reader is total over its input (Phase 779, DECISIONS.md D301):** `JDoc.reading` holds its open containers on an explicit stack, so its depth cap refuses by name on any thread stack, as `Json.read`'s has since Phase 663; a null input to any reader is read as the empty text and refused at position 0; and the re-scan after a shape mismatch looks each admitted token up once. No answer to a non-null input moved; an erased member null still counts toward no bound (D159.2). **Since `0.50.0` (Phase 793, DECISIONS.md D335):** `DecodeError.decoder` refuses a malformed step of a decode path AT the step (`path`, then its index; breaking, a refusal's path moves) and an index below zero as `OutOfRange` (breaking: it was read), `DecodePath.ofJson` with it, while `DecodePath.toJson` still writes the path it is given; and `ReadOptions` carries a `SurrogatePolicy` (`record-widening`, breaking: build one from a named option with `{ … with … }`). `ReplaceEscapes` reads an ESCAPE of an unpaired surrogate as U+FFFD and nothing else differently: a raw unpaired surrogate is refused under both policies, both named policies before it say `Refuse`, and the reading is for text about to be used, never for a document that is hashed, chained or compared. `SurrogatePolicy` is a closed union, so a case added to it is breaking.
- **`…Failure`** — the outcome of a composite flow, whose cases wrap the other families
  (`GatedApplyFailure` is a denial or a rejection; `ProposeFailure`, `ApprovalFailure`).
- **`…Denial`** — a policy said no (`WriteDenial`, `PolicyDenial`); the request was valid and would otherwise have run.
- **`…Refusal`** — a parser refused the text it was handed, naming the token and its position (`UnitRefusal`; DECISIONS.md D136).
- **`Defect`** (and `…Defect`) — a finding reported in a list beside an answer, never a refusal: the
  validator's `Defect`, `VerifyDefect`, `ReferenceDefect` (`ObserverDefect` left at `0.39.0`, Phase 523: the state it named cannot be built).

`ResolveFault` was reviewed against this rule on the `0.37.0` slot (Phase 389, DECISIONS.md D136) and
keeps its name: it is the host's report that its fetch could not complete, which is a fault, and the
caller-facing refusal it becomes is `QueryError`. A `ResolveError` would have put two `…Error` unions
on one dispatch with no rule to tell them apart. `Idl.Sample.SampleRefusal` was the one type outside
the seven suffixes: by this rule it is a fault (the sampler could not complete on the vocabulary it
was given, and names the slot), and the same decision ruled its rename; it is `SampleFault` since the
`0.37.0` slot (Phase 391). A replayed dispatch that does not answer a value is a `ReplayFailure` —
the seam's own refusal (`Refused`) or the journal's inability to answer (`Unanswered`, carrying the
`KeyedCaptureFault`) — the `…Failure` of a composite flow, as the rule above says.

**The exception postures.** A typed failure is the rule; an exception crosses a Core boundary in
exactly three shapes, each in a fixed place:

1. **Host code Core calls on the host's behalf is not wrapped.** A capability body, a query resolver,
   an evaluator, a witness function: Core neither catches nor converts what it throws, because
   catching every exception also catches the ones a host means to escape (cancellation, its own fatal
   faults). The obligation is totality, stated at each seam (`Capability.invoke`: "the body must be
   TOTAL"), and a body reports failure by answering `Failed`.
2. **Host code Core runs in order to REPORT on it converts a throw into a finding.** The validator
   runs each rule family guarded: a family that throws contributes one `RULE-FAULT` defect carrying the
   exception's message, and the families after it still run. The conformance kit does the same where a
   throw is what a law watches for: a dispatch that throws is a red law naming the throw.
3. **Core's own misuse checks raise.** A programming error that no input data can cause raises at
   the call that commits it — a `Reader` reading that reads twice or leaves a value unread (`invalidOp`), the kit's
   `ConfRng.choose` over an empty alphabet (`invalidArg`). Where data can reach the same check, the
   surface is the `try…` form, which answers a typed failure instead.

**The capability-argument order.** A function that takes domain capabilities and witnesses takes
them in one order, outermost first, so that partial application peels them in the same order
everywhere: (1) the companion witness that selects the variant (`KeyedWitness`, `RefWitness`); (2)
the domain capabilities, grammar before containment — `allowedChildren` (which kinds a parent kind
admits) before `canHold` (whether a node holds children at all); (3) the `NodeWitness`, then the
`IdWitness`; (4) the request (the op, the proposals); (5) the subject last (the root, the base tree),
so the call pipes. `OpScope.keyed keyw canHold w idw` is the rule with steps left out, and since `0.39.0` the engine
entries take the two records first, `Policy` then `OpScope` (Phase 517, DECISIONS.md D181): `Ops.apply policy scope
op root`, `Arbitration.arbitrate policy scope baseTree proposals`, `Diff.toOpsWith encode policy scope before after` (and `Diff.changes`, Phase 518). The
attributed verbs follow it too: the AI surface's `Proposals` verbs take the witness, then the actor,
then the instant, then their own arguments — `approve w approver at id q state`,
`reject approver at id reason q`, `proposeWithId author at id intent ops q` (Phase 391).

**The shapes a frozen surface does not carry (Phase 391, DECISIONS.md D138).** A public function
does not answer a positional tuple of three or more parts, a field or case does not carry a
`string` over a closed set its package declares, and an `option` does not stand for a two-case
mode: each is a record, the declared union, or a two-case union, named once (`ScriptRejection`,
`CapturedDispatch`, `ReplayedDispatch`, `CapturedEffect`, `MemoStep`, `WitnessFields`,
`WriteScope`, `HostedFormat`, `ColumnType`, `AggFn`, `Actor`). A frozen witness record names its
seam and carries no per-call input: the body a family hands the seam's host path is the family's
argument (`capabilityLawsAt w body`), not a field.

The first clause is a test output for every package (Phase 410, DECISIONS.md D140): `OneDotZeroTests`
reads each packable package's built assembly and fails on a public method, or a public property of
a function type, whose answer carries a tuple of three or more positions — through generic
arguments, arrays and a returned function's range — so a package added later is held without being
named. Since `0.40.0` no `OpStream.Dag` answer carries a tuple of any width (Phase 529): each write
answers one `Dag.Written` (the `Written` of its richer forms); its order key is a `Dag.LaneKey`.

## Stability-critical surfaces

These thread through multiple packages; changing their shape is a breaking change
requiring a major-version bump and coordinated domain-adopter updates (adopting a domain?
see [`docs/ADOPTION.md`](docs/ADOPTION.md)):

- **`IdWitness<'Id>`** (`{ ToString; OfString; Equals }`) — resolves the string-vs-Guid
  identity axis. Threads through `Core.Tree`, `Core.Ops`, `Core.Wire`, `Core.Function`.
  Deliberately carries **no `fresh`**: the generic functions mint no ids (hygiene derives
  ids deterministically); id minting stays domain-side.
- **`NodeWitness<'Node, 'Id>`** (`{ Id; KindTag; Children; ReplaceChildren }`) — the four
  accessors the whole tree/ops/validator surface operates through.
- **`StreamWitness<'Op, 'State, 'Rej>`** (`{ Apply; Encode; Decode }`) — the two-seam
  op-stream witness. `Decode : string -> Result<'Op, string>` as of `0.0.1-alpha.3` —
  the recoverable-envelope discipline; `fromJsonl`/`Snapshots.ofJsonl` return
  `Result` (migration notes shipped with that release).
- **`Actor`** (`Human of id | Agent of model * version * id`) + the `OpRecord` / `DagNode` /
  `StreamConfig` / `append` / `merge` actor field+parameter (typed since fuaran#320, `0.0.1-alpha.13`).
  The typed actor is **folded into the chain hash** — a breaking hash-format bump.
  See "Typed, attested provenance" below (migration notes shipped with that release).
- **`Hash.fnv1a` / `Hash.sha256Hex` / `Hash.sha256Bytes`** (`Core.Tree`) — the two hashing
  regimes. Their **values** are the contract, not merely their signatures: `fnv1a` is folded
  into every stored content hash and `sha256Hex` is pinned to the FIPS 180-4 vectors, so a
  change to what either returns invalidates persisted data rather than breaking a compile.
  Which regime a call site is in is part of its meaning — a cache fingerprint quietly
  substituted for the crypto digest would still typecheck.
- **`ArtifactWitness<'Node, 'Id>`** (`{ Tree; IdW; Holes; Effect; Bind }`) — the artifact-function witness. The witness supplies the holes and Core owns their reading: `SigEntry.ofHoleDecl` (Phase 487, additive, `0.40.3`) is the one `HoleDecl` → `SigEntry` mapping and `Function.signature` maps it over `Holes`, so a change to a rule it states (`Required` for a repeat is `Space.isCount`) is breaking behavioural.
- **`SkeletonOp` carries no ordinal** (`0.2.0`, 2026-07-26). `InsertChild` and `MoveNode` are
  `(parent, node)` and `(target, newParent)`; both **append**, and `ReorderChildren` states order by
  naming ids. Placing a node anywhere but last is `Batch [InsertChild …; ReorderChildren …]`.
  **Breaking twice over**: the two constructors lost an argument, and `Rejection.IndexOutOfRange` was
  removed because nothing can construct it any more — an unreachable rejection case is dead
  vocabulary, and the envelope discipline above is about naming real failures.
  **The rule this establishes: where a collection's members have identity, they are addressed by it.**
  An ordinal names a projection over a list rather than anything the tree stores — children are a list,
  so order is structural and no index exists in the state. It is therefore derivable, snapshot-bound,
  and silently wrong after any preceding or concurrent edit, where a wrong id fails loudly.
  Reintroducing a positional argument to these ops is a regression, not a convenience. Contained data
  with no identity of its own (a column list, a chart's series) is a different case and may still be
  addressed positionally.
  *Consequence worth knowing:* a remove and an insert on the same parent now **commute**, where the
  index-bearing forms did not. `Ops.footprint` still reports them dependent — it is a deliberate
  over-approximation keyed on the parent id and does not consult the tree — and that conservatism is
  pinned by a test so it reads as a choice rather than a defect.
- **The recoverable envelope discipline** — `Rejection<'Id>` (Ops) and `ApplyError` (Function) must always *name the failure and enumerate the valid alternatives*; removing the enumeration from a case is breaking, and a new case is a `union-widening` (breaking for an exhaustive `match`; it rides a minor through `0.x`). **Since `0.39.0` the diff refuses through `Rejection` too (Phase 518, DECISIONS.md D182):** `Diff.DiffError` is gone, its mirror cases are `DuplicateId`, `NotAContainer` and `IllegalChild`, and `RootIdMismatch` (declared last, raised by `Diff` alone) is the one case it added; `Diff.changes` is read off the run of the emitter `toOpsWith` takes (`encode policy scope`) and refuses where it does, so a classification and its script cannot disagree; under a keyed scope a holder's keyed subtrees are its content (a change below a keyed position is the holder's `UpdateNode`) and a relocation across a keyed boundary is `KeyedPosition`. Changing either reading alone, or the case a refusal lands in, is breaking.
- **`Tree.Index.build` refuses a tree that carries an id twice** (Phase 518, `0.39.0`, D182) — `Result<NodeIndex, 'Id>`, the id `Tree.wellFormed` names; `tryBuild` is removed and `Ops.Index.afterOp` returns its fallback's `Result`, so no entry point holds an index of a tree another refuses. `Index.path` keeps its cycle guard (a hand-built `NodeIndex`, `rebind` outside its contract). `Tree.Digests`' maps and `ownDigest` / `frameDigest` are `Digest`-typed, each `Hex` the string they held; `Tree.digests` stays total over a malformed tree (`Projection` renders one). Making `build` lenient again, or moving a digest's bytes, is breaking.
- **`EffectClass`** + the `Effect.join` law — the two-axis effect signature is mandatory
  and total; `compose` must always join componentwise. Making the effect optional is
  breaking (it is exactly how impurity leaks in).
- **`Wire.Versioning`** — the wire version/profile + forward-compatibility contract
  (`Profile` `<name>@<major>.<minor>`, `negotiate` → `Current` / `Behind` / `Foreign`, the
  `$profile` / `$payload` `Envelope`, the transport-only `Unknown { Kind; Payload; RequiredProfile }`
  carrier + `decodeTolerant` / `reencode` must-ignore-but-preserve, `classify` / `bump`). This is a
  **cross-host wire contract**: the envelope shape, the negotiation table, the name+major equality
  rule, and the byte-for-byte preservation of an unknown kind are re-implemented byte-identically by
  each language host (F#/TS/Python) and conformance-certified (the `VersioningTests` in-repo, plus the
  `envelope-*` families in the shared UI `wire-format-fixtures/` corpus). The base profile is `core@1.0`;
  the bare (un-enveloped) form is read as the implicit `core@1.0`, so envelopes are opt-in carriage — no
  existing wire changes. Changing the envelope keys, an `Unknown` carrier field, a `negotiate` outcome,
  or dropping preservation is a **major** bump; an additive kind/case is a **minor** bump an older
  consumer tolerates via `decodeTolerant`.
- **`docs/conformance-families.json` has a reader outside this repository (Phase 498).** A downstream law registry finds the file by name, keys on `kind` (`fuaran.core.conformance.families`; it never reads `schema`) and reads `families[].id` and `families[].cases`, falling back to a source parse when `kind` does not match. Changing any of those four breaks it; every bump is a contract move entered here, naming that reader, in the commit that makes it (`ConformanceFamiliesTests` holds this entry to the export's current number). **Phase 518 (`0.39.0`) removes the `Conformance.changeLaws` row and adds `Conformance.keyedDiffLawsAt`** — that reader sees one id leave and one arrive, and every consumer census that enumerates the kit moves with it; the schema and every other row's `cases` are unchanged. **Phase 516 (`0.39.0`) removes three rows, the obsolete forwards `Conformance.propagationEvaluatorLawsWith`, `Conformance.codecLaws` and `EncodingProfileVectors.storedCodecLaws`** (D189.6) — that reader sees three ids leave and none arrive; their `…At` / `propagationPriorLawsAt` rows, the schema and every other row's `cases` are unchanged. **`schema: 6` (Phase 506):** every value is written by `Rendering.CrossHost`, so members are in ordinal order (top level `families`, `kind`, `packages`, `schema`; each family `adequacy` … `witness`) where `schema: 5` wrote them in declaration order, each family is one line, and each family gains `spellings` (an array; since Phase 507 six `…With` families list their pinned-default twins there, and those six ids leave the family list). That reader parses by member name and was checked against the new bytes: it reads the same ids and `cases` and is unaffected. **Since `0.39.0` (Phase 515, DECISIONS.md D180) a `LawResult` carries its `Kind`, `Family`, `Evidence` and `Reached`, and the export's `cases` cell is still the subject and corpus laws a run reported times its iterations; making that cell count `Evidence` instead would change the number that reader reads, so it is a contract move entered here, never a consequence of a field the record gains.** A consumer builds a `LawResult` through the `LawResult` constructors; a field added to the record is a `record-widening` (breaking) for every consumer still writing a literal. **Phase 625 (`0.42.0`) moves the `cases` cells of `Conformance.footprintLawsAt` and `Conformance.footprintInLawsAt` 900 → 1200 for that reader** (each family gains the child-list cell); the schema, the ids and every other row are unchanged. **Phase 642 (`0.43.0`) moves the `cases` cells of `Conformance.capabilityLaws` 2000 → 2200 and `Conformance.capabilityPipelineLaws` 1400 → 1600 for that reader** (each family gains a cell for the declared result), and `Conformance.seamRefusalLaws` 276 → 284 (four vectors for the two new declaration faults); the schema, the ids and every other row are unchanged.
- **`Seam<'Decl,'Args,'E>`** + `SeamVocabulary` / `SeamCapture` (Phase 509, `0.39.0`, DECISIONS.md D172) — the invocable seams' one dispatch prologue, which `CapabilityRegistry` and `QueryRegistry` are and a host's own registry builds on: every dispatch verb resolves, validates and admits through the policy before the body runs, and no public verb runs a declaration without admitting it. Adding a public verb that skips the admission, or a field to either record (a full-literal vocabulary is how an adopter builds one), is breaking. **Its registration-ordered twin is `Validator.Rules<'Subject,'Id>` (Phase 521, `0.39.0`, removal-class)** — the one rule registry, of `PackCheck`s with the lattice's four lifecycle verbs and the one walker (`Rules.run`, which `runAllTagged`, `runPack` and `ColumnValidator.validateTagged` are). `ColumnRule` is `PackCheck<Table, string>` (its `Id` reads `RuleId`; `ColumnValidator.asCheck` is gone), `ColumnValidator.Registry` is `Rules<Table, string>` with `unregister` / `replace` / `restrict` / `union`, the fifth registry on the lattice, and every stock column code is a literal. Registration order is run order; reordering a registry's findings or a stock code's spelling is breaking. `RuleFamily` is opaque since `0.45.0` (Phase 709, DECISIONS.md D279): it is built only through `Validator.wholeTree` and `Validator.perNode` and read through `Id` and `Validator.asCheck`, so a new family shape is a new constructor (additive), and removing a constructor or changing what one runs is breaking; `runAll` runs a registry's per-node families over one preorder, and a change to the findings' order (family order, then preorder) is breaking. `Conformance.registryLaws` certifies the fifth registry in five cells of its own (the eleven before it unchanged), so its `cases` cell in `docs/conformance-families.json` moves 2200 → 3200 for the downstream law registry and every census that reads it. **Phase 489 (`0.40.3`, additive)** gives a finding its recovery beside it, never in `Defect`: `Validator.Finding<'Id>` (`{ Defect; Guidance: RejectionGuidance option }`, D184.8), `GuidedCheck` (a rule answering findings) with `asGuided`, and on `Rules` `registerGuided` / `replaceGuided` / `ofGuided` / `tryFindGuided` / `runFindings`; `run` is `runFindings` read back as defects, so every code, order and `canonicalCodes` string is unchanged, and `tryFind` answers a guided rule's defects. `Conformance.introducedLaws` gains the guided-walk cell, so its `cases` cell moves 1000 → 1200 for the same downstream law registry.
- **A gate decides under a decision context, and a dispatch may present a grant** (Phase 638, `0.43.0`, D249) — a
  SOURCE BREAK; what is proved, what stays the host's and the migration are in [the slot](docs/releases/0.43.0.md). **The query registry follows** (Phase 651, `0.43.0`, D261) — a SOURCE BREAK as well: `QueryRegistry<'Ctx>`, every verb that decides taking the context and a `Grant option` after the registry, and `QueryRegistry.under`; a grant for a read is bound to `Query.invocationPreimage` (injective, no hash, the page token in no identity, so a grant covers every page of a read) and minted by `Query.grant`. That identity's fields, their order and the cell tags are a port's contract (`laws/query-grant-laws.json`): moving one is breaking. **A capability declares its result** (Phase 642, `0.43.0`, D253) — a SOURCE BREAK as well: `Capability.Result` (`Returns.Value` a space, or `Returns.Nothing`, written `{"$type":"nothing"}`) is the one statement of what a capability answers; a function entry's result kind is derived from it and a pipeline call's declared output is checked against it (`PipelineOutputContradicts`). The required wire member `result`, its two spellings and the refusals (`MissingField` at `result`, `EmptyResult` / `NonFiniteResult`) are the contract every port reads: moving one is breaking. **The named read** (Phase 650, `0.43.0`, D255, additive): `CapabilityRegistry.decideNamed`, `Seam.decideNamed` and `QueryRegistry.decideNamed` answer the registry's decision with the name of the gate that made it (the first of the greatest rank, `""` when every gate allows, kept when a grant lifts an approval), or the refusal a dispatch gives where no gate decided; they tell no observer and are advisory, `dispatch` deciding again from the same function, so its `PolicyRefused` / `ApprovalRequired` (and the query registry's two) ARE that decision (`policyLaws` holds it) and the seam families admit a call only when it allows. What the read answers in each of those cases is the contract. `laws/capability-gate-laws.json` carries a grant's identity, the gate table, the named decisions and the dispatch outcomes as data: its bytes are a port's contract, and moving a vector's answer is breaking. **The IDL gains contracts, and the value spaces a document** (Phase 644, `0.43.0`, D260) — a SOURCE BREAK three ways: `Idl` gains `Contracts` (every full-literal construction names it; `Contracts = []` declares none and writes the bytes written before), `ValueSpace` gains `Document` and `ArgValue` gains `DocumentValue` (every exhaustive match gains a case), and `Fuaran.Core.Idl` references `Fuaran.Core.Function`. A contract method is declared once and projects onto a `Capability` (`ContractProjection`); a structured value at a hole is a well-formed JSON document, a member by shape and keyed by its canonical text; a float at the registry is finite; the refusals are named (`ContractFault`); the differ classifies a contract change (`Fuaran.Core.Idl.Codegen.Types` gains seventeen `Change` cases and `MethodPromise`, and `Snapshot` gains `Contracts`, which a full literal names); `Gen.contractArgumentSchemas` emits the JSON Schema of a method's arguments and `FStarTarget.contractTypes` the vocabulary of a contract's types, and nothing a runtime needs is emitted; the vectors are `conformance/idl/contracts.json`; the specification is [`docs/idl-contracts.md`](docs/idl-contracts.md).
- **The generated layer is printed from ONE resolution** (Phase 511, `0.39.0`, DECISIONS.md D174) — every emitter reads the internal `Decl` (`Decl.resolve`): what a kind selection reaches, the message, wire-equality and node-holder sets, the generic instantiations and the node envelope's layout. Reached declarations print in declaration order and selected kinds in the caller's order; a change to either order, or to what the walk reaches, moves every committed generated artefact and is breaking for a consumer's drift guard. The drift guards and `IdlDeriveTests`' `Decl` laws hold it. Since Phase 525 the F* target prints from it too (`Decl`'s wire reach, in first-reach order), models a hosted slot at its declared wire form, and admits a default only through `Decl.literal`, the admissibility the F# backend shares, so a vocabulary with such a slot or an F*-only default emits a different model (breaking for its drift guard). The interpreter answers from one lowering the same way (Phase 513, `0.39.0`, DECISIONS.md D179, internal): `Encode`, `Decode` and `Sample` switch on `WireForm.ofType`, never on a declared `IdlType` case, and the sampler's depth floor is a fold over it; a change to the lowering moves every reader at once, and a change that moves a drawn choice is breaking for every seeded stream (`ParityVectors` `sample/*`). **Since `0.40.0` (Phase 524, DECISIONS.md D125 amended, breaking):** the generator's public types live in `Fuaran.Core.Idl.Codegen.Types` (`GenSupport`, `KindProjection`, `Derivation`, `Provenance`, `VectorModel`, `KindVerdict` for `FStarTarget.Verdict`, and every `Diff` type), so `FStar.fs` and `Diff.fs` split one concern per file and the emitters' mirror records are gone; a member's value at a literal, constructor or scaffold site is the one rule `Decl.memberValue`, and every codec, literal, value and derivation question is one traversal (or plan) under a printer per backend, the runtime preludes template files the generator copies unchanged. The stability classifier's snapshot is typed (`WireType`, `HostSurface`, `PresenceSnap`), its rules are one match and its doors are `parse`, `ofArtifacts`, `ofValues` and `run`; `Diff.declaredRoster`, `Trust.hardenOrRefuse` and the two accessors the F# module wrote by one vocabulary's record names (now that vocabulary's accessor splice) are removed. One other generated line moved: the F# scaffold of a node authored without an envelope now fills the envelope's members, as the TypeScript scaffold does (the old record literal omitted them and did not compile). **Since `0.40.0` (Phase 526, additive):** `support.json` is read by `SupportArtifact.decoder` on the typed decode layer (`parseDetailed` its typed-error face; `ofJson` and `parse` render the refusal with its code and path, and a `splices` block that is not an object is refused where it read as none) and its bytes do not move; `fuaran-core-idl` reads every verb's arguments through one parser and refuses through one channel, stdout, as `fuaran-core-idl: <sentence>` with exit 2 (`spike-proposal` refused on stderr before), every exit code unchanged and a flag given twice refused. That channel and prefix are the tool's contract; moving either is breaking for a generation step that drives it. **Since `0.40.0` (Phase 550, DECISIONS.md D198, breaking):** `IdlUnion` gains `TagRule` (`UnionTagRule.CaseName` | `LowerFirst`; the wire tag is `WireTagOf` the case name, and an `IdlValue.VUnion` carries the wire tag), `IdlUnionCase` gains `Hosted` (a case-level host codec over the members beside the tag), and `HostedCodec` gains `Refusal` (`HostedRefusal.Sentence` | `Typed`, a typed refusal keeping its code and path under the slot). Each is omitted from `idl.json` at its default, so every existing artifact, schema-checked document and generated module is byte-identical. `Gen.fsharpCodecModule` (a `CodecOnly` request) prints codecs over host-declared types, with `decode<Name>Strict` per root, and `Decode.valueStrictDetailed` / `decodeStrictDetailed` are the interpreter's strict-members reading (`WireForm.roster`). `Diff.Change` gains `UnionTagRuleChanged` (breaking-wire) and `UnionCaseHostedChanged` (undecided). **Since `0.40.0` (Phase 551, DECISIONS.md D200, breaking):** the seams' refusal and declaration codecs are printed by it: five committed codec-only modules (`CapabilitySeamCodec`, `PipelineSeamCodec`, `QuerySeamCodec`, `FieldChangeSeamCodec`, `RejectionSeamCodec`, each a `projections.json` row with its drift guard) write and read `InvokeError`, `DeclarationFault`, `Placement`, `Deferred`, the capability pipeline, `QueryError`, `ColumnPredicate`, `SortKey`, `FieldChange` and `Rejection`, and the hand codecs and strict rosters are gone. Every document's bytes and every journalled byte are unchanged, and every refusal keeps its code and path except one class: a strict reader of a tag its union does not declare answers `UnknownTag` at the discriminator (a hand roster read it as a declared shape), and an undeclared member under a placement, a predicate or a sort key is now refused where that value is read, so a fault read before it wins. The public JVal-level names (`CapabilityCodec.invokeErrorJson` / `invokeErrorOf` / `deferredJson` / `deferredOf` / `deferredOfWith`, `QueryCodec.queryErrorJson` / `queryErrorOf`, `RejectionCodec.encode`) are removed for the generated entries, and `DecodeError.decoder` reads `DecodeError.toJson`'s form. A change to a seam union's IDL declaration moves its module and is breaking for its drift guard; the seam-refusal vectors (`conformance/refusals/seam-refusals.json`, `Conformance.seamRefusalLaws`) hold the outcomes. **Since `0.41.0` (Phase 474, DECISIONS.md D220, breaking):** `IdlRecord` gains `Inline` (an inline record: its members are keys of the object holding it, so a flat run of members becomes a typed sub-record with no wire move) and `IdlUnion` gains `Discrimination` (`UnionDiscrimination.Tagged`, every union before it, or `ByPresence` of one `KeyedCase` per case: a presence-keyed union, inline, its case read from the KEY present, the members a case SYNTHESISES required at their declared value, and two cases left the both-present refusal `OutOfRange` at the second key; a required one with no key present is `MissingField` at the first case's key). A union case whose one field is an inline record is a record-payload case. Each is omitted from `idl.json` at its default (`inline`, `byPresence`), so every existing artifact, schema-checked document and generated module is byte-identical; `Declare.layoutErrors` states where one may stand. The interpreter and the generated F# module lay them out (`encMembers*` / `decMembers*` / `colMembers*`, with `dPick` / `dSynth` emitted only when a presence-keyed union is reached), the JSON schema states their members on the holding object, and the TypeScript backend (codec, declarations and value literals), the F* target and the codec-only module refused a vocabulary reaching one, naming it, until `0.46.0` (Phase 722, this entry's last passage). `Diff.Change` gains `TypeLayoutChanged` (breaking-wire) and `Snapshot` gains `TypeLayouts`. **Since `0.41.0` (Phase 494, DECISIONS.md D228, breaking for an `IdlField` full-literal construction; additive on the wire and on the emitter):** `IdlField` gains `Keyed` (declared last), a declared keyed position: `Declare.errors` admits it only on a node kind's field holding a node or node list the kind always carries, `idl.json` and `support.json` write `keyed` only when it is set, and `Derive.structural` reads it, so the generated F# and TypeScript witnesses list a marked slot in `keyedChildren` rather than `children`. That move is regeneration-visible for a consumer's drift guard and for code walking either enumeration; an unmarked vocabulary generates byte-identically. `Diff.Change` gains `FieldKeyedChanged` (host-surface-only, appended last) and `FieldSnap` gains `Keyed`; `Conformance.witnessPairLawsAt` holds a generated witness pair to a hand pair. **Since `0.41.0` (Phase 562, DECISIONS.md D230, additive on the package; regeneration-visible):** under `Derivation.SpecDecoders` the emitted `CollectingDecoders` record holds a field per enumeration a selection reaches and one per JSON scalar (`String`, `Int`, `Float`, `Bool`), a `Collecting<U>` seam per generic union (one `Decode` generic in the union's parameters, implemented by an object expression), and `Absent`, asked with the holder's name, the key and the object at every declared member an object does not carry; every generated value reads as before, and a vocabulary type the record would name twice is refused as `UnsupportedConstruct`. The field set, the seam's member shape, `Absent`'s signature and its three answers (`Ok None` the presence rule, `Ok(Some v)` read as the member, a refusal under the key) are the contract a host's overrides compile against: renaming, removing or re-typing one is breaking for every host, while a field the vocabulary's own growth adds is the record doing its job. The node's `id` and kind discriminator are framing, read by Core's rule. **Since `0.43.0` (Phase 635, DECISIONS.md D248, breaking for every implementer of a `Collecting<U>` seam; regeneration-visible):** each seam's `Decode` takes, per type parameter, the argument decoder and then its witness, `Instantiation<'T>`: a case per concrete type the vocabulary instantiates a generic union at, carrying `into` and `out`, the identity both ways, with `Open` for an argument built over a type parameter, so a host's per-instantiation value needs no `typeof<'T>`, which Fable erases inside the generic body. A host implementing a seam changes two lines: the member takes the witness after the decoder (`member _.Decode(self, colT, instT, j)`) and a delegating call passes it on (`collectingDecoders.Binding.Decode(self, colT, instT, j)`). A host that implements no seam is unaffected and every generated answer is unchanged; a vocabulary with no generic union emits no witness. The case set, its naming and `into`/`out` are the contract a host's match compiles against: renaming or re-typing one is breaking, while a case the vocabulary's own growth adds is the witness doing its job. The UI tier's adoption is its own phase's (fuaran#2659), not this repository's. **Since `0.43.0` (Phase 639, DECISIONS.md D251, breaking for an exhaustive match over `IdlType`):** `IdlType` gains `TInt64`, `TDecimal`, `TBytes`, `TTuple`, `TKeyedMap`, `TSet`, `TTimeOfDay` and `TDuration`, each with ONE canonical JSON spelling a reader holds alone (`ScalarText`; [`docs/idl-wider-data-universe.md`](docs/idl-wider-data-universe.md)), a set and a keyed map in ascending code-point order of their items' canonical texts with a repeat refused, and `idl.json` refuses `localDateTime` as `NotAdmitted`. The spellings, the order and the refusals' codes and paths are the contract (`conformance/idl/wider-universe.json`): changing one is breaking for every host. `IdlValue` and `HostedFormat` do not move. The generated helpers are emitted only into a module whose vocabulary reaches one of these types, so every other module is byte-identical. A declared default at one of them (Phase 656, DECISIONS.md D259) is admitted by `Decl.literal` in its canonical spelling, a tuple when every item is, and the empty set and keyed map where the member is the collection; a non-canonical spelling and a set or keyed map with items are refused (`UnsupportedDefault`), the F# and TypeScript generators print it in the host type each binds, and the F\* model refuses a string-borne scalar by name. Those admissions and refusals are the contract; a vocabulary declaring none generates byte-identically. **Since `0.43.0` (Phase 660, DECISIONS.md D256, breaking for an exhaustive match over `PresenceCondition`):** `WhenNonEmpty`, admitted only on an `Optional` list, makes `Some []` and `None` one value: no member is written for either, an explicit `[]` reads as `None`, and the host type stays `'T list option` ([the slot](docs/releases/0.43.0.md)). Its spelling `{"$type":"whenNonEmpty"}`, its admission and that reading of `[]` are the contract a declaring host relies on; a vocabulary that does not declare it generates byte-identically. **The generated TypeScript declarations type-check against a consumer in CI, and only there** (Phase 348): The IDL suites' type-check legs (`IdlDeriveTests`, `IdlRefusalHostTests`, `IdlSpecDecoderTests`) compile a strict consumer against the generated `.d.mts` when `FUARAN_CORE_TSC` names a TypeScript compiler, and SKIP without one. This repository carries no JavaScript dependency, so `./verify.ps1` skips them locally; `ci.yml`'s `verify` job installs one pinned compiler outside the tree and names it, so on every push to `main` and every pull request those legs RUN and must pass. The evidence for a declaration agreeing with the runtime shape it describes is therefore the CI run, not the local gate, which checks only the declaration's text and the runtime object's shape. A contributor can run the legs locally by pointing `FUARAN_CORE_TSC` at any `typescript/lib/tsc.js`. **Inline declarations (Phase 722, `0.46.0`, DECISIONS.md D283 to D286, narrowing D220.5):** the TypeScript backend's five entries (`Gen.typescriptModule`, `typescriptModuleDerived`, `typescriptDeclarations`, `typescriptDeclarationsDerived`, `typescriptValue`) emit a vocabulary reaching an inline record, a presence-keyed union or a record-payload case, the members being the holding object's own keys in that host, and `FStarTarget` models an inline record's members as its holder's and a presence-keyed union as one constructor of its holder per choice of case, read by the D220.3 reading of the holder's own object (D284); the TypeScript `kindFieldNames` and `opFieldNames` name an inline declaration's members, the keys that host's object carries; a vocabulary declaring none emits the bytes it emitted. The TypeScript slot enumerator, fold and projection read an inline declaration off its holder, and the codec-only module lays one out with the structural module's emitter (D285). Still refused, each by name: an inline declaration as a codec-only root, which has no JSON value of its own; a synthesised value holding a number in the F-star target; and, at its declaration (`Declare.errors`, breaking), a declaration that puts one key on an object twice once its inline declarations are laid out: a presence-keyed union whose case declares another case's key as a member of its own, and, in the flat node envelope, a laid-out member or a case key spelled as the node id or an envelope field (D286). Every entry that lays an inline declaration out (the F#, schema and TypeScript entries of `Gen`, the codec-only module, `FStarTarget`) asks `Declare.layoutErrors` first where its selection reaches one, and refuses a layout the check refuses, naming the fault. `FStarTarget.vectorsModuleWith` and `DecodeVectors` (additive) emit decode facts beside `vectorsModule`'s encode facts: a generated model's decoder evaluated on documents the interpreter reads and on documents it refuses. That is what holds a presence-keyed union's reading in a model to the interpreter's; no generated theorem states it. **A record's type parameters (Phase 732, `0.46.0`, DECISIONS.md D287, breaking):** `IdlType.TRecord` carries the arguments a reference applies (`TRecord(name, args)`, as `TUnion`) and `IdlRecord` gains `Params`; each is omitted from `idl.json` where empty (`params`, `args`), so every existing artifact is byte-identical; a schema or generated module moves only for a vocabulary that applies a generic union at a tuple, a set or a keyed map holding its parameter, which is now substituted there (DECISIONS.md D287, amended 2026-11-27). Every backend states an instantiation the union's way: one `$defs` entry per instantiation on the wire in the JSON schema, under a name injective over it, a generic record whose codecs take one codec per type parameter in the F# and TypeScript modules, one model type per instantiation in the F\* target, under a name injective over the declarations' names (a vocabulary whose names still meet there is refused by name). Those shapes and the instance names (`Ranged_float`, `r_ranged__flt`) are the contract a consumer's drift guard and a host's code compile against. Every generator entry refuses a reference that applies another number of arguments than its declaration declares, a union's and a record's in one sentence, and `Declare.errors` refuses an omit-at-default member at a type parameter whose literal does not fit an instantiation the vocabulary reaches. Whether a vocabulary's generic instantiations are finitely many is decided from its declarations (the expanding-cycle test of ECMA-335, Partition II, section 9.2), and no walk is bounded by depth, so every entry returns over a declaration whose recursion grows its type argument: the F# and TypeScript entries emit it, and the F\* target and the JSON schema refuse it, and a vocabulary reaching more than 4096 instantiations of its generic declarations or more than 65536 nodes across them, each in one sentence. Every analysis over instantiations interns their types, so how large an instantiation prints decides nothing of what it costs, and only an entry that prints or models each instantiation is capped by their size. `Declare.errors` also refuses a transparent case that an instantiation of a generic holder makes an object, where a value of the holder's member holds the union, and judges both of its instantiation rules over what a document can hold, from one depth-first walk kept per type parameter (the types each parameter a member reads takes, never their combinations), in classes where the instantiations are infinitely many, and at any size: a member is refused once, naming the first instantiation found that it does not fit and how many more of those found it does not fit, always as a lower bound and always given, `0` included (`and at least <n> more`), since the check does not find every instantiation it reaches; only the text of a refusal is bounded; and two counts bound the walk that reads each argument whole, 16384 types at one parameter a member reads and 1048576 instantiations read by the whole check, past each of which a member is judged in classes (past the second, only a member whose declaration the walk had not read whole), and the same two counts bound the walks in classes, past which, and only there, a member is refused in a sentence of its own (DECISIONS.md D287, amended 2026-11-27). `Diff.Change` gains `RecordParamsChanged` and `FieldTypeRestated` (both host-surface-only, appended last) and `Snapshot` gains `RecordParams` (declared last): the classifier grades a type parameter and a type argument by the type each member is at the instantiations two revisions reach, for a union as for a record ([`docs/idl-stability-classes.md`](docs/idl-stability-classes.md)). **Aliases and presence conditions in every backend (Phase 723, `0.46.0`, DECISIONS.md D288, D289, D290, D291, D292 and D293, breaking):** a decode error's path names the document as written, so a refusal inside a member read under an alias is located at the alias, in the interpreter (`Decode.decodeDetailed`, `Decode.decodeStrictDetailed`) and in every generated F# and TypeScript reader; a missing member's path is its canonical key, and where both spellings are present the canonical one is read and named. That path is the contract every host reads, pinned by `laws/canonical-form-laws.json`'s refusal vectors (`refusal`, `code`, `path`): moving one is breaking. `Gen.typescriptModule` and `typescriptModuleDerived` apply a member's aliases, an enum case's aliases and the four presence conditions as the interpreter does, and the F\* target models them. The F\* target asks the declaration check whole before it models anything (D293) and refuses a vocabulary the check refuses, at every entry, as `the F* proof model cannot express a vocabulary the declaration check refuses (<path>: <the check's first fault>) (at the vocabulary)`, emitting no model and no proof script for it; of what the check admits it refuses by name, at the kind meeting it, only a shape its type cannot state (an equality over a number, a declared default holding a member at its own default in another spelling, a condition over a sibling that is no member of the constructor). Three declarations no document of which reads canonically are refused at the declaration (`Declare.errors`), so no vocabulary the check admits declares one. Of the backends only the F\* target asks the check whole; the F#, TypeScript, schema and codec-only entries ask the layout question alone (`Declare.layoutErrors`, where their selection reaches an inline declaration), which holds the alias and the synthesised value but not the declared default, so a vocabulary handed to them without the check is generated where it declares the alias and reaches no inline declaration, or declares the default, and their readers read it as the interpreter does. An alias spelt as a key its object already carries: one spelt as the node id, the nested envelope's `kind`, a member of the node envelope or of a kind beside it, or, for an envelope member, the discriminator, is refused as `<owner>, field '<f>': the alias '<a>' is a key its object already carries (<what carries it>), so a document holding that key would read it as this member`; one spelt as the discriminator of a kind's, an op's or a tagged case's object, or as a key a presence-keyed case lays, is refused as it was by Phase 722, as `<owner>: the member '<a>' is on its object twice once inline declarations are laid out: <the two declarations that lay it>`. A declared default holding, at any depth, a member whose presence condition fails over the object holding it and which is not at its absence, refused as `<owner>, field '<f>': the omit-at-default value is not canonical: it holds member '<m>' of <holder>, which is meaningful only while <condition>, and there it is not, so the encoder drops it` (`the value is not canonical` for an authoring default, `not canonical at the instantiation <i>` at a type parameter). And a value a presence-keyed case synthesises holding the same, refused as `<union>, case '<c>': the synthesised value is not canonical: it holds member '<m>' of <holder>, …` with the same clause, which every backend laying the union out refuses too. Which spellings are read, in what order, and that a member whose condition fails is dropped unread are the contract; that a refusal moves to the F\* model's admitted set is additive, and a vocabulary the declaration check newly refuses is breaking. **A synthesised member in value space (Phase 745, `0.48.0`, DECISIONS.md D305, breaking):** a member a presence-keyed case synthesises is read at the type its union declares it at, in the interpreter, the generated F# and TypeScript readers and the F\* model, and compared with the declared value by the cross-host canonical text of each, so a member at its default, under an alias, under a failed condition, with an enum case's alias, in another key order or holding an undeclared member reads as the declared value; a member that does not decode at its type (`3.0` at an int member) is refused at the fault beneath it, and another value is `OutOfRange` at the member. The strict readings enter it. That reading, and those codes and paths, are the contract `laws/canonical-form-laws.json`'s `synthesised` vectors pin: moving one is breaking. **The strict reading walks the flat envelope's values (Phase 746, `0.48.0`, DECISIONS.md D306, breaking):** under `NodeEnvelopeShape.FlatKind`, `Decode.valueStrictDetailed` / `decodeStrictDetailed` walk each envelope member's value after the kind's fields, as the nested envelope's walk does, so an undeclared member inside an envelope member's object is `UndeclaredMember` at its own path (`style/extra`), where the flat reading admitted it; that code and path are the contract. A presence-keyed union declares no type parameter (the declaration check's refusal, Phase 474), so its picked case is walked at closed types, and the codec-only module holds no node, so the interpreter's is the only strict reading of an envelope. **The TypeScript backend meets the F# backend's contract (Phase 747, `0.48.0`, DECISIONS.md D307, breaking):** the TypeScript backend prints a value with one printer, `Gen.typescriptValue`'s, so the literal a decoder restores at an omit-at-default member is the declared default completed with its members' own defaults at every depth, the value the encoder's omit test holds; a presence-keyed case's declaration type declares every other case's key `?: undefined`, so a value with two cases' keys is no value of its holder's type, and `v.k !== undefined` (not `'k' in v`) narrows a holder to a case; and every TypeScript entry refuses a host-only member not typed `TFn` with the F# entries' `UnsupportedConstruct` and sentence. The restored literal, the declaration types and that refusal are the contract: moving one is breaking. **A fold visits every value a recursive record holds (Phase 748, `0.48.0`, DECISIONS.md D308, breaking):** a generated fold over a self-recursive union visits every value of the union its value holds, through lists, options, maps and records however the records recurse, and folds each record instantiation holding the union by one function of its own with its value typed (a private `__fold_<instance name>` in the F# module, an unexported `__fold$<Union>$<instance name>` in the TypeScript one), so a member is read off the record its value is; generation is linear in the record instantiations and their members, and the emitted fold makes one folder call per value. The visit set, that emission and the order D304 leaves are the contract: moving one is breaking. Since `0.49.0` (Phase 881, DECISIONS.md D314, breaking) that order is where each value's bytes start in the canonical document, a value before the values it holds and a presence-keyed value at the first key its case writes, and an inline record is walked by its holder with no function of its own. **Every vocabulary the declaration check admits emits F# that compiles and an exact schema (Phase 749, `0.48.0`, DECISIONS.md D309, breaking):** each backend refuses by name a name it would file twice: the JSON schema a kind, an op and a declaration taking no argument under one `$defs` name, the F# module a vocabulary type beside its own `Node`, `NodeKind`, `<Kind>Spec` or `CollectingDecoders`, or beside a type it names from its opened namespaces at that type's arity (`FSharpTypes.referencedTypes`: `JVal`, `DecodeError`, `DecodeCode`, `PathSegment`, `Defect<_>`, `Set<_>`, `NodeWitness<_,_>`, `Result<_,_>`, `Map<_,_>`; and in the derived module `KeyedWitness<_,_>`), or whose encoder `enc<Name>` a helper the module emits defines (`Float` in every module; `Bytes`, `Int64`, `KeyedMap`, `Ordered`, `Set` with the wider-data helpers), in TypeScript's sentence, `rename the type`; every union case the F# module and its scaffold value build is qualified with its type arguments (`Choice<'T>.Pick(v)`, a default `Slot<_>.Fixed(0.0)`), a pattern alone unqualified, as F#'s grammar requires; a plain record's omitted default is tested by a match where the record does not compare (`Decl.compares`), and by `=` where it does, as before; the int64 reader converts with `int64` after its canonical check; a vocabulary with no kind emits a module with no node layer and a schema whose `NodeKind` is `false`; and the schema states a presence-keyed slot per case, as the interpreter picks it, its members listed in place on the holding object with no type of their own there, where they were typed at the first declaring case's type. The refusals, the qualified spellings and the per-case slot are the contract: moving one is breaking, and a module or schema of a vocabulary that reaches none of them is byte-identical, except the four committed modules whose generic or message-carrying union's case construction or default moved. **Every generator entry takes a `CheckedIdl` (Phase 877, `0.48.0`, DECISIONS.md D310, breaking):** `Declare.check` is the type's only constructor, the artifact readers answer one, and no entry of `Gen` or `FStarTarget` takes an `Idl`; since `0.49.0` (Phase 750, DECISIONS.md D316, breaking) the check refuses first, by name, a type expression nesting deeper than `TypeDepth.limit` (64 levels, a reference to a named type one level), declared or at an instantiation it reaches, and a literal it would read at a type past it (a default, an argument's default, a value a case synthesises, a value a generator prints), and the artifact's readers, its writer and the sampler hold that bound before they walk a type, so every entry walks a type within it; next (Phase 896, `0.49.0`, DECISIONS.md D318, breaking) it refuses, naming the cycle, a declared default or synthesised value on a cycle whose encoding or whose value never ends, and the encoder answers `Error` where an encoding never ends. A vocabulary derived from a checked one is checked where it is derived (`FStarTarget.contractTypes`, `Proposal.applyDelta`). An entry gaining an `Idl` parameter, or a second way to construct a `CheckedIdl`, is breaking, and the reflection test in `IdlCheckedVocabularyTests` names it. **The F\* target refuses a presence-keyed form past the certified bound (Phase 879, `0.48.0`, DECISIONS.md D303.3, breaking):** the bound is the internal `FStarModel.certifiedBound`, what the certification vocabularies declare (a union of up to four cases, a key two cases synthesise, and a union held by a kind, a plain record, a tagged case or a type-parameterised union's case), and `IdlFStarTargetTests` holds it to their declarations. A kind reaching a form past it is refused with `CodegenError.UnmodellableInFStar`, naming the form, the bound and the field that holds it, and no entry emits a model or a proof script for it. The refusal and its sentence are the contract: a form the bound admits that the target newly refuses is breaking; raising the bound is a certification run, additive for a caller, and moves the vocabularies, the proof leg and the value together.
- **The relation strand (`Fuaran.Core.Relation`, Phase 552, `0.40.0`, DECISIONS.md D205)** — where the substrate's graph questions are asked once: the strongly-connected components, the cycles, the topological sort, the closure from a seed set, the inverse relation and where a chain of redirects ends, over a relation prepared once (`Relation.ofMap`) from a map of each node to its successors, generic over any `'N : comparison`; additive on the untagged `0.40.0` draft. **Guaranteed:** every answer is a function of the relation's edge SET — never of the order a successor list was written in or how often an edge is repeated — so a host may journal or golden one; `components` come dependencies-first (every component after each component it reaches), each component's members in the pass's pop order, and for a simple cycle those members reversed are the cycle's path; a cycle is a component of more than one member or one member with a self-edge, and `cycles`, `cyclesAmong` and `sort`'s `Cycles` read that one definition; `reachable` is the reflexive-transitive closure, a seed the relation does not hold included as a node with no successors; `terminals` answers the successor-less nodes a node reaches, `None` when it reaches a cycle, and a node the relation does not hold ends at itself; no function takes a bound, a depth or a fuel, none recurses on the call stack, and each question is `O(N + E)` over the prepared form (preparing it is `O((N + E) log N)`). Moving any of these — the member order, what counts as a cycle, how an unknown node is answered — is **major**: `Fuaran.Core.Propagation` asks its questions here and every `TopoResult` it has ever produced carries this order, held by the Phase-298 differential in `RelationTests`; adding a question is additive. The package takes no project reference and is FSharp.Core-only, which is also guaranteed: a consumer that needs the graph questions without the tree takes only it, and `Propagation` depends on it, never the reverse.
- **`CorpusFile`** + `CorpusCell` / `CorpusDocument` / `CorpusDifference` (Phase 543, `0.40.1`, DECISIONS.md D210) — the one writer of a committed conformance file, public for every producer of a file in the shared corpus (the compute producer is adopting it). `render` decides every byte: header members one per line, then the one array member with one item per line, every key, string, number and compact value through `Canonical.write Rendering.CrossHost`, LF endings and a trailing newline; `firstDifference` is the one freshness reading (CRLF read as LF and nothing else forgiven; `None` past either end). The bytes are the contract: a change to what `render` writes for an unchanged document moves every producer's committed files and every host that reads them, so it is breaking whatever the type surface says, as is a case added to `CorpusCell` or a field to either record. The manifest schema (`CorpusManifest`, `CorpusManifestRow`) and `renderCell` stay internal until a second manifest writer exists. **Since `0.41.0` (Phase 477, DECISIONS.md D222, breaking for any reader of a manifest's `adoption`):** every self-enumerated manifest this repository emits (`apply/`, `refusals/`, `decode/`, `chain/`, `dag/`, `merge/`, `diff/`) records each host's adoption as a record, never a bare string: `status` (`proposed` | `adopted` | `vacuous` | `declined`), `cases` on a measurement only (at least one for `adopted`, `0` for `vacuous`, never above the row's `vectors`), and `kitVersion` with `sha` together on a measurement made in a host's own repository (this repository's own entry carries neither). The writer derives the status from the measurement, and the suite reads every committed manifest back and refuses a bare string, an `adopted` entry with no case and every other claim not measured (docs/conformance-corpus.md, "Host adoption is a record"). The record's members and their rules are the contract: a member added, renamed or re-ruled is breaking for every host that flips its own entry and every tool that reads one. **Since `0.41.0` (Phase 478, DECISIONS.md D223, additive for a reader that ignores an unknown member, which every host's reader does):** every emitted vector carries `answeredBy`, `["reference"]` or `["reference", "model:<Model>"]` — the second only when the export evaluated that extracted model on the vector's input and found the same answer, a disagreement failing the export (`AnsweredBy.agree`); a `lines` file carries one header stamp for every line (docs/conformance-corpus.md, "Who answered a vector"). The two spellings are the contract: a vector that loses its model stamp is a weaker certificate for every host that reports it, and the `Proofs.Oracle` census holds where the model stamps are. **Since `0.41.0` (Phase 563, DECISIONS.md D232, additive; the two spellings do not move):** the capability, column and field codec, seam-reader, decode-reject, escape, chain and DAG-walk vectors are model-stamped where their model answers the whole of a vector, and a vector whose model declines its input is reference-only only where its family declares it, with the reason — the export fails on an undeclared decline and on a declaration the model no longer needs, and a disagreement found on an emitted input keeps its reader reference-only and fails the export once it stops standing (docs/conformance-corpus.md, "Who answered a vector"). **Since `0.41.0` (Phases 569 and 582, DECISIONS.md D238 and D239, additive; the two spellings do not move):** every merge vector is model-stamped by a composition of extracted models (`model:DagClosure`, or `model:DagPrimitives` for a `noBase` answer); since Phase 582 the composition states the conflict report and the lane-rejection report as the reference emits them (order and count, not membership), so no merge vector is declared reference-only. **Since `0.41.0` (Phase 480, DECISIONS.md D224, additive):** `docs/host-evidence-map.json` (`kind` `hostEvidenceMap`, rendered to `docs/host-evidence-map.md` by `render evidence-map`) is DERIVED from those stamps, `proofs.json` and the oracle process's function table: one `rows[]` entry per ladder row, in ladder order, with `id`, `level`, `model` (absent when the row names none), `families[]` (`family`, `file`, `cases`: the cases that model answered) and `oracle[]` (function names), then `worklist[]` (uncovered `proved` rows by `model`) and `referenceOnly[]`. The grain is the model. Those member names are the contract a host's compliance declaration reads; renaming one, or changing the grain, is breaking for it, while a row's offers moving with the ladder, a stamp or the oracle table is the map doing its job. **Since `0.41.0` (Phase 484, DECISIONS.md D229, additive, no package surface):** a host's `host-compliance.json` (`docs/host-compliance.schema.json`) names per ladder row evidence of four CLOSED classes (`vector-certified`, `oracle-differential`, `host-premise`, `not-covered`), and the tool's `compliance <file>` validates it against that map, the manifests' adoption records and the host-premise rows by 25 named refusal codes, printing a `hostComplianceVerdict` with the computed `compliant` and `parity` labels (docs/host-compliance.md). The declaration's members, the class set, the codes and the verdict's members are the contract hosts and projections read: a class, a member or a code added, renamed or re-ruled is breaking for them. **Since `0.41.0` (Phase 566, DECISIONS.md D233, breaking by that rule):** a fifth class, `proof-replayed` (`toolchain`, `replay`), cites a host-proof row of the claims ladder (a `proved` row carrying `repo`, the host, with its `toolchain`, `replay` and `commit` identities and the model of this repository's it `mirrors`), checked by four further codes (29 in all); the evidence map gives such a row a `host` member and keeps it off the worklist.

### The Column and Query strand (first-class)

> **Since `0.33.0` (Phase 258, DECISIONS.md D66) the dataframe and column-operation packages
> (`Fuaran.Compute.DataFrame` and `Fuaran.Compute.ColumnOps` from that repository's `0.36.0`) are produced by [`Fuaran-Core/fuaran-core-compute`](https://github.com/Fuaran-Core/fuaran-core-compute),
> and every change to them from `0.33.0` on is recorded in that repository's `STABILITY.md`.** The
> promises this repository made about those two packages while it produced them (up to `0.32.0`)
> are in the release ledger, [`docs/releases/0.32.0.md`](docs/releases/0.32.0.md#the-compute-strand-contracts-this-document-carried-until-phase-397),
> which that document points at rather than restates. The promises below are this repository's.

The columnar strand this repository produces (`Fuaran.Core.Column`, `Fuaran.Core.Column.Arrow`, `Fuaran.Core.Query`) is
a **first-class, stability-critical member of the substrate**, not an example or a reference sketch —
its public surface carries the same stability commitment as the witness spine, and its cross-host semantics
are **conformance-certified**, not asserted. Stable surfaces:

- **The columnar model + wire codec** — the fixed Arrow scalar set (`int` / `float` / `bool` / `string`
  / `date` / `timestamp`, from `0.33.0` the exact `decimal`, and from `0.48.0` the exact `int64`, Phase 893), the validity-mask null model, and `ColumnCodec`'s decode envelope (`ColumnError`, whose cases are stated in the type alone)
  are the cross-host contract: two hosts encode a column to byte-identical wire (same null / coercion /
  ordering / **canonical-float** semantics — floats route through `Wire.FloatLayout.canonical`, certified
  by `Conformance.canonicalFloatLaws`). Changing the scalar set, the null model, the codec envelope, or
  a coercion/widening rule is a **major** bump. Since `0.39.0` (Phase 514, DECISIONS.md D178) `ColumnCodec.readCell` / `writeCell` read and write ONE value exactly as decode and encode do at a present row of a column of its type (a predicate's literal and a query argument are carried by them), and what each scalar type does with a value is one internal row per type (`TypeOps`) every per-column walk reads; a one-cell reader or writer that answers other than the codec is breaking. Since `0.48.0` (Phase 893) an `int64` crosses as the JSON string of its canonical digits and is never read from a JSON number; `int` widens into `int64` and `int64` into `decimal`, and neither widens to or from `float`. Reading an `int64` from a JSON number, or adding a widening to or from it, is breaking. Since `0.50.0` (Phase 827, DECISIONS.md D328) a decimal holds at most `DecimalText.maxDigits`, 4,096, digits of its canonical text, and one past it is refused as text that is not decimal; the number is every host's, and moving it either way is breaking.
- **The typed column storage (Phase 417, `0.37.0`)** — a `Column` is `{ Name; Data }`, its `Data` one
  case of `ColumnData` per column type, each an opaque immutable `Vector<'T>` of values beside a
  `Validity` (Phase 420: `AllValid`, holding no mask, for a column with no absent row, or a `Mask` of one
  `bool` per row), and its `Type` the case the storage carries, so a column cannot disagree with its own
  storage and a present cell is always of its column's type (`Column.ofCells` refuses one that is
  not, as the `TypeMismatch` `Table.validate` named for it before). Three promises ride the storage:
  **the wire is untouched** — every column the codec carried as a `Cell list` encodes to the same bytes
  and decodes to the same table, held by the corpus families; **equality is cell equality** — two
  columns of one type are equal exactly when their MATERIALISED masks agree (`AllValid` reads as the
  all-true mask of the column's length, so it equals a hand-built all-true `Mask` of that length and
  nothing else) and `Cell.compare` answers `Some 0` at every present row, every NaN one value and `-0.0` equal to `0.0`, on every host, held by
  `Conformance.columnVectorLaws`; and **a vector never changes after construction** — no public member
  of `Vector` writes, `Vector.ofArray` copies, `Vector.adopt` takes ownership of an array the caller
  promises not to touch again, `Vector.slice` is a view, and `Vector.Unsafe.borrow` is the one route to
  the backing array, under the rule that the borrower does not write (the next entry states that
  contract in full). **A null-free column holds no mask (Phase 420)**: the normalising constructors —
  `Validity.ofArray`, `ofList`, `ofVector`, and through them `Column.ofCells` and decode — answer
  `AllValid` exactly when no row is absent, `Column.mask` / `Validity.toMask` materialise the mask on
  request, and the wire writes the same all-true validity array it always did; the typed builders
  hold the `Validity` they are handed as given. The shape of `Validity` is stable from `0.37.0`:
  adding a third case is **major**. **Temporal columns are integers (Phase 422, DECISIONS.md D143)**:
  `Dates` holds `int32` days since 1970-01-01, and `Timestamps` a `TimeUnit`, integer-valued `float64`
  epoch seconds and, for a sub-second unit, an `int32` fraction scaled to the unit (`None` reading as
  every fraction zero, compared materialised as a mask is); `ColumnType.TimestampType` carries the
  unit, `timestamp` is the seconds tag and `timestamp_ms` / `_us` / `_ns` the others, and a coarser unit
  widens into a finer one. The canonical instant text is the MINIMAL one — one text per instant
  whatever unit holds it — and `Cell.compare` orders timestamps chronologically. Stable from `0.37.0`:
  the two cases' shapes, the unit's four cases and their tags, and the text and order rules; a fifth
  unit, or a change to the text or the order, is **major**. No .NET date type is storage: `DateOnly`
  and `DateTimeOffset` are edge accessors, absent under Fable.
- **The schema field (Phase 427, `0.37.0`, DECISIONS.md D144)** — a schema entry is an opaque `Field`:
  a name, a type and the metadata that says what the column means — an optional `UnitOfMeasure`, a
  label, a description and an extension map of namespaced keys to strings — built through
  `Field.create` and the `Field.with…` builders and read through its properties; `Schema` is
  `Field list`. **Guaranteed:** the representation is internal, so a new metadata member is a new
  builder and property, never a break; metadata is part of a field's identity (equality is structural
  over every member; `Schema.fingerprint` moves with it and is unchanged over a schema without it);
  metadata is not storage (`Table.validate` reads none of it, a `Column` carries its name and storage
  only, and `Table.tryField` reads a column's field by name); the wire writes the members a field states
  and no other — `unit` as the unit's canonical text, `label`, `description`, `ext` — so a table, a
  delta or a declaration without metadata encodes to the bytes it did before; decode reads a parseable
  unit spelling to the unit and refuses one the algebra does not parse, naming the column; the delta
  reports a metadata change as `Amended` beside a retype and replays it; and `Schema.classify` reads a
  stated unit replaced or withdrawn on a depended-on column as `Breaking`, a label or description change
  as compatible, and an extension change as `Unknown`. Core never interprets an extension member.
  Stable from `0.37.0`: the member names on the wire, the absent-when-unstated rule, the fingerprint's
  pre-image, and the `FieldChange` cases and their `amended` spellings; a new metadata member is
  **additive** (a new builder, property, wire member and `FieldChange` case), and a change to any of the
  above is **major**.
- **The ownership contract of `Vector` (Phase 418, `0.37.0`)** — the type is the contract, not a convention over arrays. **Guaranteed:** no public member of `Vector<'T>`, of the `Vector` module or of the column layer writes into a vector's storage, so a vector's contents never change after construction except through an array its builder handed over with `Vector.adopt` or one lent by `Vector.Unsafe.borrow`. Every other constructor copies what it is handed (`ofArray`, `ofList`, `ofSeq`, `init`, `map`, `mapi`, `Validity.ofArray`, `Validity.ofList`) or builds a fresh array it keeps — `Validity.ofVector` and the `Mask` case hold the vector they are handed, as the typed builders hold theirs; `toArray` answers a copy; and `Vector.slice` is a VIEW, the same storage under a new range, never a copy — so two holders of a column, and a column and its slices, share one array, which is what makes a column cheap to pass, slice and cache. **What `adopt` hands the caller:** the zero-copy route from an array it has just built, and the obligation to touch that array no more — from the call the array is the vector's. **What `Unsafe.borrow` hands the caller:** the backing array itself, with the `Offset` and `Length` the vector occupies in it (the array may hold other views' elements outside that range), for interop that needs a raw typed array — and the obligation not to write through it, inside the range or outside it. Both names say so, and so do both doc comments. A broken obligation is invisible to the type, so it is **certified, not assumed**: `Conformance.columnOwnershipLaws` hands a consumer's operation the kit's sample (a column of every type, nulls drawn — `AllValid` where the draw left no row absent, a `Mask` otherwise — and two columns that are adjacent views of one array and one mask), and `Conformance.columnOwnershipLawsWith` the columns the consumer draws itself; each fingerprints every column (SHA-256 over every element in its range, an absent row's element included, and over its mask — an `AllValid` column holds none to write into) before the operation and after it, and fails naming the column — position, name, type — whose values or mask moved. Core runs it over its own column reads, and a write through a borrow reds it, on .NET and under Fable (the family is compiled on both pipelines and uses no host-specific API). One write the fingerprint does not see, by design: one NaN over another, because a NaN's payload is not portable across hosts. The contract is NOT an F* theorem — the models carry no mutation — and changing it (a public member that writes, a `slice` that copies, a second route to the backing array) is a **major** bump.
- **A `Vector<bool>` under Fable, and what it lends (Phase 431, `0.37.0`, DECISIONS.md D145)** — .NET is unchanged. **Guaranteed under Fable:** a non-empty vector of booleans (every bool column's values, every `Mask`) is PACKED in a `Uint8ClampedArray`, `1`/`0`, a byte a row; every constructor packs, `adopt` included (its one copy, unobservable to a caller keeping its promise); every read answers a boolean, so `v[i] = true` holds on both hosts; and `Unsafe.borrow` lends the packed array itself, no copy, seen by every holder when written. Its elements are `1`/`0` under a `bool[]` type: read one as a CONDITION (`if a[i] then`), never as a value. Held by `columnVectorLaws` law 3 over a bool vector and the ownership go-reds; changing the representation or what `borrow` lends is **major**.
- **`Column.ofTimestamps` refuses what its text cannot spell (Phase 431, `0.37.0`, D145.6)** — it raises `System.ArgumentException`, naming column, row, second and fraction, wherever `Table.validate`'s timestamp clause would refuse (a fraction outside `[0, scale)`, a second not whole or not in `0000`..`9999`, a fraction vector of another length), because such a row renders ANOTHER instant's text; the public `Timestamps` case still checks nothing. Widening the refusal is **major**.
- **The Apache Arrow IPC stream codec (`Fuaran.Core.Column.Arrow`, Phase 913, `0.49.1`, DECISIONS.md D321)** — a total, dependency-free Apache Arrow IPC `MetadataVersion.V5` stream reader and writer over `Fuaran.Core.Column`, additive on the `0.49.1` draft. **Guaranteed:** encode emits 64-byte-aligned encapsulated `Schema`, optional `DictionaryBatch` and `RecordBatch` frames terminated by `[0xFFFFFFFF, 0x00000000]`, mapping all eleven `ColumnType` tags (`Int(32, true)`, `Int(64, true)`, `FloatingPoint(DOUBLE)`, `Bool` LSB-first bitmap, `Utf8` and dictionary-encoded `Utf8`, `Date(DAY)`, `Timestamp(unit, "UTC")` with floor-divided signed `int64` ticks, and `Decimal(38, S, 128)` at the minimal uniform non-negative scale `S <= 38`), LSB-first validity bitmaps (`AllValid` omitted as a 0-byte descriptor), and bijective `Field` metadata (`fuaran:unit`, `fuaran:label`, `fuaran:description`, `fuaran:ext:` prefix escaping, and verbatim custom keys); decode validates continuation markers, FlatBuffers bounds, alignment, non-overlapping body buffers, row/byte budgets (`ArrowReadOptions`), monotonic string offsets, strict RFC 3629 UTF-8, dictionary indices and canonical scalar ranges before slicing `ReadOnlyMemory<byte>` views (`ArrowIpc.readStreamView`) or adopting `Table` vectors (`ArrowIpc.readStream`, `ArrowIpc.readStreamBytes`), returning typed `ArrowDecodeError` refusals and never throwing on untrusted bytes. Golden streams and refusal frames are pinned in [`conformance/arrow/`](conformance/arrow/arrow-ipc.json). Changing an Arrow type mapping, the `Field` metadata keys, the zero-copy view contract or a closed error union is **major**; adding a supported Arrow type or option is **additive**.
- **`Query`** — the data-acquisition seam + its invocation key (also `canonicalFloat`-routed) are
  certified by `Conformance.queryLaws`. **Since `0.44.0` (Phase 685, DECISIONS.md D264, breaking):** the declaration's writer (`QueryCodec.encode`), the read's identity (`Query.invocationKey`, `invocationKeyPage`, `invocationPreimage`) and `Query.grant` take only an `AdmittedQuery`, which `QueryRegistry.admit` alone makes from a declaration and the declaration reader, `tryFind` and `enumerate` answer, so no declaration the gate refuses is written or keyed. **Since `0.44.0` (Phase 688, DECISIONS.md D266):** the gate refuses an embedded table `Table.validate` refuses, `IllFormedSource` at `source`, before the parameters, and an admitted declaration's text reads back as it up to the column codec's normal form (an embedded table's columns in schema order). `TimeoutMs` and `PageSize` are a `PositiveInt` (`PositiveInt.tryCreate`), and the reader refuses one that is not positive `OutOfRange` at its member. `QuerySeamCodec.encodeColumnPredicate` is internal, its readers public. A `PredicateNotHonoured` a dispatch raises names one of the declaration's own predicates, any other being the resolver's `ExecutionFailed`; the query-error writer stays total for an error built by hand, and what such a document reads back as is not promised. **Since `0.44.0` (Phase 692, DECISIONS.md D267, internal):** every dispatch verb refuses a resolver's rows `Table.validate` refuses, `ExecutionFailed` naming the column layer's reason, and a captured dispatch journals such rows as the refusal, never as a completion; the result's writers stay total, a page a dispatch answered reads back as itself with its rows in schema order, and a page built by hand whose rows `Table.validate` refuses may read back as other rows or be refused. **Since `0.44.0` (Phase 695, DECISIONS.md D268, additive):** a capture a captured verb left open under `Pending` is settled with `QueryRegistry.settleCaptured`, which takes the invocation the ticket was issued for and an answer that is a result or a typed resolver fault, refuses `NotAttempted` with the journal unmoved a ticket whose key is not that invocation's, arguments the declaration's parameters refuse and a deterministic declaration, and puts the answer through the step a dispatch puts its resolver's answer through. So every entry the seam's own verbs settle, at the dispatch or through `settleCaptured`, reads back as what was settled, to the column codec's normal form, or as the refusal a dispatch of the invocation answers: the settlement record carries the phase and the value a dispatch answered at once journals, the replay of each invocation answers what it answers over that journal, and the whole journal is that journal byte for byte when nothing is journalled between the attempt and the settlement. An entry settled through the generic `KeyedCapture.settleEffectKeyed` is under the writers' contract, and a reason it records replays as whatever query-error document its text spells. Moving any of these is breaking.

A domain that ships a `Transform` evaluator / `Query` provider runs `transformLaws` / `queryLaws`
alongside its base witness certification; a host in another language re-implements the codec + these
laws against this section, exactly as it does the witness surface.

**Three incremental-eval surfaces (Phase 34 columnar ∥ Phase 62 capability ∥ Phase 68 tree-level).** The
compute strand carries three dirty-aware re-evaluation paths sharing one discipline — the incremental
result is **byte-identical to a full eval over the same inputs** (certified, not asserted):
`DataFrame.evalFrom` (columnar, change-relevance reuse, `Conformance.incrementalLaws`, Phase 34);
`CapabilityPipeline.evalFrom` (the capability-DAG, re-invoke only the downstream-of-change nodes,
`Conformance.capabilityPipelineIncrementalLaws`, Phase 62); and `Fuaran.Core.Propagation.evalFrom` (a
typed domain tree with declared id-addressed bindings — the minimal dirty set from a value change or a
structural `SkeletonOp` (Phase 68) drives a dirty-subgraph recompute in dependency order, reusing clean
nodes, `Conformance.propagationEvalLaws`, Phase 69). `Propagation.eval` is the reference full evaluator
the tree-level `evalFrom` is certified against — Core walks the acyclic nodes in dependency order and
returns cyclic SCCs as data (`EvalOutcome.Cyclic`, the `#CALC!` posture; the iterative upgrade is the
`office`/Calc convergence work), the host supplies the injected `evalNode` (GP6 — no evaluator in Core).
**On the tree-level path the declared reads are ENFORCED, not assumed (Phase 209):** the resolver
`evalNode` is handed answers for `deps[id]` and for nothing else, and a read outside that set is the
typed `EvalUndeclaredRead` naming the node and the read — so the byte-identity above is a property of
the driver rather than a clause the host has to keep. A host re-implementing this path implements the
restriction too. The first two are keyed on the same content-addressing discipline (the Phase-49 `applyMemo` /
Phase-27 capture keys). `CapabilityPipeline.eval` is the reference evaluator the capability path is
certified against — Core supplies the DAG plumbing (topological walk + `FromNode` edge resolution), the
host supplies the node `body`. A dirty non-deterministic node re-invokes (or replays from its Phase-27
capture); a clean node reuses its prior value, so incrementality never serves a stale effect result (the
Phase-53 effect-honesty gate on the dirty path).

**`Fuaran.Core.Propagation` owns no evaluator (GP6).** The new package (added Phase 68) computes *what is
stale* — the dependency structure, the cycle enumeration, and the dirty `Set` — and returns it as data;
the actual re-evaluation stays domain-side. The dependency relation is a per-call `readsOf` function, not
a witness field (GP2); staleness is a returned `Set`, not a stored flag. Its public surface (`dependencyMap`
/ `sort` / `cycleThrough` / `dirtyFromChangedIds` / `touchedBy` / `dirtyFromOp`; the `staleSet` alias left at `0.37.0`)
is FSharp.Core-only + Fable-clean and carries the same within-a-major additive-growth commitment as the rest of the
substrate. Since `0.39.0` `Fuaran.Core.Function` depends on it (Phase 510, D173; a package edge, so this package is in every
`Function` consumer's graph): the pipeline's dirty set IS `dirtyFromChangedIds (CapabilityPipeline.dependencyMap p)` — the `dirtySet` forward left on the same cut (Phase 544, breaking).

### The unit algebra (`Fuaran.Core.Unit`, Phase 426, `0.37.0`)

`Fuaran.Core.Unit` is a unit as a runtime VALUE — the dimension algebra over a stated UCUM subset and
ISO 4217 currencies, [docs/units.md](docs/units.md) — and from `0.37.0` it is a stability-critical
member of the substrate: the schema field carries one (Phase 427), so the algebra's answers are part of
the column wire's meaning. **Guaranteed:** `UnitOfMeasure` is held in one canonical form and
`Unit.render` writes ONE text per unit, which `Unit.parse` reads back (`parse (render u) = u`); identity
is the canonical atom product, not the denotation (`km/h` and `m/s` are different, compatible units with
the exact factor `5/18`; `N` and `kg.m/s2` differ with the factor `1`); `mul`, `div` and `pow` are total
over the type and raise only past the `int32` exponent range; `compatible` and `conversionFactor` read the
denotation, and the factor is an exact rational (`Ratio`, lowest terms); a refusal is one of the eight
`UnitRefusal` cases, naming the token and its zero-based position; affine and logarithmic units
(`Cel`, `[degF]`, `B`, `Np`, …) are refused as `NonRatioUnit`, so every unit the type holds is a ratio
scale and the algebra is total over it. The ADMITTED VOCABULARY — the atoms and their factors in
`docs/units.md`'s table, the twenty prefixes, the currency shape — is the contract: adding an atom,
a prefix or an alias is **additive** (a text that was refused now parses; no text that parsed changes
its unit or its text); changing an atom's factor, its dimension, which atoms take a prefix, the
canonical text of any unit, or the refusal class of any text is **major**. The package takes no
project reference and is FSharp.Core-only, which is also guaranteed: a consumer that needs units without
columns takes only it, and `Fuaran.Core.Column` depends on it, never the reverse.

### Public because a sibling Core package calls it (`0.19.0`)

`Fuaran.Core.*` is twenty-one packable assemblies. Between them it grants `InternalsVisibleTo` in exactly seven
declarations — `Fuaran.Core.Text` to `Fuaran.Core.Tree`, `Fuaran.Core.Wire`, `Fuaran.Core.Idl`
and `Fuaran.Core.Conformance` (the digest's constructor and the xorshift32 kernel, Phase 531), `Fuaran.Core.Function` to
`Fuaran.Core.Query`, `Fuaran.Core.Idl` to `Fuaran.Core.Idl.Codegen`, and `Fuaran.Core.Wire` to `Fuaran.Core.Conformance` — each read only from a `NoInlining` boundary (D129); the six
further declarations, `Fuaran.Core.Idl.Cli`, `Fuaran.Core.Conformance`, (Phase 511) `Fuaran.Core.Idl.Codegen`, (Phase 552) `Fuaran.Core.Relation` and (Phase 781) `Fuaran.Core.Text` to the test project and (Phase 532) `Fuaran.Core.Conformance` to the fixtures library the test project and the tool share, grant nothing a consumer reaches.
Everywhere else a function one Core package needs from another has to be public — `internal` cannot
express it. Three members are exactly that and nothing else: no caller outside these packages, no test, and until
`0.19.0` no document saying why they were public. A reading that classifies surface by caller count
therefore takes each for dead and reaches for a narrowing that would not compile. They are contracts:

- **`Fuaran.Core.FunctionRegistryModule.narrow`** — the content-pack currying
  `Fuaran.Core.Conformance` builds its samples with.
- **`Fuaran.Core.Memo.isMemoisable`** — the memo-soundness law asks it the same question the memo
  gate asks, which is the whole point of that law.
- **`Fuaran.Core.Idl.ProposalModule.touchedKinds`** — `Fuaran.Core.Idl.Codegen` reads it when
  reporting which kinds a proposal delta reaches.

Public here is a consequence of the package split, not an invitation. They carry the ordinary
breaking-change terms above; nothing in this entry promotes them to a documented extension point.

### Members the other language hosts mirror name for name (`0.19.0`)

Three members are re-implemented under the same name by the TypeScript and Go reference
implementations. Those hosts do not call the F#; the F# is the reference they must agree with. So a
rename, or a change to what one of these returns, is a cross-host divergence to be landed in every
host in the same change-set — whatever the caller count in this repository says.

- **`Fuaran.Core.CapabilityPipelineModule.nodeInvocationKey`** — a pipeline node's invocation key.
- **`Fuaran.Core.Idl.Sanitize.sanitizeUrlOrBlank`** — the URL sanitiser. Its RESULT is the contract:
  a divergence here is a security divergence, not a cosmetic one.
- **`Fuaran.Core.Conformance.capabilityLaws`** — the capability law family a host certifies against.

## Witness-record field freeze (the 1.0 contract)

The eighteen public witness records (`IdWitness`, `NodeWitness`, `StreamWitness`, `ArtifactWitness`, `AiSurfaceWitness`, `ProjectionWitness`,
since Phase 330 the six conformance-kit inputs `CapabilitySeamWitness`, `QuerySeamWitness`, `CapabilityPipelineWitness`, `ConstructWitness`,
`KeyedWitness`, `EvaluatorWitness`, since Phase 313 `RefWitness`, since Phase 298 `ObserverWitness`, since Phase 349 `SanitizeWitness`, since
Phase 318 `GuardedSurfaceWitness` and since Phase 643 `StateAwareGuardedWitness` — the guarded witness's state-aware form, composed beside it
with `StateAwareGuardedWitness.ofGuarded` as the lift and the `Proposals.…GuardedIn` verbs over it, additive, D254 — and since Phase 714 `EmissionSurfaceWitness`,
the AI surface composed with the codec its emissions are read by, D282 — each frozen at birth) are **plain records**: adding a field is a compile-break for *every* adopter's construction site, with no
gradual-migration path. At `1.0` their field sets **freeze**. (The freeze originally named only the
four base records; `AiSurfaceWitness` and `ProjectionWitness` are equally public, equally
adopter-constructed, and carry the same blast radius — an unpinned public witness is exactly the gap
the freeze exists to close, so they are frozen on the same terms. The six conformance-kit inputs
joined at Phase 330 on the same argument: a domain builds each one by name, exactly as it builds a
core witness, so a field added to one breaks every adopter that runs its family — and `KeyedWitness`
is read by the apply path besides, since Phase 286.) This is a safe commitment, not a
gamble: the adoption cycle exercised the surface across eight structurally-distinct domains — a
prose/section tree, a heterogeneous spreadsheet model, a CAD feature tree, a belief-bearing world
graph, the UI tree, a derived legal-drafting domain, a slide deck, and a music score — spanning both
id shapes (string and Guid), every state shape (homogeneous tree / heterogeneous layers / graph),
every op posture (own op-stream / base-domain op-stream via projection / no op layer yet), and the
non-equality-state case. Each of the last five adopters needed **zero** additive witness surface. The
surface has saturated; the freeze records that.

**How a genuinely-new post-1.0 capability evolves — compose, never grow.** The evolution path is
already in the design: `ArtifactWitness` does **not** add fields to `NodeWitness`/`IdWitness`; it
*embeds* them (`{ Tree: NodeWitness<…>; IdW: IdWitness<…>; Holes; Effect; Bind }`) and carries the
extra accessors itself. Any future generic layer that needs more domain accessors follows that
precedent: it introduces a **new composing witness record** that embeds the frozen ones plus its own
fields. Existing adopters that don't use the new layer construct nothing new and never break; adopters
that opt in construct the new record once. This keeps Core's evolution *additive at the type level*
without a flag-day.

**`WitnessV2` + bridge is the last resort, not the default.** A versioned record
(`NodeWitnessV2` + a `NodeWitness -> NodeWitnessV2` bridge, both maintained for a deprecation window)
is reserved for the case where a *frozen* witness is found fundamentally insufficient — not merely
"a new layer wants more," which composition already covers. That is a major-version event and must be
justified against why composition could not express it.

**Enforcement.** New `Fuaran.Core.*` code that adds a field to any of the eighteen frozen records is a
review-blocking regression (the same class as introducing a concrete node type, per *The load-bearing
invariant* above). The mechanical backstop is the law family **`Conformance.witnessSurfaceLaws`**
(Phase 232), which this repository's suite runs on every gate: one law per frozen record, holding
its field set — read by reflection from the compiled record — equal to the pinned list in
`Conformance.frozenWitnessFields` **by name and in declaration order**, and one more law holding
that every public record named `…Witness` in the Fuaran.Core assemblies the kit references is
either frozen there or declared outside the freeze, with its reason, in
`Conformance.unfrozenWitnesses` (empty since Phase 330, which froze the six conformance-kit inputs
Phase 232 had declared there; the list and the law that reads it stay, so a witness added before
`1.0` is still classified by the commit that adds it). A field added,
removed, renamed or reordered on a frozen record turns the gate red **by the record's name**, and
regenerating the `api/` baseline does not turn it green. A domain can run the same family at its
own pin bump to certify that the Core it compiled against carries the frozen shape.

**The opt-out for a deliberate widening before `1.0`.** Until the `1.0` cut, a frozen record may
grow only as a deliberate, named act, never as a regenerated baseline: (1) edit the record's entry
in `Conformance.frozenWitnessFields` to the new field list — the law stays red until you do, and
that edit is the act a reviewer sees in the diff; (2) in the SAME commit, add an entry to the
open draft slot's ledger file naming the record, the field, the class the surface gate reports
(`record-widening`), and why composition — a new witness record that EMBEDS the frozen one — could
not express it; (3) regenerate the `api/` baselines. Extending the freeze to a record now declared
outside it is the same act in reverse: move it from `unfrozenWitnesses` to `frozenWitnessFields`
with an entry in the draft slot's ledger file. From `1.0` there is no widening route: a frozen witness does not grow, and the
`WitnessV2` path above is the only one.

## Digest changes

Content-hash digests are in-memory fingerprints (FNV-1a; not cryptographic), not a wire format —
but a domain that *persists* a digest as a content-address should note one-time changes here.

- **`Tree.encodeHash` (Phase 11, `0.0.1-alpha.7`):** the fold now separates adjacent per-node
  encodings with the `U+0001` byte `contentHash` already used, instead of `""`. This fixes a
  boundary collision (`["ab";"c"]` and `["a";"bc"]` previously hashed equal) and aligns the code
  with its docstring. **`encodeHash` digests therefore change once**; `contentHash` digests are
  unchanged (same separator byte, now via the shared `hashSep` constant).
- **`Validator.canonicalCodes` (Phase 25, `0.0.1-alpha.8`):** the cross-host parity projection now
  joins sorted codes with the `U+0001` byte instead of `,`, so a code containing the separator can
  no longer alias. **The projected string changes once**; defect codes are stable identifiers, so a
  host that persisted the old `,`-joined parity string should re-derive it.
- **FNV-1a everywhere in the spine (`0.6.0`) — a ONE-SIDED change, and the asymmetry is the whole
  of it.** The multiply now goes through a split-half 32-bit form so the function computes true
  32-bit FNV-1a on both pipelines. **On .NET nothing changes**: every digest, content-address,
  chain hash and staleness stamp minted by a .NET process is byte-for-byte what it was, which is
  the constraint the fix was built to satisfy, and the pinned vectors enforce it. **Under Fable
  every value changes**, because the pre-`0.6.0` transpiled multiply overflowed 2^53 and was not
  FNV-1a at all. A host that persisted a JavaScript-minted FNV digest as a content-address must
  re-derive it from its source data. This is stated as a one-time digest change rather than a bug
  fix precisely because a caller cannot tell the two apart from the outside.

  **The surface is wider than `Hash.fnv1a`, and that is the part worth reading.** The spine shipped
  *six* copies of FNV-1a, inlined at various times so a package need not take a `Tree` dependency.
  Fixing only the canonical one would have left **`OpStream.defaultHash` — the op-stream chain
  hash — still divergent**, which is the exact harm the fix existed to prevent: two hosts replaying
  one log computing two different chains. All six are fixed in `0.6.0`. Three are now gone
  entirely (`Capability.invocationKey`, the pipeline node key, and `Query.invocationKey` call
  `Hash.fnv1a` directly — their packages already depended on `Tree`). Three remained by necessity —
  `Hash.fnv1a`, `OpStream`'s copy (standalone by DECISIONS D2) and `Column`'s (references only `Wire`), the copies checked against the canonical one by test and by probe. **Since `0.40.0`** (Phase 531, DECISIONS.md D199, breaking: one more package, and `Hash`, `Digest`, `IllFormedUtf16`, `EncodingProfile`, `Rendering` and their companions move assembly, namespace unchanged) both copies are gone, with the SHA-256, escape and string-grammar copies beside them: the new `Fuaran.Core.Text` kernel below `Tree`, `Wire` and `OpStream` carries the hash, the digest, the UTF-8 and UTF-16 rules, `JsonString` (the escape), `JsonSyntax` (the string-token and number grammar both JSON readers read by) and the profiles, and `Tree`, `Wire` and `OpStream` each reference it. No hash, escape, digest or JSONL position moves (the parity, escape and JSONL-grammar vectors are byte-identical); a consumer pinning one package restores the kernel beside it, and an op-stream-only consumer still restores no `Wire` and no `Tree`.
  Affected values: `Tree.contentHash`, `Tree.encodeHash`,
  `Tree.Index.fingerprintOf`, `Projection.digestOf`, `ContentPack.signatureFingerprint`,
  `Function.Memo` keys, `OpStream.defaultHash`, `Schema.fingerprint`, and both `invocationKey`s.

## Typed, attested provenance (fuaran#320, `0.0.1-alpha.13`)

The actor is a typed `Actor` (`Human of id | Agent of model * version * id`) **folded into the chain
hash** — a one-shot breaking hash-format bump (the canonical payload now encodes the actor as a JSON
object, not a bare string). Attribution is therefore part of the integrity chain: re-attributing an
op breaks `verifyChain` / `verifyDag` exactly as op-tampering does. The `Human` / `Agent` distinction
is the load-bearing accountability fact; an `Agent`'s `model` / `version` is a neutral attribution axis
a consumer may use for its own analytics or provenance reporting. A pre-320 bare-string stream migrates via `fromJsonlLegacyActor` + `rehash` under
`legacyActorConfig` (the fuaran#255 migration seam) — see the migration doc. **Cross-host break:** the
hash pre-image is a wire contract; the TS / Python / Fuaran.UI hosts must adopt the same typed-actor
object + field ordering in the same release or chains diverge (the Fuaran.UI op-record fold is
coordinated with the fuaran#319 wire-versioning work).

An optional **`IAttestationSink`** signs chain checkpoints — the head at a commit / publish boundary
(O(commits), not O(ops); the hash-chain attests the whole prefix). The default `noAttestation` is a
no-op, so signing is opt-in and the un-attested path is unchanged; an enterprise host plugs in
KMS / HSM signing behind the seam (Core stays FSharp.Core-only + Fable-clean — the crypto lives
host-side). **Replay-as-provenance:** a state is provably the deterministic replay of its attested
op log / op-DAG, and a signed head + replay is independently re-verifiable (integrity → attestation →
deterministic replay), falsified by any op- or actor-tamper. Since `0.50.0` what is signed is under SHA-256 and the
record names it ("Hash-chain integrity posture" below).

## Attributed-stream lift — "who did what" without a witness seam (Phase 81)

`Attributed.liftWitness : StreamWitness<'Op,…> -> StreamWitness<Attributed<'Op>,…>` gives every
appended op actor / session / turn / timestamp provenance for agent-fleet accountability — as a **derived
lift over the existing three-seam `StreamWitness`, not a new witness field.** This is deliberate: the
per-op witness-metadata seam (adoption fork **F8**) was rejected and **stays rejected** — the lift
*wraps*, it does not seam. `Attributed<'Op>` is a plain envelope record (`Actor` / `Session` opaque host
strings, optional `Turn`, `At` timestamp, wrapped `Op`); the lift's `Apply` delegates to the inner reducer
on `.Op` (attribution is provenance, never state), and `Encode`/`Decode` wrap the inner op codec in a
camelCase `{"actor":…,"session":…,"turn":…,"at":…,"op":<inner>}` envelope.

- **The chain covers attribution for free.** The envelope rides *inside* the chained op's wire encoding,
  which the hash chain already folds over — so re-attributing a chained op breaks `verifyChain` exactly as
  op-tampering does, with **no change to the `OpStream` surface** and `verifyChain` unchanged.
- **Timestamp-as-data (Phase 27 discipline).** `At` is a host-supplied string carried as data — **Core
  never reads a clock**; `""` means unstamped.
- **Identity is host-side vocabulary.** `Actor` / `Session` are opaque strings — Core owns no identity
  model and stores exactly what the host supplies. This is a **distinct axis** from the chain-level typed
  `Actor` DU folded into `OpRecord` (fuaran#320, `0.0.1-alpha.13`): that names the *appender* in the chain payload; the
  `Attributed` envelope carries per-op session/turn provenance *inside the op* via the lift. Both end up
  hash-covered.
- **Additive + Fable-clean (GP2/GP3).** No new witness field; unattributed streams and their codecs are
  byte-unchanged (the inner op is embedded verbatim). Encode is hand-rolled canonical JSON, decode reuses
  the self-contained JSONL scanner, so encode AND decode are Fable-clean. `Conformance.attributedLaws`
  certifies replay-preservation, chain-covers-attribution (tamper), and envelope round-trip; `byActor` /
  `bySession` are pure projection folds.

**Attested provenance is now a conformance-certified claim (Phase 60).**
`Conformance.attestationLawsAt` is a seed-replayable law kit a domain (or host) runs against its
`StreamWitness` + sink to prove the three-stage guarantee end-to-end: **checkpoint round-trip** (a
signed head verifies against its chain), **prefix attestation** (one signature is bound to the whole
prefix its head folds — O(commits)), **replay-equivalence** (the attested log replays to exactly the
state the head was taken over), and **falsification** — an op-tamper AND an actor-re-attribution,
*each rehashed so `verifyChain` re-accepts the forged chain*, are still caught by `verifyAttestation`
(the head moved; the signature covers only the original). That last property is precisely what
attestation adds over a bare hash chain (a re-hashed forgery cannot be re-signed without the host
key). Since `0.50.0` the kit mints under `sha256`, so a run handed any other `HashFn` fails its round
trip, with the refusal as the reason. The `noAttestation` default satisfies the kit **vacuously**
(`Conformance.noAttestationVacuityLaws`): `Sign ⇒ None`, `Verify ⇒ false`, and the chain is unchanged
— so adopting the seam never forces a sink on a host. The crypto stays host-side (GP3); the kit
self-proves green in-repo against the reference witness with a keyed FNV/HMAC-style stand-in sink.

## Hash-chain integrity posture

The op-stream (`OpRecord`) and op-DAG (`DagNode`) chains are **tamper-evident against accidental
corruption**, not against a motivated adversary, *with the default hash*. Since fuaran#320 (`0.0.1-alpha.13`) the
typed actor is inside the hash, so attribution tampering is detected on the same footing as op tampering. `OpStream.defaultHash` is
FNV-1a — fast, portable, Fable-clean, and **not cryptographic**: anyone who edits a record can
recompute the whole chain. `verifyChain` / `verifyDag` detect reordering, a dropped link, or a bit
flip, and `verifyDag` a cycle, under any `HashFn` (Phase 824); they do **not** detect a re-hashed
forgery under FNV-1a. For adversarial tamper-evidence,
supply a cryptographic `HashFn` (e.g. SHA-256) at the host boundary — the `HashFn` seam is pluggable
for exactly this, and cross-host parity holds as long as both hosts use the same one.

**Which paths require a cryptographic digest (Phase 765, DECISIONS.md D302.1, D326).** The ones a signature pins do: an
attestation of a head (`Attestation.attestHead`, `attestHeadAs`, `Dag.attestHead`) and a descriptor's seal
(`AttestationDescriptor.seal`, `Attestation.ofDescriptor`) refuse the chain hash named `fnv1a-32`, because another chain
that lands on a signed 32-bit head is found in under a second. A chain, a snapshot, a capture journal or a DAG that nothing
signs does not, and the default stays: a forger who can write every record rewrites the chain end to end under SHA-256 as
cheaply as under FNV-1a, so a stronger digest buys nothing there. A record attested under the default hash before
`0.50.0` still verifies, through the verbs that take a `HashFn` and through the ones whose name ends in
`AcceptingLegacyHash`; it says that a key signed the head, and not that these are the records it signed.

**The supply-your-own-crypto contract is conformance-certified (Phase 65).** `Conformance.hashFnLaws`
certifies, over a seed-replayable sample under the SUPPLIED `HashFn`, that a chain hash is a pure
function of the canonical wire pre-image: **determinism** (the same op sequence hashes identically
across builds), **pre-image parity** (an incremental `append` build and a bulk reforge of the same
`(seq, actor, op)` pre-images agree hash-for-hash — the cross-host-parity foundation: two hosts on the
same `HashFn` + same pre-image get byte-identical chains), and **tamper-detection** (reorder / drop /
bit-flip caught by `verifyChain`). Until Phase 302 this read "under *any* supplied `HashFn`", and a
constant `HashFn` passed: those three tampers are caught before the hash is consulted. Since Phase 302
the family also builds the three arms that need the hash itself — an op replaced with its seq, prev and
stored hash kept, the forgery re-minted end to end (the head must move), and two envelopes differing
only in their op under one prev hash (they must hash apart) — so a `HashFn` that cannot tell ops apart
is RED, and the family is not a certificate for any `HashFn` whatever. The crypto posture itself is pinned by
`Conformance.hashFnAdversarialLaws`: a collision-resistant `HashFn` admits **no** pre-image collision
within the search budget (a re-hashed forgery cannot land a chosen head, so it is caught), whereas the
32-bit default FNV-1a **does** — the documented forgery primitive, asserted so a silent widening of the
default would be flagged as a posture regression. The adversarial branch uses a wide, test-side
stand-in that models collision resistance in-budget, so the law certifies the *contract* rather than
any particular digest.

**A cryptographic digest now ships in Core (`0.5.0`), and the default is deliberately unchanged.**
`Hash.sha256Hex` / `Hash.sha256Bytes` are a pinned pure FIPS 180-4 SHA-256 — FSharp.Core-only and
Fable-clean, so a digest taken by a server verifies in a browser. What moved is availability, not
posture: `OpStream.defaultHash` is still FNV-1a, because changing it would silently invalidate every
persisted chain in every domain, and a host that wants adversarial tamper-evidence still supplies
`Hash.sha256Hex` through the `HashFn` seam as an explicit act. The two are separately named for that
reason — a **cache fingerprint** (`fnv1a`: staleness stamps, bounded-escape content hashes, where
nobody gains by forging) and a **crypto digest** (`sha256*`: anything that becomes a signed head or a
record a dispute is read from), never interchanged.

**BOTH hashes are now certified .NET/Fable value-identical, and both were measured rather than
assumed (`sha256*` at `0.5.0`, `fnv1a` at `0.6.0`).** Compiling the two pipelines against the same
corpus — including the one-million-`a` vector — gives byte-identical SHA-256 on both, which is what
the masked add in its inner loop exists for. **`fnv1a` did not agree until `0.6.0`**, and the way
that was found is the part worth keeping: the `0.5.0` probe measured it as a by-product and reported
`fnv1a "a"` as `e40c292c` on .NET but `e40c2930` under Fable, because `h * 16777619u` transpiled to a
plain JS multiply whose product passes 2^53 — precision lost inside the operation, where a trailing
mask cannot reach it. `0.6.0` routes the multiply through a split-half 32-bit form that never builds
a product above 2^32, and a re-run of the same probe over a 124-entry corpus is byte-identical on
both pipelines.

**The .NET values did not move, and that was the constraint the fix was designed around** — the .NET
side is canonical, and `fnv1a` is folded into every stored content hash, so a change here would
invalidate persisted data rather than break a compile. The pinned vectors hold it to that
byte-for-byte. What moved is the transpiled side, which now agrees with .NET instead of disagreeing
with it. **A `fnv1a` value minted by a JavaScript host before `0.6.0` will not re-verify** — see the
migration note below.

**The Fable-compile gate cannot catch this class, and that has not changed** — it proves a construct
transpiles, not that it computes the same number, so nothing in the repo had reason to report the
divergence for as long as it existed. Two guards replace it, and neither is a compile: the `fnv1a`
vectors and an independent 64-bit reference comparison in `HashTests` pin the .NET half, and the
cross-pipeline half is the value leg ("The value leg" under Fable cleanliness), which runs
`ParityVectors` on both pipelines and byte-compares. Since Phase 217 that table carries the
124-entry corpus of the retired by-hand probe as its `hashSweep/*` rows — one column each for the
canonical `fnv1a`, `sha256Hex`, and the two deliberate copies in `OpStream` and `Column` — so one run
says both that a divergence exists and how far it reaches. Both guards were taken go-red before
being trusted: reintroducing the naive multiply was measured to leave the suite fully green while
120 of the 124 entries diverged. **Anyone touching either multiply-safe helper (`mul32`, `.+.`) runs
the value leg against a candidate pack** — `fuaran-dotnet`'s
`tests/core-fable/core-fable.ps1 -CoreVersion <v> -CoreFeed <folder>` — because a green .NET suite
is not evidence about the other pipeline, and nothing in THIS repository runs the transpiled side.

**Migration (`0.6.0`).** No action is needed for a value minted on .NET: those are unchanged, so
every persisted chain, content hash and staleness stamp written by a .NET process re-verifies
exactly as before. A value minted by a **JavaScript/Fable host** before `0.6.0` was never the true
FNV-1a of its input and will not re-verify under `0.6.0`; such a value must be re-minted from its
source data rather than carried across. Note that the pre-`0.6.0` guidance in this file was that
such a value must not be compared across pipelines at all, so it was never usable as a portable
identity — which is what makes re-minting a correction rather than a loss.

This reverses the earlier "no cryptographic hash ships in Core (GP3)" line, and the reason is worth
stating: GP3 asks that public surfaces stay FSharp.Core-only and Fable-clean, which this
implementation is — it is pure `uint32` arithmetic and compiles under the Fable gate like everything
else. What GP3 rules out is a *host-side* crypto dependency (`System.Security.Cryptography`, a keyed
MAC, a signer), and none of that is here. The previous line conflated "no crypto dependency" with "no
cryptographic algorithm", and the cost of that conflation was two domains each hand-porting the same
primitive, which is a divergence waiting for a patch that reaches one of them. Keys, signing and
attestation remain host-side behind the `IAttestationSink` seam, exactly as before.

Integrity is also **opt-in on load**: `Jsonl.read` / `Dag.fromJsonl` decode *structurally*
and do not verify — a tampered, dangling-parent, or cyclic input decodes to a clean `Ok`. Use
`fromJsonlVerified` (Phase 13; `Dag.loadLanesVerified` for lanes), which refuses all three, or verify
before trusting. Every load
answers a typed `StreamLoadFault` from `0.37.0`: a break first, then `Undecodable` ops (Phase 416, D146).

**Compaction reads the boundary, it does not check it — verify, then compact (Phase 227).**
`Snapshots.compact`, in either mode and under any config, reads the boundary record's hash
and TRUSTS it. The compacted stream verifies exactly when the original does only over a prefix that
was verified BEFORE it was discarded (`compact_preserves_verify` / `compact_verifies_iff_original`,
`proofs/Chain.fst`). A tamper in the prefix of an unverified stream survives compaction, verifies
across, and cannot be found once the prefix is gone. A host that compacts an unverified stream has
compacted whatever it was handed, so run `verifyChain` / `verifyChainWith cfg` first.

**A snapshot at sequence zero carries the configured genesis (Phase 227).** The boundary hash at zero
is the genesis every chain walker starts from. `Snapshots.take` and `compact` write
`cfg.Genesis` there for the config they are handed; under `canonicalConfig` that is `""`, which is
`canonicalConfig.Genesis` and `legacyActorConfig.Genesis`, so under both shipped configs every
snapshot byte is unchanged. A stream appended under a config with any other genesis must be
compacted under that config; a snapshot at zero taken under the canonical config does not verify
across such a stream. (The pre-Phase-296 entry points this paragraph named — `snapshotAt`,
`compactWith` and the rest — left at `0.37.0`.) **Since `0.39.0` one chain over every record kind (Phase 530, DECISIONS.md D187, additive):** `ChainShape` (`walk` / `tip` / `append` / `rehash`, each at an `Anchor`) is the op record's, both capture journals' and a sealed state's verbs, and `Sealed` (`seal` / `firstBreak` / `replayFrom`) is a snapshot, a compacted stream's snapshot and a DAG checkpoint (strict, anchored at `{ Seq = 0; PrevHash = node }`); no seal, hash, line or refusal position moved. Every chained line is its hash payload with `prevHash` and `hash` spliced in last, and the keyed journal gains that JSONL (`KeyedCapture.toJsonl` / `tryToJsonl` / `ofJsonl`); `Jsonl.checkedLines` / `carry` / `settle` are public and the DAG's load reads through them. A keyed refusal's reason is read by `Jsonl.unquote`, one JSON string to its last character, so a hand-built value with anything after the string (which read as the string) is now `Undecodable`. Changing a shape's payload, the line rule or the seal pre-image is breaking. **In `0.40.3` a signed claim says what it is ABOUT (Phase 491, additive, DECISIONS.md D187.7):** an `AttestationClaim` (stream id, head `Anchor`, party, algorithm, signed-at, key id, evidence) sealed at the `Anchor` of the segment it covers is an `AttestationDescriptor` (`Sealed<AttestationClaim>`, always `Strict`), sealed by `Sealed`'s one step over the pre-image `{"attestation":1,"seq":…,"claim":…}` (`AttestationDescriptor.encode` / `seal`) and checked by its one seal-then-tail verifier (`firstFault`: mode, seal, segment walk, range, head); `Attestation.ofDescriptor` signs the seal and `Attestation.verifyDescriptor` refuses in `AttestationFault`. Changing the claim's encoding or the pre-image is breaking, and so is a case added to `DescriptorFault` or `AttestationFault`. **Since `0.39.0` an op stream is ONE `Stream` value and each verb exists once (Phase 516, DECISIONS.md D189, `removal` by the surface guard for `Fuaran.Core.OpStream`, `.OpStream.Dag` and `.Conformance`):** `Stream` is `{ Config; HashFn; Witness }` (`OpStream.canonical` / `ofConfig`), every `…With cfg` twin is gone into its verb, `OpStream.rehash from into` is the one migration (`ChainShape.rehash` takes a hash per side), and the encoding profiles are `StreamConfig` constructors (`canonical` V2, `legacyEscape` V1, `legacyActor`; the new `Quote` field spells the strings a pre-image embeds, `spellActor` the actor) — `OpStream.EncodingProfile` and its names are removed. The forwarding facade is deleted: each concern file is its public module (`OpStream`, `Jsonl`, `Snapshots`, `Compacted`, `EffectCapture`, `KeyedCapture`, `Attestation`, `Attributed`), and the 0.39.0 notes map every old path. No seal, chain hash, node id, line or refusal position moved (a pin harness and the live store, read under both builds). A verb that reads a config other than its stream's, or a second spelling of a verb, is breaking. **Since `0.47.2` the attestation and the checkpoint walk take the encoding they hash under (Phase 760, additive, DECISIONS.md D299):** `AttestationDescriptor.encodeIn cfg` and `Attestation.attestationSubjectIn cfg` spell the claim's strings and the party by `cfg.Quote` and `StreamConfig.spellActor cfg`, and `Dag.firstBreakFromIn s` recomputes a checkpoint-rooted DAG's node ids under `s`; `encode`, `attestationSubject` and `firstBreakFrom` are each the new entry under `StreamConfig.canonical`, held by the encoding-profile vectors. `AttestationDescriptor.seal` and `firstFault` read their stream's config, by the rule above (D299.2), and the party-bound attestation verbs still sign the canonical subject (D299.3). Changing what any of the six writes under a given config is breaking. **Since `0.48.0` a DAG write refuses a parent id carrying a `|` (Phase 779, breaking, DECISIONS.md D301):** `DagAppendFault.PipeInParentId`, judged after `CommaInParentId` and before the parent is looked up, by every write; no hash function, node id or vector moved. `DagAppendFault` is a closed union, so a case added to it is breaking. **Since `0.50.0` a DAG whose nodes do not all drain is a break, whatever its ids recompute to (Phase 824, breaking, DECISIONS.md D324):** `DagBreakReason.Cyclic`, spelled `cyclic history`, answered by `Dag.firstBreak` and, from a checkpoint, `Dag.firstBreakFrom` / `firstBreakFromIn`, and so by every verified load and `Dag.rehash`; it is judged once no node fails a check of its own, and names the ordinally smallest node on or below a cycle, with that node's first parent that does not drain either. Until then a cycle whose ids recompute verified, and under the 32-bit default one is found in under a second. A store built by `append` or `merge` holds none, and no node id moved. `Dag.RehashFault.Cyclic` is gone, since the source's break answers first. `DagBreakReason` is a closed union: a case added to it, a reason's spelling, or which break is named first is breaking. **Since `0.50.0` the keyed capture journal binds an attempt to its invocation, not to its key (Phase 825, breaking, DECISIONS.md D325):** an attempt's value is the SHA-256 of the invocation's pre-image, as a JSON string, where it was `null`; replay finds the attempt by key and occurrence and refuses one taken for another invocation with `KeyedCaptureFault.IdentityMismatch`, and `QueryRegistry.settleCaptured` refuses a ticket taken for another. Until then a second invocation with the first one's key, found in under a second since the key's hash is 32 bits, was answered with the first one's value. No key and no hash function moved. A journal written before verifies, replays and extends as it did, its attempts unchecked. What an attempt's value spells, that `null` reads as unchecked, or the order the faults are judged in is breaking to change; so is a case added to `KeyedCaptureFault`, which is closed. **Since `0.50.0` an attestation names the encoding and the chain hash it was made under (Phase 765, breaking, DECISIONS.md D326):** every mint takes an `EncodingProfile` and a `ChainHash` (`fnv1a-32`, `sha256`, closed) and answers a `NamedAttestation`, the sink's `Attestation` with the two names; it refuses `fnv1a-32`, and a chain, node or seal that does not recompute under the names. `Attestation.verifyNamed`, `verifyNamedAs`, `verifyNamedDescriptor` and `Dag.verifyNamed` read the names off the record and recompute the tip under them, since a name is outside the signature; the verbs that take a `HashFn` or a `Stream` read none and did not move. An absent encoding reads `v2` and an absent hash `fnv1a-32`, for good. A reader older than `0.50.0` reads a named record as an unnamed one: over a bare head nothing changes, and for a record naming anything but `v2` a party's subject is recomputed as `v2` spells it, so it verifies where the party holds no line feed, carriage return or tab and is refused where it does; it is never accepted as something else. What a name spells or means, what an absent name reads as, or the order the faults are judged in is breaking to change; so is a case added to `ChainHash`, `AttestRefusal`, `NamedAttestationFault`, `Dag.DagAttestFault` or `Dag.DagNamedAttestationFault`, which are closed.

### Chain pre-image portability

The chain pre-image is pluggable via `StreamConfig.Payload` (`int -> Actor -> string -> string`,
fuaran#255) so a domain on a legacy chain format can verify its persisted streams and `rehash` to the
canonical form without a flag-day. That flexibility is a **migration seam, not an interchange
format**: a stream hash-chained under a bespoke `Payload` verifies only for a reader who knows that
config, so it is **not** portable across independently built hosts. **Cross-host conformance is
therefore pinned to `StreamConfig.canonical`** (the `{seq, actor, op}` envelope + `""` genesis): a
stream claiming the canonical `core@1.0` chain profile MUST verify under `canonicalConfig`, and a
bespoke `StreamConfig.Payload` is a **host-private profile, non-portable by declaration** — sanctioned
only as the transient input side of the `verifyChainWith <legacy>` → `rehash <legacy> canonicalConfig`
migration. This is a **definitional** boundary: `Conformance.streamLaws` already certifies
append / verify / replay over the default `canonicalConfig` pre-image, so no separate portability law
is added — "the canonical profile is verifiable under `canonicalConfig`" is what `streamLaws` proves,
and the non-portability of a bespoke pre-image is a declared contract, not a testable property. (The
decision is recorded in [`DECISIONS.md`](DECISIONS.md) D11.) **Since `0.41.0` the canonical profile is pinned as Core-owned vectors (Phase 549, additive, DECISIONS.md D221):** `conformance/chain/`, `dag/`, `merge/` and `diff/` record, over SHA-256 and the skeleton witness, the chain's records and walk, the DAG's ids, order, ranks, fold and integrity walk, `Dag.reconcileMany`'s verdicts and `Diff.toOpsWith` / `Diff.changes`, each computed by calling Core; no public surface moved, and a change that moves one of their answers is breaking for every host certified against them.

## Deterministic replay posture (Phase 27, `0.0.1-alpha.8`)

The hash chain proves a stream's *shape* was not altered, but plain `replay` re-derives state by
re-applying ops — so a non-deterministic effect evaluated **outside** the op sequence (a clock read,
an RNG draw, a network / tool response) is *not* reproducible from the file: re-running it re-reads
the live source. The **determinism-capture seam** closes that gap. `EffectCapture.captureEffect` records
the realized value at the boundary (keyed on the `Fuaran.Core.Function` determinism tag —
`Effect.determinismTag`); `replayEffect` feeds the recorded value back instead of re-evaluating; the
capture is hash-chained (`verifyCaptures` / `firstCaptureBreak`), so a tampered captured value is
detected exactly like a tampered op. A `Deterministic` effect emits no capture and replays unchanged.
With captures present, a recorded clock/random/network session **replays byte-identically**, upgrading
the op-stream from *structural* tamper-evidence to *full deterministic behavioral replay*.

**Opaque determinism-label rule.** `EffectCapture.Determinism` is an **open label space**. The core
interprets exactly one value — `"deterministic"`, the label of an effect that emits no capture. Every
**other** label (`"clock"` / `"random"` / `"network"`, the composite `"clock+random"` spellings of a factor set, and any host- or domain-minted label) is
**opaque and reserved to the effect supplier**: the core carries it verbatim through the hash-chained
journal and keys replay ordering on the `Eff` identity, never on interpreting the label. A conformant
host MUST carry a non-`"deterministic"` label without interpretation — inventing or re-meaning one is
a host/domain concern, not a wire change. This is the open-label counterpart of the `IdWitness`
posture: identity/label vocabulary is supplied, not fixed, and the substrate stays FSharp.Core-only by
never depending on the `Fuaran.Core.Function` `Determinism` set.

**The guarantee is *outcome*-faithful, not *trajectory*-faithful.** Replay reproduces the values the
boundary *returned*; it does not reproduce the internal path a stateful effect took to produce them.
An effect that reads non-determinism internally (a seeded RNG whose individual draws are not each
captured) replays its *outcome* from the journal, but its internal trajectory only matches if the
consumer reseeds from the captured seed — `EffectCapture.capturedSeed` exposes the recorded seed precisely
so that trajectory replay is automatic rather than left to discipline. Capture is also **opt-in**: a
legacy stream with no journal (or an exhausted journal) falls back to live evaluation, so replay is
only as reproducible as the effects a host chose to capture. The capture chain shares `OpStream`'s
non-cryptographic-by-default posture — supply a cryptographic `HashFn` for adversarial tamper-evidence.

**Replay consumes captures in record order (Phase 40, `0.0.1-alpha.13`).** `replayEffect` takes the
requesting effect identity and asserts the head capture's `Eff` matches it; a cross-identity misorder
is a *named error*, not a silently-mispaired value. A driver must therefore replay effects in the same
identity order it recorded them. This is a signature change (`replayEffect decode eff det effect captures`).

**Thread an invocation's pre-image as `Eff`, not its key (Phase 825, DECISIONS.md D325).** The assertion tells apart
exactly what the `Eff` text tells apart. An invocation key ends in a 32-bit hash, so two invocations can share one, and
a capture journalled under a key is handed to either. `Capability.invocationPreimage`, `Query.invocationPreimage` and,
for one page, `Query.invocationPreimagePage` name the invocation exactly. The pre-image spells the arguments, so they
are then in the journal; where they must not be, thread its `Hash.sha256Hex`, as the keyed journal does. A journal
already recorded under keys replays with the keys it holds.

## verifyFunction guarantee scope (Phase 52)

`Conformance.verifyFunction` (Phase 48) certifies that an artifact-function emits a
**validator-conformant tree for every binding in the sampled / symbolic param space** — *structural
validity over the param space*, plus the Fork-3 effect cross-check (the result observes no effect the
declaration doesn't cover). It is **scoped deliberately and must not be read more widely:**

- It does **NOT** certify that the output is *semantically good* — only that it is structurally valid
  (validator-clean) for each binding.
- For a function whose effect class is **non-deterministic** (`Clock` / `Random` / `Network` — a
  stochastic spec, e.g. an MMM model or a future `Fuaran.Model` dialect), the verdict asserts
  **structural validity only**, never output determinism or quality. A structurally-valid but
  value-varying output still verifies.
- The verdict is **effect-class-agnostic** — the determinism axis does not change it; verify keys on
  structure, not on the effect class. The `Conformance.verifyHonestyLawsAt` guard law proves this.

Advertising "verified" as a quality or determinism guarantee is an **over-claim** the statistical
domains must not make. This is a contract/scope clarification, not a behaviour change: the shipped
`verifyFunction` is unchanged.

## Memo soundness preconditions (Phase 53 / 56)

`Function.applyMemo` is sound only under two preconditions, now both enforced or certifiable:

- **Effect honesty (Phase 53, enforced).** Memoisation gates on the **observed** effect (`Function.observedEffect` — the widest effect walked over the whole subtree), not the declared root. A function whose root declares `Pure`/`Deterministic` while a descendant leaks `Clock`/`Random`/`ReadsHost` is bypassed (never cached/served), so the cache cannot serve a stale result for an actually-impure function even when the root under-declares. `Conformance.memoSoundnessLawsAt` proves it.
- **Encoder injectivity (Phase 56, caller precondition + certifiable).** The cache key is
  `Tree.encodeHash w.Tree encode node`; the caller-supplied `encode` MUST be injective over the node
  space, or two distinct trees collide and the cache serves the wrong one. Core cannot enforce this for an
  arbitrary host encoder, so it is a documented precondition (`applyMemo` / `Tree.encodeHash` doc-comments)
  that a domain certifies with `Conformance.encoderInjectivityLawsAt` (the "certify-your-codec" posture, like
  `Corpus.codecLaws`). It also makes `Tree.Index.isFreshFor` exact over content (Phase 447, D150).
- **Retention (Phase 490, `0.40.3`, additive, DECISIONS.md D217).** `BoundedMemoCache<'Node>` (representation private; `Cache` is the portable `MemoCache`, `Capacity` the bound) with `BoundedMemo.empty` / `ofCache` / `count` / `byRecency` / `tryFind` / `add` / `noteBypass`, and `Function.applyMemoBounded` / `applyMemoComposedBounded`, which run `applyMemo`'s one body, so the gate, the key and the answer cannot differ. The policy is least-recently-used: a store and a serve use an entry, a bypass and a refusal use nothing, a store past the bound evicts the entry used longest ago, a negative capacity reads as zero, and `ofCache` reads carried entries as used first, in key order. The contract is that eviction changes cost, never a result, and that the retained set is the stated LRU set; `Conformance.memoLawsAt`'s sixth cell certifies both, so its `cases` cell in `docs/conformance-families.json` moves 1000 → 1200 for the downstream law registry. Changing the recency rule, the seeding order or the counting is breaking; `MemoCache`, `applyMemo` and `applyMemoComposed` are unchanged.

## Op-script footprint + independence (Phase 78)

`Ops.footprint : NodeWitness -> IdWitness -> SkeletonOp list -> Footprint` computes an op-script's
read/write **footprint** — the node ids / structural positions it reads and writes — as a pure, total
derivation *from the script* (the `paramsOf` precedent, Phase 77), and `Ops.independent : Footprint ->
Footprint -> bool` is pairwise footprint disjointness: the structural basis for dispatch-time conflict
refusal, computed leases (Phase 84) and proposal arbitration (Phase 85). Additive over `Ops.fs`: **no new
witness field** (GP2), FSharp.Core-only + Fable-clean (GP3), no failure case (GP4). `Conformance.footprintLaws`
certifies soundness (an independent pair commutes under `apply`), monotonicity and determinism.

**Conservativity is the contract — it is over-approximating by design.** `footprint` records *more*
collisions than a tree-aware analysis would, so `Ops.independent = true` is a **promise** (the scripts
commute) and `false` is **always a safe answer, never a defect report** — "serialise these two edits".

**The pinned over-approximations below are properties of the PURE form** — each a *tree fact the pure
script cannot name* — and stay pinned for it: Phase 143 proved the unknown-parent clause necessary over
the record for any footprint computed from the script alone. **Precision lives where the base is known
(Phase 500).** `Ops.footprintIn` (under any scope) computes the same record at the tree the script
applies to, threaded op by op: a removal or a move names its source parent as a known structure-write, a
removal content-writes the subtree it destroys (the set Phase 163 asked for), a move reads its destination's
ancestors, an in-place `UpdateNode` reads and content-writes its target alone, and an absent target — or
any op after one that does not apply — takes the pure arm. `Arbitration.arbitrateIn`, `Dag.conflictsIn` /
`reconcileIn` / `reconcileManyIn` compose it; `Conformance.footprintInLawsAt` certifies it at a domain's
own ops; the pure entries and their verdicts are unchanged. It refines the pure verdict (`FootprintIn.footprint_in_refines`: no pair the pure form frees is refused)
and is sound over every operation, moves included (`footprint_in_sound`, the five move pairs proved in-phase). The pure `UpdateNode` arm keeps its unknown-parent write (D262.2). **The write gate reads the same location of each op (Phase 512, `0.39.0`, internal):** `WriteGate.targetsOf` is exactly `footprintIn`'s structure and content writes less a source parent the op does not itself name (an allowance on the target covers it, D138), each op located ONCE (an internal per-op view) for the engine's checks and edit, the gate, the grammar's created pairs and the inverse; `FootprintTests` holds the agreement over every op of the reference tree, and a change to either side alone is breaking for it. **Since `0.39.0` the gate, like every engine entry, takes an `OpScope` (Phase 517, D181):** it reads a target's ancestors along the walk the scope locates through, so under a keyed scope a lock on a holder covers its keyed subtree (`Conformance.keyedApplyLawsAt`, the keyed-lock law); the engine asks `CanHold` of a reorder's parent, last, so the one verdict that moved is an accepted reorder of a node `canHold` refuses (now `NotAContainer`); and `Rejection.KeyedPosition` carries the slot, the position's index in the holder's `KeyedChildren`. Each is breaking for a consumer that pinned the old answer or matches the case positionally.

**`footprintIn`'s promise holds under every policy and scope (Phase 676, `0.50.0`, breaking, DECISIONS.md D327).**
Two scripts that each apply from the base under the policy and the scope, and that `independent` calls independent
there, both apply in either order and reach one tree. A grammar, references and a keyed scope each add to what a step
touches, and `Policy.none` over an unkeyed scope adds nothing. `WriteGate.targetsOf` is therefore `footprintIn`'s writes
less a source parent only where no reference policy and no keyed scope stands: a dropped declaration is not among the
gate's targets. `Conformance.footprintLaws` certifies the promise under each.

**A lock holds on a node in a keyed position (Phase 1015, `0.50.0`, breaking, DECISIONS.md D329).** Under a keyed scope a
rewrite writes every keyed subtree its node holds, so a lock anywhere in one refuses it (`Conformance.keyedApplyLawsAt`).

- **A `RemoveNode` / `MoveNode` has an unknown source parent.** Removing or moving a node also rewrites
  its *source* parent's child-list, a tree fact the op does not carry, so the target lands in
  `Footprint.UnknownParentWrites` and conflicts with **every** structural write in a concurrent script.
- **A `RemoveNode`'s content-write records only the target id, not its (tree-unknown) subtree.** Sound
  for the skeleton five because *every* skeleton op is a structural write, so the rule above already
  serialises a remove/move against any concurrent structural op; a domain that layers a **pure in-place
  content-edit op** on top folds the removed subtree in itself — or folds with `footprintIn`, which does.
- **The same-named-parent rule is pinned:** two ops that write the *same named* parent's child-list are
  **not** independent — they shift the same siblings. Distinct named parents (disjoint content) are.
- **A `ReorderChildren` reads every child it names; a `MoveNode` content-writes its target.** Each is kept — D162 (count zero): no recorded multi-lane ledger reaches either arm; reopen on the first that does.

The `Footprint` record has six address sets (since Phase 340): `Reads`, `StructureWrites`, `ContentWrites` and
`UnknownParentWrites`, keyed by the `IdWitness.ToString` form (no `comparison` demanded of `'Id`), feed `Ops.independent`'s
six node clauses; `SlotReads` / `SlotWrites`, `(node, slot)` pairs no skeleton op fills, feed its three slot clauses (`SlotClash`, `LeftSlotsRightNode`, `RightSlotsLeftNode`). All grow additively within a major. **Since `0.42.0` (Phase 625, DECISIONS.md D246, breaking — `Ops.independent` answers `true` for pairs it refused, so every consumer's arbitration and fold admit more):** against a slot access a structure write of `p` is a read and a write of `(p, Footprint.childListSlot)` (`"#children"`), so a write of any other slot of `p` commutes with an insert into, a move into or out of and a removal under `p`, and a child-list access is a `SlotClash`; a slot access meets the node sets only at a CONTENT write (a `Reads` entry is an existence read, which no slot write changes); the unknown-parent clause meets child-list slot accesses (`Footprint.structural`). No skeleton verdict moves. A domain whose footprint declares slots re-runs its census, and one whose slot write can change a node's `Children` (or its admission of a child) also writes `childListSlot` before adopting this version — the UI tier first (fuaran#2645); the ledger entry (`docs/releases/0.42.0.md`) has the migration.

## Branch merge: conflict enumeration + reconciliation (Phases 64, 83)

The op-DAG (`Fuaran.Core.OpStream.Dag`) exists for branch/merge: [Phase 08](.) gives the merge-base +
branch-delta of two heads, [Phase 26](.) projects a delta as an applyable `'Op` sequence. Two pure,
generic functions close the merge — and the **GP6 line runs straight through them**: Core *detects and
folds what provably commutes*; the domain *resolves* everything else. Neither picks a winner or applies
a policy.

- **`Dag.conflicts : ('Op -> Footprint) -> 'Op list -> 'Op list -> MergeConflict<'Op> list`** — the
  DETECTION half. Given two branch deltas from a common base and a caller-supplied address projection
  (`'Op -> Footprint`; the domain feeds `Ops.footprint` over its own witnesses, since the DAG is
  generic over the opaque `'Op`), it enumerates every op pair across the two deltas that targets the
  same address and would interfere — a typed `MergeConflict` per collision (`Left`, `Right`, the shared
  `Address`, and the `Shape`). It is the **`canApply` of merging**: it decides nothing, applies nothing,
  picks no winner. `MergeConflictShape` is a **closed DU** (GP5) — `ConcurrentUpdate` (both branches
  write one node's content, or one writes what the other reads), `InsertPositionClash` (a shared *named*
  structural parent), `MoveVsRemove` (a remove/move whose unknown source parent races the other side's
  structural write). No witness field (GP2); FSharp.Core-only, Fable-clean (GP3).

- **`Dag.reconcile : ('Op -> Footprint) -> Dag.T<'Op> -> string -> string -> string -> Result<'Op list, MergeConflict<'Op> list>`**
  — the mechanical FOLD half. Non-conflicting deltas ⇒ `Ok` the merge script
  (`betweenOps base headA ++ betweenOps base headB`, one applyable sequence); any conflict ⇒ `Error`
  `Dag.conflicts`' report verbatim, **nothing applied** — no partial merge. It is to merging what
  `apply` is to a `canApply`-clean op. The pinned composition order is **canonical form, not semantics**:
  a conflict-free pair commutes, so `A ++ B` and `B ++ A` replay to content-hash-equal state; pinning
  delta-A-then-delta-B makes the output a pure function of `(base, headA, headB)`.

**Conflict detection inherits #78's conservativity exactly.** `conflicts` fires on a pair *iff*
`Ops.independent` would reject it — the four shapes (the three node-keyed ones and Phase 340's
`SlotClash`) cover the negation of the independence predicate over the six `Footprint` address sets. So `conflicts = []` carries the same **promise**
`Ops.independent = true` does: the two deltas provably commute — never a false "clean merge". A
remove/move is therefore reported against *any* concurrent structural write (its source parent is a
tree fact the pure script cannot name — the pinned `UnknownParentWrites` over-approximation), tagged
`MoveVsRemove` and keyed by the removed/moved id. This makes `Dag.reconcile`'s **footprint
cross-validation** hold by construction: `Ops.independent (footprint deltaA) (footprint deltaB) ⇒
reconcile = Ok` (`Conformance.reconcileLaws`). The converse is *not* claimed — footprints
over-approximate, so `conflicts = []` means footprint-independent (and, via `footprintLaws`' certified
soundness, genuinely commuting), not tree-aware-minimal.

Certified by `Conformance.mergeConflictLaws` (symmetry up to `Left`/`Right` swap; determinism;
agreement with #78 — a pair is reported iff its footprints are not independent) and
`Conformance.reconcileLaws` (clean-fold order-independent replay by content hash; #78 cross-validation;
the conflicted path returns `conflicts`' report with nothing applied; determinism + order pinning).
Both are append-only additions to the conformance kit; a domain that reconciles branches runs them
alongside its base certification. `Dag.conflicts` / `Dag.reconcile` add a build-time dependency from
`Fuaran.Core.OpStream.Dag` onto `Fuaran.Core.Ops` (for the `Footprint` type); additive, no cycle.

## Confluence / interleaving law (Phase 80)

`Conformance.concurrencyLaws` certifies the coordination claim the agent-fleet substrate rests on:
**op-scripts `Ops.independent` declares disjoint replay to the same tree under every interleaving of
their individual ops** — confluence. `footprintLaws` (Phase 78) proves the two whole-script sequential
orders commute; concurrent appenders produce arbitrary op-level interleavings, and this law samples
them: interleavings grow as C(m+n, m), so per independent pair it checks a **bounded, deterministic,
seed-replayable sample** (the two sequential extremes + 8 uniform riffles) for **interleaving
totality** (every sampled interleaving applies cleanly) and **content-hash-equal replay** (the
Phase-06 encoder hash). A **coverage vacuity guard** fails a run whose generator never produced an
independent pair, so a green report always means "certified over real pairs", never "nothing was
checked".

**What it deliberately does not certify: anything about dependent scripts.** Independence is
*sufficient* for confluence, not *necessary* — a pair `Ops.independent` does not declare independent
is **skipped, not asserted** (it may or may not commute; the law makes no claim about it). This is
the same posture as Phase 78's conservativity contract: `independent = false` stays "serialise
these two", never "one of these is wrong". The footprint function is injectable
(`concurrencyLawsWith`) purely as the teeth seam — the in-repo suite proves the law bites under a
falsely-independent footprint; domains run `concurrencyLaws` (pinned to the real `Ops.footprint`).

### Mechanised: the N-lane fold law is a theorem (Phase 131)

The Phase 100 fold-confluence law — the same lanes fold to the same state however they arrive,
a lane set that cannot fold halts with the same canonical report however it arrives, and no set
folds under one order and halts under another — is **proved** in `proofs/DagFold.fst` over an F\*
model of `Ops.independent` / `Dag.conflicts` / `Dag.reconcileMany` / the replay, for every lane
count and every permutation, under the domain's commutation promise for independent ops. The
model is extracted to F# and run by the suite beside production over the Phase 100 generators and
the wire corpus (`Proofs.Oracle`), and the proof leg holds the committed oracle to a fresh
extraction byte for byte. **No shipped surface changes**: the claim is about what the existing
`reconcileMany` does, stated as a theorem on a model and tied to production by a differential
test. The claims ladder — what is proved, what is only tested, what is assumed — is in
`proofs/README.md`, and "formally verified" is spent on the theorem alone. **Since `0.40.0`** (Phase 534, **Since `0.41.0`** (Phase 483, additive, no package surface, DECISIONS.md D227) the assumed rows are classed from four: a `host-premise` row is a premise the models take from the RUNTIME (a UTF-16 string model, shortest round-trip float digits, integer width at the int53 guard, FIPS 180-4 SHA-256, a stack for the bounded recursion), named with its `probe`, a vector family under `conformance/premises/` (`render premises`) that each host reproduces to discharge it for itself; `docs/host-premises.md` states each, the evidence map offers each row its probe, and the `Proofs.Coverage` line counts them as `host-probed`.
no package surface) it is `fold_confluence_total`, the DAG beneath it `proofs/DagClosure.fst`. **Since `0.40.0`** (Phase 536, DECISIONS.md D206, no package or wire surface) the proof kit is one release asset, `proofs-kit-0.40.0.tar` on the `v0.40.0` release, reproducible and pinned by the sha256 `copies.json` `proofsKit` commits (the `Proofs.Kit` family and the publish job hold it); an adopter pins it in `proofs/proofs-kit.json`, opens the kit's models read-only from it (`-ModelDirs`), commits the runtime floor the leg holds to it (`-FloorDir`), and declares no copy. The instance template's `{{FOLD}}_confluence` and `Skeleton.skeleton_fold_confluence` drop the unused `lanes_apply` premise: the same names, stronger theorems; an adopter re-instantiates and retires a `lanes-apply` ladder row. **Since `0.41.0`** (Phase 606, DECISIONS.md D245, additive, no package or wire surface) `proofs/kit/build-kit-asset.ps1` builds any producer's asset from that producer's declaration: `-Manifest` (kind `proofsAsset` with its own `assetPrefix`, never `proofs-kit`), `-ShaFile` and `-ShaPath`; with none of them it builds the kit exactly as before. The parameters, the `proofsAsset` kind, the `assetPrefix` rule and the exit codes (0 built, 1 drift under `-Check`, 2 an unbuildable declaration or an unplaceable sha) are the contract a second producer's suite and publish job call; renaming or re-ruling one is breaking for them, as is any change to the archive format, which moves every producer's committed sha. **Since `0.40.0`** (Phase 535, tests only, no package or wire surface) every `Proofs.Oracle` differential runs on ONE harness in `ProofOracle.Bridges.fs` — a declared `Tally`, the seeded loop, a render pair per answer DU and the go-red arm — and every model's go-red loses through it.

## Open-core posture

Apache-2.0, abstractions-tier. The contract (protocol + witness records + signature/
effect types + envelopes) lives here; each domain's **evaluator / reduction** (render,
recompute, regenerate geometry, reflow) stays domain-side. No domain evaluator may leak
into a `Fuaran.Core.*` package (FGP 6).

## Fable cleanliness

Public surfaces are FSharp.Core-only and Fable-clean on **both** the encode and the decode
path. Decode is portable as of fuaran#241: `Fuaran.Core.Wire.Json.parse` is a hand-rolled
recursive-descent JSON parser (no System.Text.Json), `Fuaran.Core.Wire.Decoder`'s combinators
operate over the resulting `JVal`, and `Fuaran.Core.OpStream.fromJsonl` ships its own
self-contained line scanner — so a Fable-compiled host can decode, `verifyChain`, and replay
in-browser without a host-side boundary. `Json.render` and `Json.parse` are inverses over
canonical wire JSON. The Fuaran wire `JVal` model has no `null`; a bare `null` token is
rejected by name on decode, the four characters alone: from `0.49.0` other text beginning with `n` is `ExpectedToken` "expected 'null'" at its first character (Phase 733). See ["Null-tolerant read"](docs/releases/0.7.0.md#null-tolerant-read-phase-102-070) for the opt-in, read-side-only
tolerance that lets a foreign document spell an absent member `null` without the model gaining one.

**Enforced, not asserted — compiled here, run in `fuaran-dotnet` (DECISIONS.md D332).** Two gates hold
the claim. `tools/fable-smoke.ps1`, in this repository's CI since Phase 800, compiles every package on
the surface under the pinned Fable compiler on every push, with nullness off and with it on (Phase 793,
D335; class internal); a construct that is not Fable-clean fails there. `fuaran-dotnet`'s
`tests/core-fable/` has held it since Phase 217, run by that repository's
Fable stage (`tests/fable-laws/fable-check.ps1`) and by its CI's `fable-portability` job. Its
**compile leg** references every public package as restored, touches each one's encode/decode surface,
and checks that every reference was actually transpiled. Its **value leg** is "The value leg" below.

**The rule that keeps the second gate timely.** It sees this repository at the version
`fuaran-dotnet` pins, so on its own it fires when the pin is raised — a release after a divergence
was introduced. So **every version cut of this repository cites a green run of that gate against
the candidate packages** before the release gesture (see "Versioning policy"). The cut-time run
restores every `Fuaran.Core.*` package from the candidate folder alone, into an isolated package
cache so a same-version repack is never served stale, derives the surface from what the candidate
ships, and REQUIRES the value leg.

`Fuaran.Core.Idl` joined the surface at `0.8.0` — it was the one `src/` package absent from it, which
made its portability an unprovable claim rather than a certified one. What had blocked it was not the
model but the emitters sharing its project; splitting them into `Fuaran.Core.Idl.Codegen` (Phase 97) removed the obstacle rather than working around it.

**Since Phase 185 the surface is CHECKED for every packable package, not asserted over them.**
`Fuaran.Core.Tests.FableSmokeCompletenessTests` derives the packable set from the tree — every
project under `src/` whose own `IsPackable` is not `false`, honouring `Directory.Build.props` — and
fails naming any that neither ships the `fable/` source distribution (the `Directory.Build.props`
convention, which is what a Fable consumer compiles and so is the act of making the claim) nor is
listed in [`fable-exclusions.json`](fable-exclusions.json). The exclusions are
`{ "package", "reason", "phase" }` — what is off the surface, why, and which phase decided — and the
check runs in both directions, so an entry whose package ships the `fable/` sources anyway fails as
loudly as a package covered by neither. The receiving gate holds its own completeness check against
the same entries, over its pins and over a candidate's packages. The same test family holds the
compile smoke to this surface, package for package, to CI running it, and to being the one script
here that invokes the compiler. The only authored `Fable.Core` reference is `Fuaran.Core.Wire`'s —
which powers Wire's own `#if FABLE_COMPILER` float layout, the fix for the `Json.render` defect
below, and is the one sanctioned library reference (D332). Off the surface today: `Fuaran.Core.Idl.Codegen` and `Fuaran.Core.Idl.Cli` (build-time and
.NET-only — they emit source or are a console tool, and neither ships the `fable/` source
distribution), which are the two entries of `fable-exclusions.json`; the suite holds every name
this paragraph and that file give to a project in the tree. (`Double.ToString`
with the round-trip specifier is *not* Fable-supported — float→string must route through
`Wire.FloatLayout.canonical`; `Double.TryParse`'s style/provider arguments are ignored under Fable but
parse invariantly, which is a benign warning, not a gate failure.)

**A compile gate is not a VALUE gate, and the difference has cost real defects here.** It proves a
construct transpiles; it cannot notice that the transpiled code computes a different number. That is
exactly how `fnv1a` sat divergent behind a green gate until `0.6.0` (see "Hash-chain integrity
posture"). Where a value must agree across pipelines, the claim is bought by the value leg below and
by an independent in-suite reference implementation on the .NET side. Anything new making a
cross-pipeline value claim adds its vector to `ParityVectors` — see "The value leg".

### The value leg (Phase 118, `0.18.0`)

**The compile gate has a VALUE leg beside it.** A committed vector table — `Hash.fnv1a`,
`Hash.sha256Hex` / `sha256HexOfBytes` / `utf8Bytes`, `Wire.FloatLayout.canonical`,
`Wire.Json.render`'s own float layout, encode + decode of a reference witness document through both
renderers, `OpStream.defaultHash` over a two-op chain, `ConfRng`'s draw stream, and (since Phase 217)
the 124-row `hashSweep/*` corpus — runs on **both** pipelines and the output is byte-compared.
**The table is PUBLIC since Phase 217: `Fuaran.Core.ParityVectors`, in `Fuaran.Core.Conformance`**
(additive, `0.31.0`). It ships as code rather than data because the transpiled side has to COMPUTE
it, and a consumer sees this repository only as packages. `fuaran-dotnet`'s `tests/core-fable/`
compiles it from the package's `fable/` sources with the rest of the surface and diffs
`ParityVectors.lines ()` between .NET and node. The .NET half is pinned here against committed
expected bytes by `ParityVectorTests` (the sweep by row count and digest). Those are two claims and
neither implies the other: a change that moves both pipelines identically fails the pinned table and
passes the diff, and one that moves only the transpiled side does the reverse.

**It FAILS without a JS runtime; it never skips a leg it can run.** A check that reports success on
a machine where it did not run asserts exactly what was not checked. The one case it cannot run is
STATED rather than skipped: at a `fuaran-dotnet` pin below `0.31.0` the restored Conformance package
has no table, so that gate says so on every run and names the cut-time rule that covers the gap —
and it FAILS if a pin at or above `0.31.0` restores a package without the table. The by-hand probe
that used to sit beside the leg (`tests/hash-parity-probe/`, retired by Phase 217) is absorbed: its
corpus is the `hashSweep/*` rows.

**What the leg found on its first run, and what changed as a result.** `Wire.Json.render` — a public
encode surface — **threw under Fable for any `JFloat`**. Its float case was
`System.String.Format(InvariantCulture, "{0:R}", f)`, and Fable's `String.format` refuses the
round-trip specifier at RUNTIME ("The round-trip format is not supported by Fable"). It compiled
cleanly, so the Fable gate had been green over it since the gate existed, and the smoke it gates had
never been executed. From `0.18.0` the layout is one shared internal helper: the finite re-lay that
`Canon.canonicalFloat` already carried is now `FloatLayout`, used by both, and `Json.render` renders
through it. **The .NET bytes are unchanged and pinned** — `String.Format(inv, "{0:R}", f)` and
`f.ToString("R", inv)` agree across the finite range, on `-0` (`"-0"`, which `Json.render` keeps and
`canonicalFloat` deliberately collapses to `0`), and on the non-finite tokens (`NaN` / `Infinity` /
`-Infinity`, which are not valid JSON and are exactly what `Json.tryRender` exists to refuse). What
moved is the transpiled side, from throwing to agreeing. A Fable host that had been avoiding
`Json.render` for floats can stop.

**The go-red measurement, re-taken.** Removing the masked add `Hash.(.+.)` leaves `HashTests` 12/12
green **and** the committed .NET vector table green — the mask is a no-op on .NET, so neither can see
it — while the parity leg reddens on exactly the two-block SHA-256 vectors (the 56-byte FIPS message
and the byte-form vector over it) and leaves every single-block vector untouched. That is the class
this leg exists for, and it is now measured on the gate's own vectors rather than in a scratch probe.
**Re-taken in the receiving gate (Phase 217.E):** the same perturbation, packed as a `0.31.0`
candidate and run through `fuaran-dotnet`'s cut-time mode, reported 40 of 164 vectors divergent —
`sha256/two-block` first, then the multi-block `hashSweep/*` rows — and the clean candidate 164/164.

### The portability set — what the Core Fable smoke reaches is PROMISED (`0.19.0`)

The receiving gate compiles its smoke program against every public package, and what it touches it
touches deliberately. (The smoke lived in this repository as `tests/fable-smoke/` until Phase 217;
it is now `fuaran-dotnet`'s `tests/core-fable/Program.fs`, carried over unchanged, touches included.
This repository's own `tools/fable-smoke.ps1` names no member, so it promises none.) A member reached from there therefore carries a **portability guarantee to Fable
consumers**, not merely a proof that it compiles — and two such members have no other caller in
this repository, which is exactly the shape a caller-count reading takes for dead code. Narrowing
one to `internal` would withdraw a guarantee **without turning the gate red**: the smoke project
would simply stop seeing it, and stop asserting anything about it. They are promised, and named here
so the next such reading knows it:

- **`Fuaran.Core.Idl.Sanitize.sanitizeAttributes`** and **`Idl.Sanitize.scrubMarkdown`** — the
  sanitisers, which a client host needs precisely because it is the side rendering untrusted content.

**The rule generalises: the Core Fable smoke is a promise surface, not a scratch project.** Adding a
member to it makes a portability promise; removing one withdraws it. Neither is a tidying edit —
and since Phase 217 the edit is made in `fuaran-dotnet`, so a change here that should widen the
promise names the smoke line it needs in its own record.

## Canonical float layout (Phase 55)

`Fuaran.Core.Wire.FloatLayout.canonical : float -> string` (`Canon.canonicalFloat` until `0.39.0`) is the **single cross-host float → string
encoder**, and every float→wire / float→key path in the substrate routes through it (the tree/columnar
wire codecs via `Rendering.CrossHost`, `DataFrame`'s cell-string + group-key, `Query`'s invocation key). The
pinned layout: non-finite floats → the fixed JSON-string tokens `"NaN"` / `"Infinity"` / `"-Infinity"`;
`-0.0` collapses to `0`; a finite float uses `Double.ToString("R", InvariantCulture)` on .NET and the
byte-identical JS shortest-round-trip re-layout under Fable (WIRE_FORMAT §2 rule 5). A conformant TS /
Python host MUST replicate exactly this. `Conformance.canonicalFloatLaws` certifies determinism, finite
round-trip, and the stable non-finite tokens. `Fuaran.Core.Validator` references `Fuaran.Core.Wire` and
routes its uniqueness tokens through `FloatLayout.canonical` directly — one canonical float layout,
one implementation, no inlined copy to drift (a host comparing Validator tokens cross-host uses the
same canonical form).

## Value-level compare-and-append (Phase 79)

`Fuaran.Core.OpStream.appendIf : HashFn -> StreamWitness -> expectedHead -> Actor -> op -> state ->
records -> Result<state * records, AppendRejection<'Rej>>` is a **compare-and-append** primitive:
it chains the op only when the stream's current head (`OpStream.head`) equals `expectedHead`,
otherwise it returns `AppendRejection.StaleHead (expected, actual)` naming both heads. On a match it
is behaviourally identical to `append` — a domain-reducer rejection is forwarded as
`AppendRejection.Domain rej`. It is **additive** over `OpStream`: `append` is unchanged and there is
no new `StreamWitness` field.

**The CAS is value-level only, by design.** The guard is over the *logical* chain head — a `string`
value. Core owns no filesystem (GP3) and no process model (GP6), so **file-level atomicity for a
persisted JSONL stream is the host's job**: the host serialises the read-check-append (an advisory
lock, a single-writer actor, or rename-into-place) and calls `appendIf` inside that critical section.
`appendIf` is what makes the losing side of a race a *typed outcome* (`StaleHead`) rather than a lost
write — it does not by itself provide the OS-level mutual exclusion. The intended host shape is the
viewer/CLI **single-mutation surface**: one serialised writer per stream. `AppendRejection<'Rej>` is a
`Rejection`-class envelope — a new case is additive; removing a case is breaking.

## Idempotent append (Phase 82)

`Fuaran.Core.OpStream.appendIdempotent : HashFn -> StreamWitness -> key -> Actor -> op -> state ->
KeyIndex -> records -> Result<AppendOutcome, 'Rej>` is the **at-least-once retry** primitive: an
orchestrated session that times out mid-append re-sends its op under the same invocation key (the
Phase 27 `Function.invocationKey` shape), and the re-send *converges* instead of double-applying. A
fresh key appends **chain-identically to `append`** (the idempotency guard adds nothing to the chain
— no new record field, no new witness field, GP2) and returns the incrementally-updated `KeyIndex`; a
seen key returns `AppendOutcome.Duplicate` naming the entry the key already produced (an `EntryRef` —
`Seq` + `Hash`, GP5) with the caller's stream and index untouched. A domain rejection is forwarded
verbatim and indexes nothing — the key stays fresh for a corrected retry. Total, never a throw (GP4).

**The index is caller-threaded pure state — Core holds no seen-key registry (GP6).** `KeyIndex` is a
plain value: `KeyIndex.ofStream keyOf records` rebuilds it from any stream (a total fold, first-wins
on a duplicate-keyed plain-`append` stream), and the `KeyIndex` returned by each `Appended` maintains
it incrementally — the two agree (the rebuild-parity law; `ofStream` is literally a fold of
`KeyIndex.add`, which is itself first-wins). `keyOf : 'Op -> string` is a per-call parameter, not a
witness seam (GP2). **Key uniqueness scope is per-stream**: an index is only meaningful against the
stream it was built from; cross-stream dedup, storage, and locking stay host-side (GP3/GP6), exactly
as for the Phase 79 CAS.

**The full agent retry loop composes idempotency with the CAS — key check first, deliberately.**
`appendIdempotentIf` (Phase 82 ∘ Phase 79) checks the key *before* the head: when a retry's earlier
attempt actually landed (the ack was lost, not the write), the head has advanced and a bare
`appendIf` would return `StaleHead` forever — the key check first lets the retry converge on
`Duplicate` under any head. Only a fresh key reaches the CAS (stale head ⇒
`AppendRejection.StaleHead`: re-read the stream, rebuild the index via `KeyIndex.ofStream` — the
re-read picks up any own-earlier append — and retry; matched head ≡ `append`).
`Conformance.idempotencyLaws` certifies fresh≡append, duplicate convergence, rebuild parity, and the
idempotency-before-CAS ordering — seed-replayable. **The batch forms (Phase 867, `0.49.0`, additive, DECISIONS.md D317).** `OpStream.appendManyIf` hangs several ops from one expected head, all or none: at the head it is `appendMany` (one walk), at any other head `StaleHead (expected, actual)`, and an op refused part-way is `Domain (index in ops, rej)` (`AppendRejection<int * 'Rej>`); both refusals chain nothing. An empty batch is decided by the head alone: unchanged at the head, `StaleHead` elsewhere. A batch of one is `appendIf` with `Domain (0, rej)`. `OpStream.appendManyIdempotentIf` checks its key first (`Duplicate` under any head) and binds a fresh key to the batch's FIRST record (first-wins; an empty batch indexes nothing). `Compacted.appendManyIfTo` / `appendManyIdempotentIfTo` answer the same from the boundary. Changing the empty-batch answers, the first-record binding or the index in `Domain` is breaking. `casLaws` gains five cells and `idempotencyLaws` four, so their `cases` cells in `docs/conformance-families.json` move 600 → 1600 and 800 → 1600 for the downstream law registry; its schema, ids and every other row are unchanged. **Proved (Phase 868, `0.49.0`, internal).** `proofs/Chain.fst` section 9 proves the contract above, single and batch, plain and compacted (`cas-append`), no lost update between two writers from one head under the named premise that an append moves the head (`cas-no-lost-update`), the keyed forms' convergence (`idempotent-append-converges`) and that a never-refusing witness replays every stream to its fold (`total-witness-replays`); the extracted model is held to the shipped verbs by `cas-differential`. No verb, signature or answer changes.

## Proposal arbitration (Phase 85)

`Arbitration.arbitrate : NodeWitness -> IdWitness -> 'Node -> OpScriptProposal list -> Arbitration`
decides which subset of N op-script proposals can land together against one base tree: batch
`Ops.canApplyAll` against the base filters the inapplicable (each rejection carries the op-algebra's
own envelope + the failing op index), then a greedy pass in the **pinned order** (ascending proposal
id) accepts each proposal whose footprint (Phase 78) is `Ops.independent` of everything already
accepted. The result is a **deterministic, total partition** (GP4 — analysis only, the base is never
mutated): the accepted set is mutually independent — by footprint soundness its scripts apply
confluently in any order (`MergedScript` is the pinned-order composition) — and every rejection is
typed + actionable (GP5): `Inapplicable (opIndex, rejection)`, or `Conflicts interfering` naming the
accepted ids (computed against the **full** accepted set) the agent must rebase against. Proposal ids
are expected unique — a queue assigns them, and `AiSurface.Proposals` (Phase 59) is one such assigner,
projecting to `OpScriptProposal` with `Proposals.toOpScript`; `arbitrate` is total on duplicate-id
input, but the permutation-invariance guarantee assumes unique ids (only then is the pinned order a
total order). Since Phase 157 that assumption is a total check —
`Arbitration.duplicateIds proposals = []` — and the [`Arbitrate`](proofs/README.md#arbitrate) model
proves the guarantee under it and that it cannot be dropped.

**It lives in `Fuaran.Core.Ops` since Phase 192** (`AiSurface.arbitrate` until then), beside
`Ops.footprint` and `Ops.independent` — the two it is the other end of. `OpScriptProposal<'Node,'Id>`
is the minimal record the partition needs: `Id` (what the pinned order sorts by), `Holder` (whom a
rejection is reported to) and `Ops`. The lifecycle fields a queue carries — author, timestamp,
intent, approval status — stay in `AiSurface.Proposals`, because arbitration reads none of them.

**Coexistence, not quality (GP6).** Arbitration says which proposals *can coexist*, never which is
*better*: no ranking policy, no quality judgement, no evaluator lives in Core. A host that wants
priority or scoring exercises it upstream — the pinned order is proposal id, and id assignment is the
host's lever — or downstream, by choosing what to re-propose; the partition itself is mechanical.

**Greedy-maximal, not maximum (the Phase 52 honesty discipline).** Greedy-in-pinned-order yields *a
maximal* mutually-independent set — nothing rejected could be added without a conflict — not *the
maximum* one; a different order could accept a larger set (and finding the maximum is NP-hard, and
would smuggle a ranking policy into Core besides). The order is pinned, documented, deterministic.
And independence is conservative (Phase 78): `Conflicts` means "not **provably** coexistent", never
"wrong".

**The consumption shape (dispatcher / orchestration).** `arbitrate` → the accepted set lands (the
merged script, or per-proposal in any order); every `Conflicts` reject is re-proposed after rebasing
onto the tree the accepted set produced; every `Inapplicable` reject repairs against its op-algebra
envelope. `Conformance.arbitrationLaws` certifies determinism + input-permutation invariance, the
total partition, pairwise independence, rejection actionability, and any-order confluence
(`concurrencyLaws`, Phase 80, is the stronger op-level-interleaving form of the same claim — a domain
that arbitrates runs both). `ArbitrationRejection<'Id>` is a `Rejection`-class envelope — a new case
is additive; removing a case is breaking.

## Fold-confluence pack: N-lane arrival-order invariance (Phase 100)

Phase 80 certifies confluence for a domain's TREE ops (interleavings of two independence-declared
skeleton-op scripts replay to the same tree); Phase 83 certifies that a two-head `Dag.reconcile`
folds order-independently. Both are pinned to the skeleton-op algebra and both stop at two branches.
A local-first deployment converges neither: it converges **N lanes** — one op-stream per writer,
off one shared base, arriving in whatever order the network delivered them — over its own `'Op` and
`'State`. Phase 100 is that claim, made runnable per domain.

Two surfaces, one in each half of the boundary.

- **`Dag.reconcileMany : ('Op -> Footprint) -> Dag.T<'Op> -> string -> string list -> Result<'Op list, MergeConflict<'Op> list>`**
  — the N-lane generalisation of `reconcile`: every UNORDERED pair of lane deltas is checked with
  `conflicts`, then the whole set is composed at once. `reconcileMany fp dag b [x; y]` is
  `reconcile fp dag b x y`, so #78's conservativity contract is inherited verbatim — `Ok` still
  carries the promise that the deltas provably commute, never a false "clean merge". Pairwise is
  sufficient because set disjointness IS pairwise: there is no N-way interference the sweep can
  miss. The `heads` order is **canonical form, not semantics**, exactly as `reconcile`'s pin is.
  Folding by repeated pairwise `reconcile` is deliberately NOT the same operation: it would mint
  intermediate merge nodes and let the pairing order leak into the result.

- **`FoldConfluence.laneFoldLawsAt`** (in `Fuaran.Core.Conformance`) — the teeth. Given a domain's
  `StreamWitness`, its footprint projection, a state hash and a lane generator, it folds each
  generated lane set under every sampled arrival order and certifies five laws: **lane-fold
  determinism** (a folding set folds to one state hash under every order — a reducer that rejects
  under one order and not another fails here too), **lane-halt determinism** (a halting set halts
  with the same canonical report under every order), **outcome classification invariance** (no lane
  set folds under one order and halts under another), and — since `0.18.0`, where the pack's two
  hand-written coverage guards became one **sample-adequacy** law (see ["Sample adequacy"](docs/releases/0.18.0.md#sample-adequacy-what-a-familys-sample-must-contain-phase-121-0180)) — a guard demanding
  that the sample exercised both a folding and a halting set, reported with the counts it did reach.
  A run that never collided has not tested the halt law at all. Seed-replayable; every divergence is **shrunk** by greedy
  delta-debugging before it is reported, so the counterexample is a minimal reproducer in the
  domain's own op encoding rather than the generated trial that happened to expose it.

**Three outcomes, not two — and the third is the point.** A lane set that folds under one arrival
order and halts under another is named as its own defect rather than folded into "not confluent",
because it is the worse failure: the deployment that received the lanes the other way round
proceeds, and two replicas then disagree about whether they diverged at all. Distinguishing "folds
identically" from "halts identically" is what makes that observable.

**The halt report is canonicalised, and it has to be.** `Dag.conflicts` is symmetric only up to a
`Left`/`Right` swap (`mergeConflictLaws` pins exactly that), so handing it the same two deltas the
other way round yields a report that differs in presentation. `FoldConfluence.canonicalConflictReport`
renders each interference as shape + address + its UNORDERED op pair, deduplicated and sorted — so
"halts identically" is a claim about the interference, not about the printing.

**Sampling bound.** N lanes admit N! arrival orders. `FoldConfluence.arrivalOrders` enumerates all of
them up to `permutationBound` (24 = 4!) and above that samples deterministically — the identity, the
reverse, and shuffles from a fixed seed. The order set is a pure function of the lane count, which is
what lets a shrunk counterexample be re-measured against the same orders. A green verdict therefore
means "certified over the sampled orders", never "proved for all N!".

**What it deliberately does not certify.** Not **resolution** — the pack says a halt is
order-invariant, never that it was correct, and picks no winner (GP6). Not **necessity** — as with
Phase 80, footprint independence is sufficient for a clean fold and never necessary, so a lane set
the footprints declare interfering is required to halt *consistently*, not required to be genuinely
unmergeable. Both surfaces are additive; `laneFoldLawsAt` is opt-in like `footprintLaws` — a domain
that converges concurrent lanes runs it.

**How a domain runs it.** Supply a `StreamWitness<'Op, 'State, 'Rej>`, an address projection
`'Op -> Footprint` over the domain's own vocabulary (a tree domain feeds `Ops.footprint`; a non-tree
domain writes its own), a canonical `'State -> string` hash, and a `LaneGen` naming the base state, a
genesis op and a lane source; then call
`FoldConfluence.laneFoldLawsAt witness footprintOf hashState gen laneCount seed iterations` (or
`certifyFold` for the aggregate verdict). The in-repo suite certifies the reference witness and a
second, non-tree domain whose state is a `Map` and whose footprint is its own, and proves the pack
can FAIL: an openly order-sensitive reducer whose footprint declares everything independent produces
a shrunk two-lane, one-op-per-lane counterexample.

**The clause that is easiest to get wrong is the address projection, and the classification law is
what catches it.** An op that requires an address to EXIST must READ it, not merely write its own:
an op creating an entity and an op depending on that entity are not independent, and a projection
that omits the read declares them so. The two then fold under one arrival order and reject under the
other — which is exactly the classification law, and exactly the reason it is stated separately.

**A one-time behaviour change: the kit's sampler moved to the high-order bits (0.12.0).**
`ConfRng.intBelow` — the small-integer draw every generator in `Fuaran.Core.Conformance` is built
from, and therefore `choose` and `shuffle` with it — reduced by `v % n` until 0.12.0. The state is a
linear congruential generator taken mod 2^32, in which bit `k` has period 2^(k+1), so a modulo by a
small `n` read the weakest bits in the word, and read them *in phase*: generators drawn consecutively
off one stream chose in lockstep rather than independently. The coverage guards above are what
surfaced it — a three-lane generator halted on 150 of 150 trials and the fold law never executed
once. `intBelow` now takes the top `bitWidth (n - 1)` bits and redraws an out-of-range candidate:
full-period bits only, and exactly uniform rather than modulo-biased, from shifts and comparisons
alone so the kit stays value-identical under Fable.

The signatures did not move; **every value did**. A consumer pinning a seed will see different
generated data, so a law that certified green over one sample is now certifying over another — which
is the point, since a weak generator in a conformance kit does not produce failures, it produces
false assurance. Treat a repin as a **read**: check that a coverage or vacuity guard which passes
still passes for a reason, rather than raising the iteration count until it does. In this repo's own
suite the change moved exactly one expectation — a four-lane reference-witness certification whose
lanes were a fixed two ops each, a shape that essentially never has mutually-independent footprints
over a six-node tree; its lane length is now drawn, which restores a mixture of both outcome classes
at every lane count.

## Where sections moved

Until Phase 397 this document was the contract and every release's entry in one file. The entries
now live in the release ledger, [`docs/releases/`](docs/releases/README.md), one file per version
slot, and every heading that moved keeps a working anchor there. This table is permanent: an old
link to `STABILITY.md#<anchor>` is resolved by finding the anchor in the right-hand column and
following the row to its file, where the anchor is the same unless the row writes `old → new`
(a heading GitHub numbered as a duplicate here is unique in its new file). The suite holds every
row: each anchor named must be a heading of the file the row names (the `Package roster` family,
"the moved-anchor table resolves").

| New home | Anchors that moved there |
|---|---|
| this file | `#the-compute-strand--column--dataframe--query-first-class` → `#the-column-and-query-strand-first-class` |
| [`docs/releases/0.36.0.md`](docs/releases/0.36.0.md) | `#0360--released-2026-10-08-as-v0360`, `#seven-defects-on-the-untrusted-and-gated-paths-each-pinned-by-a-go-red-plant-phase-383--breaking-source-capabilitylookup-gains-policy-record-widening-and-pipelineevalerror-gains-evalpolicyrefused-union-widening-the-rest-additive-the-wire-none`, `#the-0352-surface-is-total-codect-refuses-rather-than-raises-declareenumannotate-answers-an-error-list-the-scaffold-emits-a-refusal-spike-proposal-refuses-typed-and-one-spelling-per-twin-pair-phase-384--removal--retype-the-wire-none`, `#the-two-cross-runtime-claims-the-suite-did-not-measure-are-measured-phase-387-decisionsmd-d124--additive-on-the-net-surface-the-fable-sources-lose-two-reflection-laws-removal-every-sampled-set-moves-the-wire-none`, `#one-admission-gate-at-every-reader-on-the-query-side-too-the-typed-resolver-reaches-paging-capture-and-replay-phase-385--breaking-source-queryerror-gains-unreadableargs-union-widening-the-rest-additive-the-wire-additive`, `#one-truthiness-and-a-scope-for-the-approval-switches-phase-396--no-surface-change-test-project-tooling-only-no-packages-surface-or-wire-byte-moves`, `#the-copies-d2-does-not-justify-collapse-into-one-body-each-and-three-of-the-five-long-files-split-along-their-banners-phase-388-decisionsmd-d125--additive-opstreamjsonlquote-decodertagdispatchwith-the-wire-none`, `#one-entry-story-for-the-conformance-kit-every-family-answers-lawresult-list-and-is-rostered-a-vector-family-handed-nothing-is-red-by-name-and-every-witness-taking-family-takes-at-phase-390-decisionsmd-d127--additive-breaking-behavioural-an-empty-store-reds-the-stored-families-eighteen-bare-names-obsolete-until-100-the-wire-none`, `#a-query-declares-what-it-filters-and-how-it-orders-a-resolver-that-cannot-honour-either-refuses-by-name-phase-398-decisionsmd-d128--breaking-source-query-gains-where-and-orderby-record-widening-queryerror-and-resolvefault-gain-cases-union-widening-the-rest-additive-the-wire-additive`, `#a-release-built-consumer-no-longer-fails-reaching-an-internal-member-the-proof-legs-cold-check-holds-on-both-oses-phase-402-decisionsmd-d129--no-surface-change-no-public-member-signature-or-wire-byte-moves-behavioural-for-a-release-built-consumer-which-stops-failing` |
| [`docs/releases/0.35.2.md`](docs/releases/0.35.2.md) | `#0352--released-2026-10-07-as-v0352`, `#the-generator-emits-the-structural-derivations-a-domain-otherwise-writes-by-hand-phase-374--additive-the-wire-none`, `#the-generator-emits-defect-collecting-per-spec-decoders-phase-377--additive-the-wire-none`, `#the-typescript-emitter-gains-the-structural-derivations-and-the-collecting-decoders-phase-380--additive-the-wire-none`, `#the-typescript-declarations-type-the-derived-members-phase-381--additive-the-wire-none`, `#canonical-and-codect-on-the-spine-digest-proposed-and-held-for-a-placement-ruling-phase-379--additive-the-wire-none`, `#digest-joins-the-spine-on-route-b-the-type-in-tree-the-profile-pinned-constructor-in-the-new-fuarancorecontentaddress-phase-382-decisionsmd-d122-as-amended--additive-the-wire-none` |
| [`docs/releases/0.35.1.md`](docs/releases/0.35.1.md) | `#0351--released-2026-10-06-as-v0351`, `#validated-declarations-on-the-invocable-seams-one-admission-gate-a-capped-count-one-binding-per-address-phase-307-decisionsmd-d111--breaking-source-invokeerror-applyerror-and-queryerror-widened-breaking-behavioural-new-refusals-a-stricter-reader-every-nodeinvocationkey-moves-the-wire-additive`, `#merkle-digests-a-change-classification-a-defect-set-gate-and-the-projection-reading-them-phase-314-decisionsmd-d112--additive-two-widenings-of-the-slots-own-class-source-ride-it-projectionsnapshot-gains-subtrees-scope-gains-bysubtreedigest`, `#the-generated-hosts-agree-with-the-interpreter-on-the-readers-corners-and-the-sentinel-slots-phase-347-decisionsmd-d113--breaking-behavioural-documents-both-generated-hosts-accepted-are-refused-the-public-surface-and-the-wire-unchanged`, `#one-place-for-each-rule-coverage-that-states-what-was-evaluated-the-decode-refusal-declared-as-it-is-and-the-inherited-javascript-member-names-refused-phase-348-decisionsmd-d114--breaking-source-for-typescript-consumers-of-the-declaration-file-breaking-behavioural-a-vocabulary-using-one-of-the-refused-names-is-refused-and-an-early-stopped-symbolic-verification-no-longer-reports-exhaustive-the-rest-additive-the-public-surface-and-the-wire-unchanged`, `#the-capability-model-grows-the-handler-table-the-pipeline-and-the-codecs-phase-354-decisionsmd-d115--additive-no-public-surface-moves-no-emitted-byte-moves`, `#the-sanitisation-floor-the-configured-stream-operations-and-the-escape-table-gain-laws-the-kit-draws-nested-batches-the-markdown-scrub-reaches-a-fixed-point-phase-349-decisionsmd-d116--additive-for-the-kit-breaking-behavioural-sanitizescrubmarkdown-removes-two-splices-it-emitted-live-and-every-op-drawing-family-draws-a-different-sample-at-the-same-seed-the-wire-unchanged`, `#query-paging-on-the-input-side-a-registration-that-refuses-a-repeated-parameter-and-the-four-lifecycle-verbs-on-all-four-registries-phase-316-decisionsmd-d117--breaking-behavioural-queryregistryregister-refuses-a-declaration-naming-a-parameter-twice-breaking-source-functionregistry-is-opaque-registrationerror-and-packloaderror-widened-the-rest-additive-the-wire-unchanged`, `#a-policy-gate-on-the-invocable-registries-an-id-scoped-write-gate-a-guarded-ai-surface-and-invocation-keyed-capture-phase-318-decisionsmd-d118--breaking-binary-policydecision-moves-from-fuarancoreaisurface-to-fuarancorefunction-which-the-surface-gate-classes-removal-for-fuarancoreaisurface-source-unchanged-breaking-source-invokeerror-and-queryerror-widened-capabilityregistry-and-queryregistry-gain-a-field-the-rest-additive-the-wire-additive`, `#the-tree-model-gains-a-frame-theorem-and-the-write-gates-cover-and-lock-are-proved-over-it-phase-362-decisionsmd-d119--additive-no-public-surface-moves-no-emitted-byte-moves`, `#content-addressed-stores-pin-a-frozen-canonical-encoding-encodingprofile-the-0300-rendering-as-v1-and-a-two-witness-rehash-phase-360-decisionsmd-d120--additive-no-default-moves-no-existing-signature-changes-no-emitted-byte-moves`, `#a-string-with-nothing-to-escape-is-written-whole-the-escape-scans-before-it-copies-and-the-writer-escapes-into-its-own-builder-phase-365--additive-jsonescapeinto-no-emitted-byte-moves`, `#a-string-is-parsed-by-runs-not-characters-phase-366--no-surface-change-faster-the-same-values-and-the-same-refusals`, `#the-parsed-float-check-skips-the-re-lay-under-fable-phase-367--no-surface-change-faster-under-node-the-same-values-and-the-same-refusals`, `#a-typed-reader-over-the-parsers-own-grammar-jsonreader-phase-368-decisionsmd-d121--additive-jsonreader-jsonreaderror-and-the-jsonreader-functions-parse-keeps-every-value-and-every-refusal`, `#an-op-stream-line-is-decoded-by-runs-not-characters-phase-369--no-surface-change-faster-store-load-and-verify-the-same-values-and-the-same-refusals`, `#generated-typescript-codecs-write-clean-strings-whole-phase-370--no-surface-change-the-emitted-encstr-source-gains-one-line-no-wire-byte-moves`, `#an-integer-past-int32-is-parsed-without-an-exception-under-node-phase-372--no-surface-change-faster-under-node-the-same-values-and-the-same-refusals`, `#columnaggregate-reads-its-aggregate-and-column-type-by-pattern-not-by-union-equality-phase-353--no-surface-change-faster-under-node-the-same-answers-and-the-same-refusals`, `#a-float-renders-without-the-re-lay-where-the-layouts-agree-and-both-fable-only-float-branches-have-parity-vectors-at-their-edges-phase-373--no-surface-change-faster-under-node-the-same-bytes-twenty-parity-vectors-added` |
| [`docs/releases/0.34.0.md`](docs/releases/0.34.0.md) | `#0340--released-2026-10-02-as-v0340`, `#the-f-target-encodes-the-wire-shape-it-declares-the-classifiers-rules-are-one-table-with-supportjson-as-an-input-and-codegenfs-splits-behind-the-gen-facade-with-one-type-emitter-phase-293--breaking-source-in-diff-inside-the-slots-standing-class-gens-baseline-moves-by-zero-lines-genfsharptypes-output-changes`, `#the-opstream-module-becomes-a-forwarding-facade-over-the-concern-files-phase-332--additive-no-public-surface-moves`, `#one-sanitisation-floor-total-on-hostile-input-with-the-url-floor-at-parity-with-the-ui-tiers-phase-291--additive-no-public-surface-moves`, `#rejections-that-explain-themselves-opsinterference-names-the-clause-conflicts-carries-it-and-a-stale-proposal-has-a-bounded-report-phase-248--breaking-source-arbitrationrejectionconflicts-gains-a-field-retype-the-rest-additive`, `#jsonparse-reads-every-float-canonrender-writes-the-canonical-float-family-samples-the-whole-double-range-phase-253--additive-the-read-side-widens-no-emitted-byte-moves`, `#the-idl-serves-a-vocabulary-that-is-not-the-uis-phase-252--breaking-source-one-record-widened-two-emitters-retyped`, `#the-sanitisation-floor-joins-the-cross-pipeline-table-phase-291s-fable-half--additive`, `#a-reachability-index-on-the-lane-dag-dagreach-the-indexed-append-and-merge-and-two-index-taking-overloads-phase-289--additive`, `#off-walk-identity-in-the-footprint-and-arbitration-a-keyed-footprint-a-domains-own-arbitration-pair-and-the-container-rule-at-the-partition-phase-247--additive`, `#an-authored-doc-annotation-emitted-as-the-members--summary-phase-255--breaking-source-annotations-widened-additive-on-the-artifact-wire-and-the-generated-emission`, `#the-capability-and-query-seams-speak-to-a-model-phase-251--additive`, `#a-checkpoint-on-the-lane-dag-a-sealed-state-at-a-node-bounded-replay-from-it-and-a-dag-that-may-begin-at-one-phase-288-decisionsmd-d93--additive`, `#a-placement-algebra-tree-lowering-and-fresh-ids-treeplacement-opslower-freshids-phase-312--additive`, `#footprint-soundness-at-a-domains-own-ops-and-the-lane-dag-foldonce-folds-phase-249--additive`, `#the-compacted-stream-lives-on-checked-jsonl-writers-strict-effect-replay-phase-301-decisionsmd-d97--additive`, `#a-structural-integrity-strand-a-containment-grammar-and-a-reference-witness-phase-313-decisionsmd-d98--breaking-source-union-widening-of-rejection-and-diffdifferror-the-rest-additive`, `#a-decode-layer-with-typed-path-carrying-refusals-phase-310-decisionsmd-d99--additive-a-malformed-optional-member-is-now-refused-where-it-was-read-as-absent`, `#the-kits-non-degeneracy-floor-every-gated-arm-counts-what-it-built-and-reds-at-zero-phase-302-decisionsmd-d100--additive-no-public-member-moves-families-go-red-on-witnesses-they-passed`, `#the-five-smaller-seams-are-total-and-speak-the-spines-conventions-phase-298-decisionsmd-d101--breaking-source-defect-widened-both-registries-register-retyped-four-unions-qualified-deny--submitdenied-retyped-approvalfailure-widened-the-rest-additive`, `#the-ladder-tells-the-truth-about-production-phase-309-decisionsmd-d102--additive-no-public-surface-moves`, `#the-strangers-on-ramp-every-package-carries-its-xml-documentation-file-readme-claims-carry-the-version-they-arrived-in-and-the-invocable-seams-have-an-adoption-path-phase-254--additive`, `#the-invocable-seams-converge-one-space-relation-one-effect-and-value-space-codec-one-registry-shape-a-pipeline-that-type-checks-its-edges-and-totality-that-agrees-with-required-phase-295-decisionsmd-d104--breaking-source-and-breaking-wire-the-toschema--tojsonschema-bytes-of-a-signature-with-a-repeat-hole-the-rest-additive`, `#the-idl-emitter-compiles-what-it-emits-and-the-three-hosts-agree-by-value-phase-303-decisionsmd-d105--additive-two-public-members-added-refusals-where-silence-was`, `#the-classifier-grades-by-what-old-documents-do-phase-304-decisionsmd-d107--breaking-behavioural-classifier-verdicts-move-two-of-them-stricter-no-public-member-added-removed-or-retyped`, `#a-structural-edits-change-set-is-the-diff-of-the-two-trees-and-the-order-is-certified-phase-308-decisionsmd-d108--additive-one-public-member-added-change-sets-grow-a-stale-value-becomes-a-correct-one`, `#the-generated-decoders-refuse-with-the-typed-decode-error-phase-337-decisionsmd-d109--breaking-source-every-generated-f-decoder-is-retyped-to-result_-decodeerror-and-the-generated-typescript-refusal-becomes-an-object-no-api-baseline-moves`, `#lanes-and-a-whole-dag-total-order-with-the-multi-parent-primitives-phase-311-decisionsmd-d110--breaking-behavioural-firstbreak-and-the-message-of-fromjsonlverified-name-the-earliest-of-several-breaks-in-history-order-rather-than-the-smallest-id-the-faulty-set-and-verifydags-verdict-are-unchanged-everything-else-is-additive-new-types-and-functions-beside-unchanged-ones`, `#every-public-member-carries-a-doc-comment-held-by-a-ratchet-that-only-moves-up-phase-339--additive-doc-comments-and-a-test-no-public-member-added-removed-or-retyped`, `#proof-coverage-at-operation-granularity-phase-335--additive-the-kits-law-family-roster-gains-an-operation-roster-and-every-public-operation-maps-to-a-ladder-row-a-law-family-or-a-recorded-exclusion` |
| [`docs/releases/0.33.0.md`](docs/releases/0.33.0.md) | `#0330--released-2026-10-01-as-v0330`, `#the-compute-strand-leaves-moved-not-removed-phase-258--breaking-removal`, `#an-exact-decimal-in-the-column-model-decisionsmd-d72--breaking-union-widening`, `#the-proposal-pricing-harness-leaves-fuarancoreidlcodegen-for-the-cli-phase-230--breaking-removal`, `#the-witness-record-field-freeze-is-held-by-a-law-family-now-not-at-the-10-release-candidate-phase-232--breaking-union-widening`, `#an-unknown-node-actor-kind-refuses-instead-of-reading-as-human-phase-260--breaking-for-a-store-that-carries-one-no-public-surface-moves`, `#the-c-facade-is-removed-phase-231-decisionsmd-d28--breaking-removal`, `#streamlaws-guards-its-sample-lanefoldlaws-counts-its-rejected-lanes-and-an-aggregates-pass-reads-its-counts-phase-245--breaking-for-a-stream-generator-that-never-reaches-an-accepted-op-or-a-tampered-chain-no-public-surface-moves`, `#the-gate-closes-its-blind-spots-and-the-packages-gain-metadata-phase-294--additive-no-public-surface-moves`, `#one-string-escaping-on-the-spine-every-control-character-is-u00xx-phase-287-decisionsmd-the-spine-owns-the-string-escaping-rule--breaking-wire-bytes-the-managed-surface-moves-additive`, `#every-hash-pre-image-is-injective-and-every-tree-digest-sees-the-trees-shape-phase-290--breaking-digest-move-memo-keys-projection-digests-contenthash--encodehash-digests-index-fingerprints-and-canonicalcodes-all-change-value-additive-on-the-public-surface-treeencodepreimage`, `#the-kit-gets-a-runner-splits-by-topic-behind-a-facade-declares-each-family-once-and-gives-with-one-meaning-phase-297--breaking-record-widening-of-familieslawfamily-six-report-types-move-to-namespace-level-and-verdict-changes-obsolete-forwards-for-this-draft`, `#column-trusts-nothing-it-is-handed-and-the-parser-holds-to-the-json-grammar-phase-299-decisionsmd-the-parser-holds-to-the-json-grammar-nan-sorts-last-the-column-codec-carries-only-a-table-it-can-decode-and-rowcodec-is-obsoleted--breaking-union-widening-columnerror-aggregateerror-a-changed-case-payload-columnerrornotjson-a-removal-celldefaultfor-refusals-of-input-that-was-accepted-and-a-value-move-schemafingerprint-additive-beside-them`, `#totality-against-the-machine-in-wire-and-column-phase-306-decisionsmd-d84--breaking-refusals-of-input-that-was-accepted-versioningprofiletryparse-jsontryrender-canontryrender-jsonreadint32-a-refusal-where-an-infinity-was-answered-float-sum-and-value-moves-at-the-edge-of-the-float-range-mean-median-stddev-additive-beside-them`, `#the-lane-dags-reconcile-applies-shared-history-once-and-refuses-a-rejecting-lane-set-the-same-way-under-every-arrival-order-append--merge-refuse-a-splice-bearing-parent-id-phase-300-decisionsmd-the-reconcile-partitions-the-region-above-its-base--breaking-dagreconcilemanys-signature-and-error-type-change-scripts-change-value-where-they-were-wrong-halts-become-folds-and-append--merge-raise-where-they-accepted`, `#the-keyed-witness-reaches-the-apply-path-phase-286-decisionsmd-uniqueness-over-keyed-positions-is-cores-refusal--breaking-record-widening-of-keyedwitness-and-a-field-removed-union-widening-of-rejection-the-rest-additive`, `#the-determinism-axis-is-a-set-of-factors-joined-by-union-phase-319-decisionsmd-d82--breaking-retype--removal-the-determinism-wire-vocabulary-widens`, `#one-jsonl-scanner-that-refuses-the-dags-typed-refusals-the-snapshot-family-with-its-mode-on-the-snapshot-phase-296-decisionsmd-one-jsonl-scanner-shared-rather-than-copied--breaking-dagappend--dagmerge-change-return-type-snapshot-gains-a-field-record-widening-four-unions-become-qualified-access-and-input-that-was-accepted-is-refused-the-rest-additive-with-obsolete-forwards-for-this-draft`, `#the-light-set-the-small-exports-consumers-copied-phase-315-decisionsmd-the-light-set--additive-with-three-breaking-items-beside-it-a-case-payload-rejectionwouldnestunderself-breaking-source-a-type-that-moves-package-rejectionguidance-aisurface--ops-source-compatible-and-refusals-of-input-that-was-accepted-an-empty-actor-id-on-read-columnvalidatorunique-reading-decimals-by-value`, `#the-remaining-algebra-symmetries-schemapatch-propagation-pull-an-index-carried-through-an-edit-phase-317-decisionsmd-the-algebras-remaining-symmetries-are-built--breaking-record-widening-of-schemadelta-and-a-value-move-treeindex-stamps-the-rest-additive`, `#the-dags-checked-append-gains-a-verifying-variant-phase-329-decisionsmd-the-verified-append-is-the-call-site-check-d83-left-to-the-caller--additive-on-the-public-surface-daglaws-gains-two-laws-and-a-stream-generator-whose-dag-nodes-never-differ-in-state-now-reds-the-family-as-never-reached`, `#the-conflict-shape-renderer-distinguishes-the-three-shapes-again-fuarancoreconformance-decisionsmd-d88--a-behaviour-correction-on-the-draft`, `#decimal-vectors-and-the-cut-gate-the-parity-table-carries-decimaltext-the-law-set-carries-decimal-documents-and-the-cell-ranging-families-reach-the-decimal-phase-276--additive-on-every-surface-breaking-as-a-verdict-change-for-two-kit-families-aggregatenullskiplaws-is-now-guarded-columnarvalidatorlaws-gains-a-guard-no-public-surface-moves`, `#the-three-remaining-with-entries-take-the-rules-order-and-the-six-conformance-kit-witness-records-join-the-freeze-phase-330-decisionsmd-the-kits-last-three-with-entries-are-reordered-with-no-forward-and-the-six-kit-witness-records-are-frozen--breaking-removal-of-the-old-parameter-order-the-freeze-is-a-promise-no-surface-moves-for-it` |
| [`docs/releases/0.32.0.md`](docs/releases/0.32.0.md) | `#0320--released-2026-09-26-as-v0320`, `#updatenode--the-in-place-skeleton-op-phase-250--breaking-union-widening`, `#propagationevalwith--evalfromwith--the-prior-value-inside-the-contract-phase-250--additive`, `#propagationchangedforop--the-post-edit-change-set-for-a-structural-op-phase-250--additive`, `#column-granular-reads--propagationpartread-partdependencymap-nodedependencies-dirtyfromchangedparts-columnopschangedcolumns-phase-250--additive`, `#columnopsdeltaof--a-cell-edit-reaches-incremental-as-one-row-phase-250--additive`, `#witness-taking-law-families--the-seam-ai-surface-and-columnar-families-certify-the-domain-phase-246`, `#capabilitylawswith-querylawswith-capabilitypipelinelawswith-and-their-witnesses--additive`, `#aisurfacelaws-runs-the-domains-decide--a-verdict-change-breaking-whatever-the-surface-gate-says`, `#columnaroplawswith-takes-the-domains-generator--breaking-for-that-member-retype`, `#incrementallawswith--additive`, `#the-roster-and-the-counts`, `#the-compute-boundary-prepared-inside-core--two-new-packages-fuarancoredataframeconformance-and-fuarancoredataframecsharp-phase-257`, `#the-f-targets-omit-at-default-wrapper-terminates-for-a-list-map-record-or-union-member-phase-256--none-on-the-api-a-fix-in-what-it-emits` |
| [`docs/releases/0.31.0.md`](docs/releases/0.31.0.md) | `#0310--released-2026-09-26-as-v0310`, `#the-fable-gate-leaves-this-repository-the-parity-table-is-public--fuarancoreparityvectors-phase-217--additive`, `#the-refusable-family-audit--opalgebra-and-reducer-are-guarded-over-accepted--refused-and-certifys-verdict-moves-with-them-phase-220--breaking`, `#the-six-drawn-refusal-families-are-guarded-too-and-the-kits-reference-generators-reach-the-refused-branch-phase-223--breaking`, `#a-snapshot-at-sequence-zero-carries-the-configured-genesis--snapshotatoptwith-compactwith-compactchainonlywith-phase-227--additive`, `#every-capture-keys-pre-image-is-injective-through-one-canonicaliser--hashcanonicalfields-phase-225--breaking-a-keys-value-with-two-additive-members`, `#one-payload-for-the-graft-containment-refusal--differrortargetnotacontainers-field-is-target-phase-228--breaking-one-named-field-renamed-by-name-use-only`, `#required-means-non-null--a-required-query-param-bound-only-to-null-is-refused-as-the-new-queryerrorrequiredparamsnull-phase-226--breaking-behaviour-and-a-case-added-to-a-closed-union`, `#a-tree-typed-slot-has-a-value-space--valuespaceslottree-so-a-capability-over-a-slotted-artifact-is-invocable-phase-229--breaking-a-case-added-to-a-closed-union-and-behaviour`, `#a-chain-only-compaction-under-any-streamconfig-is-verifiable-through-the-public-surface--verifyacrosschainonlywith-phase-236--additive`, `#core-emits-every-law-set-it-is-the-reference-for--capability-lawsjson-moves-out-of-the-ui-tier-phase-235--additive-tests-and-corpus-only`, `#the-public-surface-gate-sees-a-union-field-rename-and-classes-it-retype-phase-237--no-package-moves-the-gates-own-baseline-format` |
| [`docs/releases/0.30.1.md`](docs/releases/0.30.1.md) | `#0301--never-released-its-entries-ship-in-0310`, `#vacuity-is-measured--every-law-family-reports-a-case-count-and-the-roster-export-carries-it-as-a-cases-column-phase-196--additive-with-one-behaviour-change-worth-reading-if-you-run-attestationlaws-without-a-signing-sink`, `#one-model-bridge-row-leaves-the-proof-contract-a-domain-inherits-phase-200--additive-nothing-to-compile`, `#defaults-fill-on-decode-is-a-law-and-the-full-node-envelope-is-declared-phase-201--additive-and-api-is-byte-identical`, `#the-propagation-contract-at-your-evaluator--propagationevaluatorlaws-and-evaluatorwitness-phase-211--additive` |
| [`docs/releases/0.30.0.md`](docs/releases/0.30.0.md) | `#0300--released-2026-09-23-as-v0300`, `#witness-surface-scope-becomes-a-domain-obligation-with-a-law-phase-189--additive-adds-one-row-to-a-consumers-conformance-census`, `#the-hardening-default-is-retired--hardenpolicydefault-is-deleted-and-an-absent-harden-block-means-declared-nothing-phase-180--breaking-on-the-api-and-on-what-a-pre-179-artifact-means`, `#the-lease-strand-leaves--fuarancorelease-and-conformanceleaselaws-are-removed-phase-188--breaking-a-removal-and-the-package-is-no-longer-emitted-at-all` |
| [`docs/releases/0.29.0.md`](docs/releases/0.29.0.md) | `#0290--released-2026-09-21-as-v0290`, `#the-incremental-corpus-reaches-a-row-local-step-reading-a-cross-row-column-phase-212--additive-may-turn-an-adopters-conformance-run-red`, `#a-merged-order-no-longer-reuses-the-position-of-a-row-a-window-moved-phase-215--corrective-wrong-answers-in-01800280`, `#arbitrationduplicateids-and-the-id-uniqueness-hypothesis-as-a-law-phase-157--additive-one-law-list-grows`, `#a-guarded-canontryrender-beside-the-canonical-renderer-phase-165--additive-rides-this-draft`, `#familieslawfamily-gains-reason-and-the-roster-says-why-a-family-is-opt-in-phase-194--record-widening` |
| [`docs/releases/0.28.0.md`](docs/releases/0.28.0.md) | `#0280--released-2026-09-20-as-v0280`, `#the-dataframe-wire-spells-out-a-column-naming-member-phase-213--breaking-on-canonical-encode-additive-on-decode` |
| [`docs/releases/0.27.0.md`](docs/releases/0.27.0.md) | `#0270--released-2026-09-19-as-v0270`, `#linear-time-row-access-phase-206--behaviour-identical-no-public-surface-moves`, `#incremental-evaluation-agrees-with-full-evaluation-as-a-theorem-phase-186--additive-no-public-surface-moves`, `#the-query-seam-carries-the-deferred-envelope-phase-198--breaking-a-public-return-type-moves`, `#arbitration-leaves-aisurface-for-the-op-layer-phase-192--breaking-a-public-function-and-its-types-change-package`, `#the-relocation-kind-footprint-widening-was-measured-and-declined-phase-163--no-surface-moves`, `#an-evaluator-reads-only-what-it-declared-phase-209--breaking-a-union-case-is-added-and-the-driver-refuses-a-non-conforming-evaluator`, `#top-n-is-maintainable-phase-207--breaking-a-case-added-to-stepincrementality`, `#steps-after-a-group-by-phase-202--breaking-a-case-added-to-fallbackreason-a-field-added-to-incrementaleval`, `#the-capability-seam-carries-the-deferred-envelope-phase-210--breaking-a-host-bodys-type-and-three-public-return-types-move`, `#the-restricted-refresh-pays-for-the-delta-phase-208--breaking-incrementalevals-representation-becomes-private` |
| [`docs/releases/0.26.0.md`](docs/releases/0.26.0.md) | `#0260--released-2026-09-17-as-v0260`, `#the-artifact-always-carries-its-harden-block-phase-179--additive-on-the-wire-and-on-the-api`, `#fuarancorefamilies--the-law-family-roster-exported-by-the-kit-phase-184--additive`, `#a-refused-columnar-op-has-no-inverse-phase-181--corrective-and-it-rides-this-slot`, `#the-generated-proof-scripts-presence-split-now-linear-phase-182--additive-on-the-api-and-it-advances-the-slot`, `#the-fable-smokes-membership-is-derived-phase-185--additive-and-two-promises-now-kept`, `#the-package-roster-is-derived-and-this-documents-header-is-held-to-version-phase-199--docs--gate-no-surface-moves`, `#codegen-refusals-are-data--every-remaining-throw-in-fuarancoreidlcodegen-is-now-a-codegenerror-phase-195--breaking` |
| [`docs/releases/0.25.0.md`](docs/releases/0.25.0.md) | `#0250--the-proof-programmes-certification-leg-and-the-hardening-policys-undeclared-half--released-2026-09-15-as-v0250`, `#what-shipped-in-it-and-the-class-of-each`, `#the-two-additive-moves-on-fuarancoreidlcodegen-phases-173-168`, `#two-artefact-facts-that-are-not-api-classes-phases-172-and-the-slots-own-re-emit`, `#the-hardening-policys-undeclared-half-phase-178--additive-and-it-advances-the-slot` |
| [`docs/releases/0.24.0.md`](docs/releases/0.24.0.md) | `#0240--the-apply-engine-correctness-programme-and-the-proof-programmes-contract-changes--released-2026-09-15-as-v0240`, `#an-f-proof-model-target-for-the-idl-generator-0240-phase-150--additive`, `#a-container-aware-sequence-surface--opsapplyallwith--opscanapplyallwith-0240-phase-160--additive`, `#the-unknown-parent-over-approximation-is-necessary-not-merely-conservative-0240-phase-143--no-contract-change`, `#insertchild-refuses-a-subtree-that-breaks-id-uniqueness-0240-phase-137--a-refusal-class-widening`, `#dagdagbreakreason-is-a-closed-du-0240-phase-147--breaking`, `#conformancecodecinjectivitylaws--the-op-codecs-own-contract-certifiable-0240-phase-145--additive`, `#treewellformed--structural-validity-named-once-0240-phase-139--additive`, `#conformanceopalgebra-gains-a-preservation-law-0240-phase-139--additive`, `#the-apply-conformance-family-0240-phase-139--additive-and-it-is-a-corpus-artefact`, `#conformancediffcontainedlaws--a-contained-diff-certified-by-the-engine-that-runs-it-0240-phase-141--additive`, `#applycontained-refuses-a-graft-whose-interior-is-not-a-container-0240-phase-161--a-refusal-class-widening` |
| [`docs/releases/0.23.0.md`](docs/releases/0.23.0.md) | `#0230--the-core-api-asks-routed-here-from-the-ui-tier-phase-125--released-2026-09-13-as-v0230`, `#chainbreakreason-is-a-closed-du-0230--breaking`, `#colexprnow--a-now-literal-at-a-declared-grain-0230--breaking`, `#limit-and-sort-accept-a-param-in-their-scalar-slots-0230--breaking`, `#declared-defaults-the-generative-property-and-one-named-backend-divergence-0230`, `#a-declared-transparent-case-as-a-default-is-refused-by-the-f-backend-too-0230--breaking`, `#idlgenuseshosted-is-removed-0230--breaking` |
| [`docs/releases/0.22.0.md`](docs/releases/0.22.0.md) | `#the-c-facade-an-f-free-authoring-surface-over-the-closed-unions-phase-128-0220`, `#construct-then-encode-the-authoring-surface-certified-phase-126-0220`, `#one-classifier-for-the-wire-profile-bump-and-the-f-consequence-table-phase-127-0220` |
| [`docs/releases/0.20.0.md`](docs/releases/0.20.0.md) | `#the-conformance-kits-draw-stream-xorshift32-fable-identical-0200--breaking` |
| [`docs/releases/0.19.0.md`](docs/releases/0.19.0.md) | `#surface-narrowing-the-uncalled-internals-0190--breaking`, `#the-narrowing-had-a-caller-schemawalknosources-is-public-again-phase-129-0220` |
| [`docs/releases/0.18.0.md`](docs/releases/0.18.0.md) | `#static-output-schema-derivation-phase-112-0180`, `#sample-adequacy-what-a-familys-sample-must-contain-phase-121-0180` |
| [`docs/releases/0.11.0.md`](docs/releases/0.11.0.md) | `#incremental-column-layer-evaluation-phase-99-0110`, `#the-merged-order--sort-admitted-phase-115-0180`, `#one-scale-for-rowsevaluated-and-a-declined-prime-is-primed-phase-117-0180--breaking`, `#the-bounded-frame-and-the-filtering-join--window-and-join-partly-admitted-phase-120-0180`, `#the-row-set-preserving-window-family--every-window-admitted-0190` |
| [`docs/releases/0.9.0.md`](docs/releases/0.9.0.md) | `#column-layer-deltas-phase-98-090` |
| [`docs/releases/0.8.0.md`](docs/releases/0.8.0.md) | `#the-idl-engine--two-packages-two-promises-phase-97-080`, `#declared-defaults-what-the-generator-renders-and-what-it-refuses-phase-124-0210`, `#declared-annotations-on-cases-and-fields-phase-113-0180`, `#kind-and-enum-case-annotations-and-the-declared-retirement-path-phase-119-0180`, `#the-retirement-clause-of-the-vocabulary-growth-charter`, `#the-artifact-reads-back-the-declaration-triple-phase-114-0180`, `#the-emitted-artefacts-line-endings-are-the-generators-phase-129-0220` |
| [`docs/releases/0.7.0.md`](docs/releases/0.7.0.md) | `#null-tolerant-read-phase-102-070` |
| [`docs/releases/0.2.1.md`](docs/releases/0.2.1.md) | `#typed-row-source-codec-fuaran665-021` |
