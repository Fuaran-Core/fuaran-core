# Adopting a domain over `Fuaran.Core.*`

The 30-minute on-ramp for re-expressing a domain spine (UI / Calc / Documents / CAD / Office) over
the shared substrate. The runnable template — and the worked example every section below refers
to — lives in this repository at [`samples/adoption`](../samples/adoption/Program.fs): a tiny
outline domain taken through every step, the invocable seams of [step 4](#4-offer-the-domain-as-something-to-invoke)
included. Read it alongside this guide; `dotnet run --project samples/adoption` prints its
conformance report.

The shape is always the same: **map your types to the four witnesses → certify → re-express the
op-stream.** Each step is a few lines.

## 0. Reference the packages

Add `Fuaran.Core.{Tree,Ops,OpStream,Conformance}` (and `.Wire` if you encode ops as JSON;
`.Function` and `.Query` for step 4) from nuget.org. All are Apache-2.0 and depend on FSharp.Core
only at run time. Each package carries its XML documentation file, so the editor shows the doc
comments; [`README.md`](../README.md) stamps each surface it names with the version it arrived in, so
check a stamp against the version you restored.

## 1. Map your types to the witnesses

| Your type | Core witness | Construction |
|---|---|---|
| `'Id` (string or Guid) | `IdWitness<'Id>` | `{ ToString; OfString; Equals }` |
| `'Node` (your closed-`NodeKind` tree node) | `NodeWitness<'Node,'Id>` | `{ Id; KindTag; Children; ReplaceChildren }` |
| `'Op` + `'State` | `StreamWitness<'Op,'State,'Rej>` | `{ Apply; Encode; Decode }` |
| a saved tree as a function (optional) | `ArtifactWitness<'Node,'Id>` | `{ Tree; IdW; Holes; Effect; Bind }` |

```fsharp
let idw : IdWitness<string> = { ToString = id; OfString = id; Equals = (=) }
let nodew : NodeWitness<Item,string> =
    { Id = fun i -> i.Id
      KindTag = fun i -> kindTag i.Kind
      Children = fun i -> i.Children
      ReplaceChildren = fun i cs -> withChildren cs i }   // see the leaf caveat below
```

## 2. Certify the witness + your reducer

```fsharp
let canHold (i: Item) = isContainer i.Kind                 // F1: see below
let opGen = { Tree = genTree; FreshNode = genFresh; CanHold = Some canHold }

Conformance.witnessLaws nodew idw opGen seed iters         // the witness is well-formed (fuaran#253)
Conformance.opAlgebra   nodew idw opGen seed iters         // skeleton ops over your witness (251)
Conformance.reducer     myApply myStreamGen None seed iters // your OWN reducer (fuaran#254)
```

`witnessLaws` runs first — if your `ReplaceChildren` isn't total it tells you exactly that, instead
of surfacing later as a confusing `apply ∘ invert` failure.

## 2b. Certify the authoring surface too, not only the codec

```fsharp
let constructW : ConstructWitness<Item> = { Surface = "the Item smart constructors"; Construct = construct }

Conformance.constructThenEncodeLaws "my domain" myCodec (Some constructW) myCorpus   // Phase 126
```

Your codec laws certify that bytes survive `decode` and `encode`. They never call the smart
constructors an author writes against, so a field that widens in memory keeps a round-trip suite
green while breaking every program that BUILDS a value. This family rebuilds each corpus document
through your constructors and re-encodes it. A domain supplying no witness is reported by name as
not adopted, never as passed. See [`construct-then-encode.md`](construct-then-encode.md).

## 2c. If your authoring tier is C# or VB

There is no C# facade from `0.33.0`. `Fuaran.Core.CSharp` (Phase 128) — a C#-shaped surface over the
column layer, the artifact-function declaration family and the wire JSON model — was published up to
`0.32.0` and removed by Phase 231, because the consumer it was shipped for kept its rule another way
and never adopted it; its dataframe half, the compute repository's C# facade, is removed by that
repository in the release that raises its pin to `0.33.0`. The versions already published stay on
nuget.org. A C# or VB tier constructs Core's values through the F# surface, wrapping only what it
authors, and a generated C# veneer over Core's closed unions is the route by which a facade returns
(DECISIONS.md D28).

## 2d. Every family, one shape: law families and vector families

The kit ships two kinds of family, and you run both the same way — **every entry answers
`LawResult list`, and green means every result `Passed`**:

- **Law families** are drawn: they take your witnesses, a `seed` and an iteration count, and sample
  your domain. `Conformance.certify` (or `certifyStream`, for a domain with no uniform tree) is the
  base run, already an aggregate — its `ConformanceReport.Results` is the `LawResult list`. Every
  other law family is OPT-IN and called directly beside it: one that needs a witness capability your
  domain has (`keyedChildrenLawsAt`, `referenceLawsAt`, `propagationEvaluatorLawsAt`,
  `projectionLawsAt`, `observerLawsAt`, `sanitizeLawsAt`, `capabilityLawsAt`, …), one for a seam not
  every domain has, or one asking for a stronger promise than the base contract.
- **Vector families** are enumerated: a runner over a fixed table (`WireNullTolerance`,
  `StringEscapeVectors`, `EncodingProfileVectors`, `ParityVectors`) or over YOUR store, walked whole
  (`StoredIdentity.linearLaws` / `dagLaws` / `captureLaws` / `keyedCaptureLaws`,
  `EncodingProfileVectors.storedCodecLawsAt`).
  Each answers `laws ()` over its committed corpus, and `lawsWith` over a vector set you hand it.
  Their vector-shaped entries (`run`, `check`, `lines ()`) stay for the hosts in other languages that
  diff them; `laws` is how the kit, and you, read them.

```fsharp
let results =
    (Conformance.certify nodew idw opGen sw streamGen OpStream.defaultHash seed iters).Results
    @ Conformance.keyedChildrenLawsAt keyw nodew idw opGen seed iters      // an opt-in that is yours
    @ StoredIdentity.linearLaws "v2" OpStream.defaultHash sw sw myStoredChain // your store, walked whole
    @ WireNullTolerance.laws ()                                              // a fixed corpus

results |> List.filter (fun r -> not r.Passed) |> List.iter (fun r -> printfn "RED %s: %A" r.Law r.Counterexample)
```

**Which families are yours** is data, not reading: `Families.families` enumerates every family the
kit ships, each with the witnesses it takes, whether `certify` runs it, and — for an opt-in — why
(`NeedsWitnessCapability`, `SeamNotEveryDomainHas`, `StrongerPromise`, `NoWitnessToCertify`). The
generated [`conformance-families.md`](conformance-families.md) is the same roster as a table, and its
JSON twin is what a census tool reads.

**A family that reached nothing is red, never green.** A drawn family whose sample missed a verdict
fails its own `sample adequacy (…)` law; a vector family handed no vectors fails `<family>: the corpus
evaluated at least one vector`; a stored family over an empty store fails too. So an empty or
unreachable run cannot pass as an adopted one.

**The names follow one rule.** A bare name is the family at its default (`capabilityLaws` over the
kit's own fixtures); every family that takes a witness capability your domain supplies is spelled
`…At` (`keyedApplyLawsAt`, `memoLawsAt`, `FoldConfluence.laneFoldLawsAt`, …); and `…With` is the
`…At` family — or a bare one — with one more parameter, last before the seed
(`keyedArbitrationLawsWith`'s footprint and admission pair, `laneFoldLawsWith`'s `HashFn`, `lawsWith`'s
vector set); the form without it is the same family at the default, one census cell under the `…With`
id, which lists it in `spellings`. Three families shipped as `…At` first and keep that id, with the
`…With` as the spelling: `keyedApplyLawsWith`, `propagationEvaluatorLawsWith` and `policyLawsWith`, whose
parameter is the arms your domain's shape makes unreachable, each with your reason (DECISIONS.md D331).
A family that adds laws has a stem of its own (`propagationPriorLawsAt`). There is no `…AtWith`. Phase
390 brought every witness-taking family under the rule; the bare spellings it replaced
(`keyedChildrenLaws`, `referenceLaws`, `propagationEvaluatorLaws`, `projectionLaws`, `observerLaws`,
`sanitizeLaws`, `attestationLaws`, `compositionLaws`, `compositionPilot`, `memoLaws`,
`memoSoundnessLaws`, `functionVerifyLaws`, `verifyHonestyLaws`, `encoderInjectivityLaws`,
`keyedApplyLaws`, `keyedArbitrationLaws`, `aiSurfaceLawsUnderKitPolicy` — now
`aiSurfaceKitPolicyLawsAt` — and `FoldConfluence.laneFoldLaws`) were obsolete forwards and left at
`0.37.0`; call the `…At` form ([the 0.37.0 migration](migrations/0.37.0.md)).

## 3. Re-express the op-stream

```fsharp
let streamW : StreamWitness<MyOp, MyState, MyRej> =
    { Apply  = MyOps.apply        // your reducer
      Encode = MyWire.encodeOp    // your op → JSON
      Decode = MyWire.decodeOp }  // string -> Result<MyOp, string>   (fuaran#252)

// `actor` is a typed `Actor` (`Human "alice"` / `Agent("model","ver","id")`) — folded into the
// hash since fuaran#320 (`0.0.1-alpha.13`), so attribution is tamper-evident. A pre-320 stream migrates via
// `fromJsonlLegacyActor` + `rehash` (see docs/migrations/0.0.1-alpha.13-typed-attested-provenance.md).
OpStream.append OpStream.defaultHash streamW actor op state recs   // hash-chained
OpStream.replay streamW state0 records                              // deterministic
OpStream.verifyChain OpStream.defaultHash streamW records          // tamper-evident
Jsonl.read streamW jsonl  : Result<_, StreamLoadFault<_>>   // portable — runs in-browser; a typed fault
```

## 3b. Build rule families through their constructors (from `0.45.0`)

A domain's validator registers `RuleFamily` values in a `Validator.RuleRegistry`. From `0.45.0` the family's
representation is private (Phase 709, [DECISIONS.md D279](../DECISIONS.md)): a family is built through one of two
constructors, its id is read as `family.Id`, and one family is run alone through `Validator.asCheck`. A record
literal no longer compiles. The change is mechanical:

| Before `0.45.0` | From `0.45.0` |
|---|---|
| `{ Id = "my-family"; Run = fun w root -> check w root }` | `Validator.wholeTree "my-family" (fun w root -> check w root)` |
| `Validator.perNode "my-rule" rule` | unchanged |
| `family.Id` | unchanged (a member now, not a field) |
| `family.Run w root` | `(Validator.asCheck w family).Run root` |

```fsharp
// Before 0.45.0: a record literal.
let ruleFamily : RuleFamily<Item, string> =
    { Id = "pre-emit"
      Run = fun w root -> preEmitDefects w root }

// From 0.45.0: the whole-tree constructor, the same id and the same function.
let ruleFamily : RuleFamily<Item, string> =
    Validator.wholeTree "pre-emit" (fun w root -> preEmitDefects w root)
```

`wholeTree` keeps what `Run` did: the function is called once per run, with the root. `perNode` is the shape to
prefer when a family checks one node at a time, because `Validator.runAll` runs every `perNode` family of a
registry over one preorder of the tree, where a whole-tree family that maps a rule over a preorder of its own
pays for its own walk. Restating such a family with `perNode` changes no finding: findings still come out in
family order, then preorder within a family, and a family that throws is still one `RULE-FAULT` error while the
others run.

## 4. Offer the domain as something to invoke

Steps 1 to 3 make your tree editable through Core. The invocable seams make it *callable*: a model
or a UI invokes a typed capability or runs a typed query, and your host supplies the body. The
shape is the same — **declare → certify at your own seam → dispatch through the path you
certified** — and [`samples/adoption`](../samples/adoption/Program.fs) section 5 is the worked
example, end to end.

**An artifact with holes.** An `ArtifactWitness<'Node,'Id>` adds three things to your node witness:
`Holes` (each hole your tree declares, with its value space, its ADDRESS — the absolute id-path,
which your witness mints — its name, and the names of the slots it was composed through), `Effect` (the two-axis effect class) and `Bind` (lower one argument to
your own edit). `Function.signature w name tree` derives the signature a caller sees.

```fsharp
let artifactW : ArtifactWitness<Item,string> =
    { Tree = nodew; IdW = idw; Holes = holesOf; Effect = fun _ -> Effect.pureDeterministic; Bind = bind }

let fill =
    Capability.create "outline.fill" (Function.signature artifactW "fill-reading" template) (Returns.Value AnyString)
let capabilities = CapabilityRegistry.register fill CapabilityRegistry.empty       // Result: a duplicate id is refused
```

Arguments are keyed by the hole's QUALIFIED NAME (`"celsius"`, or `"slotA.celsius"` for a hole
composed through slot `slotA`), never its address (`"report/temp"`), and `Function.toJsonSchema`'s
properties use the same keys, so a model's argument object is the invocation (section 4b). A capability declares what it answers — `Returns.Value` a space, or `Returns.Nothing` — and
the body's `'v` is yours, answering to that declaration.

**A query registry.** A `Query` declares typed parameters (keyed by NAME — a query has no holes), a
result `Schema`, an effect class and a `DataSource`; `QueryRegistry.register` adds it. Your resolver
answers with a `QueryResult` whose `Rows` table has that schema.

**The three outcomes.** A body (or resolver) answers in `Deferred<'T>`: `Ready v`, `Pending` (not
answered yet — the host correlates the later answer, for instance by `invocationKey`) or
`Failed m`. Dispatch returns `Result<Deferred<'v>, InvokeError>` (`QueryError` for a query), so a
call has exactly three outcomes: **settled** `Ok(Ready v)`, **pending** `Ok Pending`, **refused**
`Error e`, typed. A body's `Failed m` arrives as the refusal `BodyFailed m` (`ExecutionFailed` for a
query); `Ok(Failed _)` never escapes. `InvokeError.describe` / `QueryError.describe` turn a refusal
into one sentence a model can act on.

**Refused by default.** There is no deny flag: default deny is the registry's shape. A call reaches
your body only when its id is registered AND its arguments validate against the signature (in
space, no stray key, every required hole bound); every other call is refused before the body runs,
and an unregistered id is `NoSuchCapability` naming the registered ids.

**Certify, then re-express.** `capabilityLaws` / `queryLaws` certify Core's own fixtures and cannot
see yours. Hand the kit your registry, your body, your HOST path and a generator of the calls a
model could make:

```fsharp
let capabilitySeam : CapabilitySeamWitness<string> =
    { Registry = capabilities
      Dispatch = CapabilityRegistry.dispatch capabilities () None   // the path your surface really calls
      GenCall = genCall }                         // settled, pending and refused calls

let capabilityBody args (_: Capability) = fillBody args   // your body, handed each call

Conformance.capabilityLawsAt capabilitySeam capabilityBody seed iters
// and queryLawsAt querySeam resolver seed iters for a QuerySeamWitness
```

The family certifies the three outcomes, that a refusal runs no body, and that your host refuses
exactly what the registry refuses — and it reports itself starved, not green, if your generator never
reaches one of settled, pending or refused. Then dispatch through the very path you certified.

## 4b. Key a capability's arguments by qualified hole name (from `0.45.0`)

Until `0.45.0` an invocation bound each argument by the hole's address, and every refusal named
addresses. From `0.45.0` (Phase 712, DECISIONS.md D281) it binds by the hole's **qualified name**: the
names of the slots the hole was composed through, outermost first, then its own name, joined by `.`.
A hole declared directly in the artifact is its bare name. Each segment is one or more ASCII letters,
digits, `_` or `-`.

**What your witness adds.** `HoleDecl` has a new field, `Slots: string list`. A full-literal
construction fails with FS0764 until it sets it. A domain that never composes sets `Slots = []`. A
domain that composes records the slot's name when its `Bind` wires a slot argument in, and reports
the recorded names of a hole's ancestors in `Holes`. The reference witness in
`tests/Fuaran.Core.Tests.Fixtures/Reference.fs` keeps the name on the slot node it filled.

**What the gate refuses now.** A name with an empty segment or a character outside the grammar is
`IllFormedHoleName`. Two holes with one qualified name are `DuplicateHoleName`. Composition never
produces that pair, but a witness that declares two holes named `x` directly under one slot path does.
`DuplicateHoleAddr` stays, because `Function.apply`, `curry`, `compose` and `bindHandlers` still bind
the tree by address. A declaration written before `0.45.0` whose names repeat, or hold a space or a
`.`, is refused where it was admitted.

**What a caller and a host change.**
- An invocation's argument is `{"name": …, "value": …}`. An old document keyed by `addr` is refused
  `MissingField` at `args[i].name`.
- A pipeline invoke node's argument is `{"name": …, "source": …}`.
- The refusals carry `name` (`names` for `requiredArgsUnbound` and `nonTotalCapability`) where they
  carried `addr` (`addrs`).
- `Capability.repeatedAddrs` is `repeatedNames`.
- `FunctionRegistry.narrow` takes names.
- A content pack's bound holes are `BoundNames`, and its refusal is `UnknownBoundName`.
- A body that applies the artifact re-keys the typed arguments to addresses with
  `FunctionRegistry.addressed` before `Function.apply`.
- `invocationKey` and `invocationPreimage` are computed over names. A capture journalled under a
  key minted before `0.45.0` is not found by the same call after it.
- From `0.50.0` a host that journals through `EffectCapture` threads `invocationPreimage` as `eff`, not
  `invocationKey`: two invocations can share a key.

## 4c. Keep where a body runs in your own host (from `0.50.0`)

Until `0.50.0` a `Capability` carried a `Placement`, and Core read it nowhere. From `0.50.0` (Phase 711,
DECISIONS.md D333) the field, the types `Placement` and `IslandKind`, and the document's `placement`
member are gone.

**What a caller changes.** `Capability.create id signature placement result` is
`Capability.create id signature result`, and a record literal drops the field.
`ContractProjection.capabilityOf` and `ContractProjection.capabilities` drop the same argument. The
compiler names every site.

**What a host that used the value does instead.** It declares its own type for the places a body can run
in, keeps a map from capability id to that type beside its registry, and reads the map where it chooses
the body to hand to `dispatch`.

**What a stored document does.** A declaration that still has `placement` is refused, at that member, as
`UndeclaredMember`, under `Lenient` and `Strict` alike. Write it again from the declaration in code; a
generated file is regenerated. Editing the member out by hand gives the same document.

**Who has sites to change**, among the public consumers, each when it raises its Core version:
- `fuaran-dotnet`: the fast path, the render export and the program its Fable gate compiles.
- `fuaran-mvu`: the gate. `fuaran-live`: the pattern bank.
- `fuaran-rpc`: the method registration, the generator and its golden inventory.
- the `fuaran-core-idl` repository: its contract projection.
- `fuaran-core-rs`, `fuaran-ts` and `fuaran-go` write and read the member in codecs of their own. Each
  drops it and gains the refusal when it takes the `0.50.0` vectors.

## 5. If you want the theorems, not only the laws: pin the proof kit

The law families above SAMPLE a property at your witness; the proof kit lets you PROVE one — fold
confluence at your own algebra, with exactly one obligation (`independence_diamond` at your footprint
and apply) — and check it on a pinned F\* prover in your own gate. The kit is not a package and not a
set of files to copy (Phase 536). It is one release asset, `proofs-kit-<version>.tar`, attached to
this repository's `v<version>` release; you pin it by sha256 in `proofs/proofs-kit.json`:

```json
{ "kind": "proofsKitPin", "kit": "0.40.0", "asset": "proofs-kit-0.40.0.tar",
  "url": "https://github.com/Fuaran-Core/fuaran-core/releases/download/v0.40.0/proofs-kit-0.40.0.tar",
  "sha256": "<copies.json proofsKit.sha256 at that tag>" }
```

Your `proofs/check.ps1` (from the asset's `kit/templates/check.ps1`) verifies the asset's sha256
before anything runs and refuses any other bytes, then runs the engine from it with the asset's prover
pin, its runtime floor and its models, which you open read-only and never copy. Offline, build the
asset from a checkout of this repository (`pwsh proofs/kit/build-kit-asset.ps1`) and pass it with
`-KitAsset`; the sha is still verified. Moving to a newer kit is moving the pin, and the release notes
say what a kit change asks of you. The whole procedure is [`proofs/kit/README.md`](../proofs/kit/README.md),
"Adopting it" and "Importing a theorem".

## The caveats the first adoption surfaced (read these before you start)

- **F1 — `ReplaceChildren` is partial on leaves.** Your leaf kinds (`Paragraph`, `Cell`, …) can't
  hold children, so `withChildren` is a no-op on them. Supply `CanHold = Some isContainer` and
  dispatch real edits through `Ops.apply` / `canApply` under `OpScope.contained canHold` — they reject an insert/move
  under a leaf with `NotAContainer` instead of silently no-op'ing. Containment *legality* (which kind
  may parent which) stays yours; `canHold` answers only "can this node hold children at all".
- **F2 — conformance is witness-level *and* reducer-level.** `opAlgebra` certifies the tree witness
  (skeleton ops); your production reducer (`DocOp` apply, etc.) is certified separately by
  `Conformance.reducer`. Run both.
- **F3 — `Decode` returns `Result`.** `StreamWitness.Decode : string -> Result<'Op,string>` — most
  domains already have a `Result`-returning decoder, so just plug it in (no exception adapter).
- **F4 — hash format.** Core's chain payload differs from a hand-rolled one, so re-expressing changes
  the hashes; a domain with persisted streams migrates by sealing its converted state and continuing from
  it — a linear stream through `OpStream.Snapshots`, a lane DAG through `Dag.sealAt` (Phase 288), which
  seals an imported state without replaying the history that produced it.
- **F5 — typed actors.** Core's op-stream actor is the typed `Actor` (`Human` / `Agent`) since Phase
  320 (`0.0.1-alpha.13`), folded into the hash as step 3 shows; map your own actor type onto it at the seam.
- **F6 — the win.** Core's `fromJsonl` is portable (FSharp.Core only), so your Fable host can
  rehydrate and `verifyChain` a stream in-browser — which a `System.Text.Json` decoder can't.

## The dataframe path

The compute packages (the `Transform` pipeline and its reference evaluator, the typed delta, the
incremental seam, the columnar op algebra and the law families over them) are produced by their own
repository, [`Fuaran-Core/fuaran-core-compute`](https://github.com/Fuaran-Core/fuaran-core-compute);
which package ids and namespaces they carry, from which version, is stated once, in the README's
[Packages](../README.md#packages) section ("The compute strand is produced elsewhere").
Adopting the dataframe path is adopting that repository's packages: its `docs/` carry the
incremental-evaluation guide that used to be `docs/incremental-evaluation.md` here, and its
`conformance/laws/transform-laws.json` is the transform law corpus. Everything above this section —
the tree, the op-stream, the witnesses, `Fuaran.Core.Column` and the kit — is still this
repository's, and the compute packages are built over it.

A consumer that pinned this repository's `<Version>` for those four ids pins the compute repository's
for them instead: a second `PackageVersion` property, one per producing repository. The versions this
repository published of them (up to `0.32.0`) stay on nuget.org and keep restoring.

## What the declarative surfaces express

Before writing a host-side convention for an intent, read whether Core already states it, or has
decided not to. [`demand-census.md`](demand-census.md) carries the full grid with the file:line or
the decision behind each verdict (Phase 398, DECISIONS.md D128). The short form:

- **A query filters and orders, declared.** `Query.Where` is a closed conjunction of typed column
  predicates — `EqualTo`, the four range bounds (`GreaterThan`, `AtLeast`, `LessThan`, `AtMost`),
  `Contains` on a string column, `IsNull` / `IsNotNull` — and `Query.OrderBy` a column list with a
  direction each. Both are empty by default and then absent from the wire, so a declaration without
  them encodes exactly as before. A predicate's literal is a cell of its column's own type, and the
  registry and the declaration reader refuse anything else by name. Your resolver reads both from the
  `Query` it is handed; if it cannot apply one, it answers `ResolveFault.PredicateUnsupported` /
  `OrderUnsupported` and the caller receives `PredicateNotHonoured` / `OrderNotHonoured` — never
  answer rows the filter was not applied to. The capture key sees both, so a replay never answers
  one filter's rows for another's.
- **Pagination** is expressible: `PageSize`, the page token on input (`Query.invokePage` and the
  registry's paged dispatchers) and `NextPageToken` on the result.
- **Host-side by design on a query:** membership in a set (a disjunction — take the set as a
  parameter), string building, date arithmetic, and aggregation over the result. A query declares what
  to fetch, not what to compute.
- **The pattern bank** matches `contains` (an anchor's literal segments, in order, case-insensitively)
  and alternation between whole anchors (a pattern carries several; any one selects it). It does not
  capture: a `{…}` wildcard reads nothing into `Emit`, so a value in the sentence reaches your `Emit`
  only through the `Args` your host parses. Membership, null tests, date deltas and string building
  are your `Emit`'s.
- **The column layer** answers null tests (`Cell.isNull`), aggregation over a column
  (`Column.aggregate`) and THE cell order (`Cell.compare`). Scalar functions and transforms — substring,
  concatenation, date deltas, sorting and filtering as operations — are the compute repository's (see
  "The dataframe path" above).

## Verify

`./verify.ps1` builds the sample and runs its conformance report as part of the green gate. A clean
adoption prints `conformance: GREEN`.

## See also

- [`samples/adoption/Program.fs`](../samples/adoption/Program.fs) — the runnable template and the
  worked example, the invocable seams included.
- [`STABILITY.md`](../STABILITY.md) — which witness surfaces are stability-critical.
- [The dataframe path](#the-dataframe-path) — where `DataFrame`, `Column.Ops`, their law families,
  the dataframe facade and the incremental-evaluation guide live since Phase 258.
- [`construct-then-encode.md`](construct-then-encode.md) — certifying the authoring surface (step 2b
  above): why a codec round trip cannot see a widened builder, and how to answer for the family.
- [`../DECISIONS.md`](../DECISIONS.md) D28 — why the C# facade of step 2c shipped on one consumer,
  the Phase 231 re-measurement that removed it, and what would bring a C# veneer back.
