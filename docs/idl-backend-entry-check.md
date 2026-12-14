# What a backend entry asks of the declaration check

Phase 751. A generator entry is handed an `Idl` value, not a declaration that was checked. D293.1 made the F\*
target ask the declaration check whole and left the other entries asking less. Four questions hang on that. This
note sets out each, with its options, and records the ruling (DECISIONS.md D303).

**How this was established.** Everything below was read from the sources at `6f6034df`. Nothing was run: no probe
vocabulary was built, and the cost of the check was not timed. Each build the ruling implies measures what its
change rests on before it changes anything, and says so in its own record.

## 1. What each entry asks today

| Entry | What it asks before it emits |
|---|---|
| `FStarTarget` (`partition`, `vocabularyModule`, `proofsModule`, the vectors modules) | the reference rule, then `Declare.errors` whole (`FStarModel.model`) |
| `Gen.fsharpTypes`, `fsharpModule`, `fsharpModuleWith`, `fsharpModuleDerived` | `Decl.laidOut`, then the reference rule |
| `Gen.jsonSchema`, `contractArgumentSchemas`, `methodArgumentsSchema` | `Decl.laidOut`, then the reference rule |
| `Gen.typescriptModule`, `typescriptModuleDerived`, `typescriptDeclarations`, `typescriptDeclarationsDerived` | `Decl.laidOut`, then the reference rule |
| `Gen.fsharpCodecModule`, `fsharpCodecModuleWith`, `fsharpValue`, `typescriptValue` | the reference rule (`Decl.referencesAppliedIdl`); what their emitters ask beyond it was not read |

`Decl.laidOut` asks `Declare.layoutErrors`, and only where the selection reaches an inline declaration
(`Decl.layoutFault`). `Declare.errors` is `layoutErrors` and everything else the check holds: the wire-shape, enum
and hosted-slot rules, names, presence conditions, defaults, annotations and the contract faults.

So a vocabulary handed to a `Gen` entry without the check is generated when its fault is not a layout fault, or when
it is one and the selection reaches no inline declaration. D293.1 names two such vocabularies: an alias spelt as a
key its object carries, and a declared default that is not canonical.

Three callers already ask the check whole before they go on: `Artifact`'s reader, `ContractProjection` and
`Proposal`. The command-line tool reads its vocabularies through the artifact reader. A caller that builds an `Idl`
in F# and calls an entry asks nothing unless it chooses to.

The F\* target pays for the check more than once today: `FStarTarget.partition` builds a model for each kind, and
each model asks the check whole.

## 2. Should every entry ask the whole check?

| Option | What it costs | What it moves |
|---|---|---|
| **A. Each entry asks `Declare.errors` itself** | one whole check a call; a caller generating ten artefacts from one vocabulary checks it ten times | no signature; a refused vocabulary is refused in the check's words at every entry |
| **B. The check mints a checked vocabulary, and every entry takes only that** | every public entry's signature changes, which is breaking for every caller; the tests that hand a refused vocabulary to a backend lose their way in | the check runs once a vocabulary; no entry, and no entry added later, can be handed an unchecked one |
| **C. Leave it** | nothing | nothing; the documents keep saying which entries ask what |

Under B the checked value is opaque: the check is its only constructor, and the reader of an artifact, which already
asks the check, answers one. A backend's own refusal of a layout the check refuses (`Decl.laidOut`,
`Decl.undeclaredSibling` and the arms D293.2 kept for a match's totality) is then unreachable from the public
surface. Each goes with the test that pinned it, or the test moves to the check.

A was recommended first, because it leaves every signature alone. That weighed one breaking release too heavily
against a guarantee that holds for good. The gap this note describes exists because each entry has to remember to
ask: D293 closed it for one target and left it open for four. B is the only option under which that cannot recur.
The library is before `1.0`, and Phase 802 is about to give the IDL packages a repository and a version line of
their own, so the signatures are cheapest to change now.

**Ruled: B.** The build is sequenced before Phase 802's cut, or lands with it.

## 3. The F\* model's `admitted` refusal

`FStarModel.fieldVariants` ends by refusing a presence condition over a sibling "which the model does not hold as a
member of its own" (`admitted`). A sibling is not a member of its own in the model in two cases: it is host-only, or
it holds an inline declaration, whose members are laid on the holder under its name.

The declaration check refuses both before the model is built. Its presence-condition rules refuse a condition naming
a sibling that is undeclared, the member itself, itself conditional, or never on the wire; `layoutErrors` refuses a
condition naming a field that "holds no member of its own". Since D293.1 the model is reached only behind
`Declare.errors`. No test names the refusal's sentence. Read this way it is unreachable; that is a reading, not a
measurement.

| Option | What it costs | What it moves |
|---|---|---|
| **A. Delete it** | a test that shows it unreachable, written first | the function and its sentence go; the check's refusal of each shape it guarded is pinned |
| **B. Keep it, with a test that calls the inner function** | a test over an internal entry | the sentence is pinned; the code stays for a case the check already refuses |
| **C. Keep it untested** | nothing | nothing |

**Ruled: A.** The build first draws vocabularies the check admits and shows none reaches the refusal. If one does,
the build stops and reports it, and this ruling is reopened.

Under ruling 2 the question narrows further: the model is handed a checked vocabulary, so the refusal has no caller
that could reach it by any route.

## 4. Holder forms in neither certified vocabulary

D286.8 put the holders of a presence-keyed union that the layout vocabulary does not reach into a second certified
vocabulary, on the rule that a generator must not emit a proof script nobody has checked. It also recorded what was
left: a form in neither vocabulary "is still emitted by the same generator and is not checked: a union of five or
more cases, a key three cases synthesise, a presence-keyed union on an op". The ladder row
`layout-holders-vocabulary-generated-model` says the same.

The certified bound, as the two vocabularies declare it: unions of up to four cases, a key that two cases
synthesise, and the holders they name (a kind, a plain record, a tagged case, a type-parameterised union's case).

| Option | What it costs | What it moves |
|---|---|---|
| **A. Refuse a form past the bound, by name** | a caller with such a vocabulary gets no model for the kind, and the partition names why | nothing unchecked is emitted; moving the bound is a certification run |
| **B. Certify the three forms** | prover time on every proof leg (the holders vocabulary is recorded at 12 seconds for the model and 75 for the proofs) | the bound moves to five cases and three synthesisers; six and four stay unchecked, because the family has no upper end |
| **C. Leave it** | nothing | the row keeps saying so |

Two of the three forms are unbounded families, so B moves the line without removing it. A makes D286.8's rule true
of everything the target emits.

**Ruled: A.** The build first measures which forms the target emits today. The F\* sources do not name a
vocabulary's ops, so the target may emit nothing for an op holder; if so there is nothing to refuse there, and the
row's example is corrected instead. Phase 752 reads this ruling for which holder forms the F\* reading covers.

## 5. A contract method's argument and result types

The stability classifier judges a field's type at the instantiation (`DiffInstances.judge`, Phase 732): a type
written differently that is the same type at every instantiation the vocabulary reaches is `FieldTypeRestated`, not a
wire move. A contract method's argument and result are compared as written (`DiffChanges.diffMethod`: `old.Wire <>
x.Wire`, `b.Result <> a.Result`).

A pair the two rules judge differently, by reading: a generic record whose two parameters are reordered, with every
reference rewritten to match. No document moves. A field holding the reference reads `Restated`; a contract argument
holding it reads `ArgumentTypeChanged`, which is breaking. The build constructs this pair as its first fixture.

The written rule over-reports and does not miss a break. A declaration's own rows are judged at every instantiation
a contract reaches, because `DiffInstances.roots` and `reached` both walk contract arguments and results.

| Option | What it costs | What it moves |
|---|---|---|
| **A. Contract rows go through the judge** | the change list gains restated rows for an argument and a result, which is a change to the classifier's own surface; D260's rules are amended | a rewrite that moves no document stops forcing a breaking verdict on a contract |
| **B. Keep the written rule** | nothing | the documents state that a restated generic reads as breaking on a contract |

**Ruled: A.**

**Not built: the rows stay judged as written (DECISIONS.md D311).** Before the build changed anything it measured
the pair. It moves no document, and it does move the capability a contract projects: a structured argument or result
is a `Document` space named by its written type, so the restated method projects another space, and three seams that
compare spaces across revisions refuse it. A contract method's argument and result types are therefore compared as
written, a move of either stays breaking, and the change list's surface does not move. Judging them at the
instantiation waits on the projection giving an argument and a result the space of the type at the instantiation.

## What the ruling implies

Four builds, each a phase of its own:

1. The checked vocabulary type, taken by every entry (breaking), before or with Phase 802's cut.
2. The deletion of `admitted`, behind its unreachability test.
3. The F\* target's refusal of a holder form past the certified bound.
4. The contract rows through the instantiation judge. Not built: they stay judged as written (D311).

A caller of any entry adopts the first at its next raise of the pin.
