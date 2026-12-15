# The order a generated fold visits a value's members in

Phase 754. `Derivation.Fold` emits a fold over a self-recursive union. This note asks in what order that fold visits
the members of one value, sets out the options and records the ruling (DECISIONS.md D304).

**How this was established.** The generator was read at `6f6034df`, and the one requester found was read at its head
of 2026-12-12. Nothing was run. Which corpus vectors and located findings move was not measured; the adoption
measures it first.

## The order today

The fold is preorder: a value, then the values it holds. Among the values one value holds, the order is the
declaration's. `DeriveTraversal.foldPlan` takes each case's self-holding fields "by position", each record that
holds the union is folded by a function of its own, which walks the record's members as `Decl.recordFieldsAt` lists
them (DECISIONS.md D308, Phase 748), and `foldMembers` threads the state through them left to right. The TypeScript fold is printed from the same derivation through another `FoldPrinter`, so the two hosts
agree, and move together.

A canonical document holds an object's members by key. So the two orders differ wherever a declaration does not
list its members in key order. In the UI vocabulary's action union, a confirmation declares its prompt, then the
action on confirm, then the action on cancel; the document holds `onCancel`, `onConfirm`, `prompt`. A choice declares
`whenTrue` before `whenFalse`; the document holds `whenFalse` first.

## Who depends on it

`fuaran-dotnet` requests the fold for its action union (`Derivation.Fold "Action"`). It is the one requester found
among the repositories that were read. `fuaran-rpc`, `fuaran-mvu`, `fuaran-transport` and `fuaran-client-effects`
were not read.

It calls the generated fold at ten sites:

| Site | What it folds to | Depends on the order |
|---|---|---|
| the renderer, twice; the server-driven driver | whether any action matches | no |
| the binding walk, four times | the calls, closures, uses and state declarations, as lists; the first declaration of a state key is the seed that takes effect | yes |
| the inert-affordance findings | a list of findings | yes |
| the dead-on-decode findings | a list of findings | yes |
| the structural query | a list of carried values | yes |

fuaran#2381 made that host's binding walk record every member in document order, and kept one exception, written
in its `STABILITY.md`: inside one action value, the nested actions follow the generated fold. Every other caller of
the fold inherits the same order without saying so.

## The options

| Option | What it costs | What it moves |
|---|---|---|
| **A. Declaration order (today)** | nothing here | nothing; the exception stays written, and a host needs the vocabulary's declaration order, which a document does not carry, to reproduce a walk |
| **B. Document order** | the generated output of every fold changes at the requester's next regeneration, on both backends; inside one action value the order of findings and the seed that takes effect can change | every walk built on a generated fold reports in the order the document's bytes hold; the exception goes |
| **C. The request names its order** | two orders, each built and tested in both backends, for good | nothing until a requester opts in |

B gives one rule that a reader can check against a document alone: the fold visits members by canonical key, a
list in index order. A needs the vocabulary beside the document. C keeps A alive to spare one regeneration.

**Ruled: B**, on both backends.

## What the build must settle

- **The key a member is ordered by.** It is the member's canonical key on the object that holds it, the key the
  encoder writes. A member an inline declaration lays on its holder is ordered among the holder's keys. A host-only
  member is on no document and holds no value of the union.
- **Phase 748.** That phase changes which values a fold visits (every value a recursive record holds). The order
  rule is stated over the visit set that phase leaves, so the two land in one regeneration for a requester, 748
  first or together.
- **The projections.** `Derivation.Projections` reads a named field and visits nothing in order; it does not move.

## The rule as built (DECISIONS.md D314, Phase 881)

The fold visits every value where its bytes start in the canonical document. The values one value holds are
visited by the ordinal order of the keys they are written under where the vocabulary sorts its keys
(`KeyOrder.Sorted`), and in the order the encoder writes them where it declares its key order (`Declared`): a
holder's members as declared, an inline record's members at its field as declared, and a presence-keyed case's
members in its union's roster order. A list is visited in index order and a map by its keys.

Preorder means that a value is visited before the values it holds, not that what it holds is visited together
(operator ruling, 2026-12-15). A presence-keyed union laid on a record has no object of its own: its members are keys
of the record. Where the record writes another member's key between such a value's keys, what that member holds is
visited between the value's members. With `R { x: Tree?; y: R list }` and `Tree` presence-keyed (`A { ka; z: R }`,
`B { kb }`) laid on `R` at `x`, the document `"ka":"1","z":{"ka":"2","y":[{"kb":3,"y":[]}],"z":{"kb":5,"y":[]}}` is
visited A1, A2, B3, B5: `R`'s `y` sorts between `A2`'s `ka` and `z`.

A presence-keyed value is entered at the first key its case writes in that document. An optional member, or one
omitted at its default, counts only when it is written, tested by the encoder's own default test. An inline record's
members are walked by its holder, among the holder's keys.

## What the ruling implies

Two builds, each a phase of its own: the generator's fold in document order, here; and the adoption in
`fuaran-dotnet`, which regenerates, measures which vectors and findings move, and removes the exception from its
`STABILITY.md`.
