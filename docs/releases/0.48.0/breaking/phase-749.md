- **Every vocabulary the declaration check admits emits F# that compiles and an exact schema** (Phase 749,
  `Fuaran.Core.Idl.Codegen`, DECISIONS.md D309) — class **breaking**, the generated text and the refusals; no
  managed surface moves. (1) A name a backend would file twice is refused by that backend, by name. The schema
  refuses a kind, an op or a declaration taking no argument sharing one `$defs` name: it repeated the key, and a
  validator judged one by the other's definition. The F# module refuses a vocabulary type named as its own `Node`,
  `NodeKind`, `<Kind>Spec` or `CollectingDecoders`, or as a type it names at that arity: `JVal`, `DecodeError`,
  `DecodeCode`, `PathSegment`, `Defect<_>`, `Set<_>`, `NodeWitness<_,_>`, `Result<_,_>` or `Map<_,_>` (in the
  derived module, `KeyedWitness<_,_>`), or as a type whose encoder a helper defines (`Float`; with the wider-data
  helpers `Bytes`, `Int64`, `KeyedMap`, `Ordered`, `Set`). It refuses these with `rename the type`; before this
  change the module did not compile. (2) The F# module and its scaffold value build every union case qualified with
  its type arguments, so a generic union named `Choice`, `Result` or `Map` compiles: `Choice<'T>.Pick(v)` in a
  decoder, and `Slot<_>.Fixed(0.0)` for a default wherever it is an expression. The omit-at-default match keeps the
  unqualified spelling, which is the only one a pattern admits. (3) A plain record's omitted default is tested by a
  match where the record does not compare, so one holding a function-carrying union compiles; one that compares
  keeps its `=` test. (4) The int64 reader converts with `int64` after its canonical check: the same values, and no
  diagnostic under Fable 5. (5) A vocabulary with no kind emits an F# module with no node layer, and a schema whose
  `NodeKind` is `false`. (6) The schema states a presence-keyed slot per case, as the interpreter picks it. It
  accepted documents the interpreter refuses, 434 of 576 in one measurement. **Migration:** regenerate. An F# module
  whose generic or message-carrying union builds a case moves its text once: `Binding.Static(value)` becomes
  `Binding<'T>.Static(value)`, and a default `Slot.Fixed(0.0)` becomes `Slot<_>.Fixed(0.0)`, so a drift guard over
  it moves once. A schema reaching a presence-keyed union moves. A vocabulary now refused was emitted as a module
  that did not compile, or as a schema with a repeated key: rename the type it names.
