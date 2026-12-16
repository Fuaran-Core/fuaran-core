- **A type expression nests at most 64 levels, at every gate that reads one** (Phase 750, `Fuaran.Core.Idl`,
  DECISIONS.md D316) — class **breaking**, a vocabulary the declaration check newly refuses and two public
  members added. A level is one type: `int` is one level, `list<int>` two, `Box<list<int>>` three, and a reference
  to a named type is one level whatever it names; no value's depth is limited. `TypeDepth.limit` (`64`, operator
  ruling 2026-12-15) and `TypeDepth.measure` are public. `Declare.check` (and `Declare.errors`) measures every
  declared type expression first, without recursion, and refuses one deeper than the limit at its path, as
  `<owner>, field '<f>': its type nests deeper than 64 levels, the limit on a type expression's nesting, where a
  reference to a named type is one level whatever it names; declare an inner type as a record or a union of its
  own and name it here`, as the check's whole answer. Where none is, a member of a generic declaration whose type
  passes the limit at an instantiation the vocabulary reaches (`W<T> { v: list^32<T> }` held at
  `W<list^32<int>>`) is refused at the member in the same words, naming the instantiation (`… field 'v': at
  W<…> its type nests …`); a declaration with no finite set of instantiations keeps the answers it had. A literal
  is held to the bound where it is read: an omit-at-default value or a declared default that descends through a
  declaration growing its own argument (`G<T> { next: G<list<T>> }`, `H<T> { g: G<T> = <n deep through next> }`)
  is read at a deeper type at each level, and the check refuses the member where reading it would need a type past
  the limit, as `<owner>, field '<f>': the omit-at-default value is read at a type that nests deeper than 64
  levels, …` (naming the instantiation where the literal is read at an argument). A value a presence-keyed case
  synthesises is held alike, at the member it synthesises (`<union>, case '<c>': the value it synthesises for member
  '<m>' is read at …`), and so is a contract argument's omit-at-default value (`method '<c.m>': argument '<a>': the
  omit-at-default value is read at …`); `Gen.fsharpValue` and `Gen.typescriptValue` refuse a value read past the
  limit, or handed at a type past it, as an `UnsupportedConstruct` in the same words.
  `Artifact.parse`, `parseDetailed`, `ofJson`, `ofJsonDetailed`, `identityOfJson` and `codecWith`'s reader measure
  each type object on the parsed document before decoding it, and refuse one past the limit as `SchemaFault`
  "expected a well-formed vocabulary" at its path, in the check's words; the JSON reader's own depth limit is
  unchanged and still answers past it. `Artifact.render`, `renderWith`, `json`, `jsonWith` and `codecWith`'s
  writer raise an `ArgumentException` naming each type past the limit before they write anything, and
  `Sample.trySampleNodes` refuses such a vocabulary in the check's words before it draws. The walks over a
  declaration graph that generation shares are iterative, so a chain of 10,000 records is processed by every
  stage. The sampler draws again, in a strict mode, a node whose draw would be refused, from the generator state
  that draw started at: a record or a union recursing at two optional positions draws, and every stream that drew
  before draws the same values. A draw still refused says `every draw at the depth floor recurses 24 levels deeper:
  it has no finite value, or none within that depth` (it said `it has no finite value`, which was false of a long
  required chain). Generated code now declares what it names through a tuple, a set or a keyed map: a record, a
  union or an enum reached only through one was named, with its codec, by `Gen.fsharpModule`,
  `fsharpModuleDerived`, `typescriptModule` and `typescriptModuleDerived` and never declared, so the module did not
  compile. **Migration:** a vocabulary that writes a type more than 64 levels deep declares an inner type as
  a record or a union of its own and names it there; one whose literal is read past the limit writes a shallower
  literal or a declaration that does not grow its argument, and so does a caller of `Gen.fsharpValue` or
  `Gen.typescriptValue` handing such a value; a caller of `Artifact.render` over a vocabulary no check
  admitted handles the `ArgumentException`; a consumer that pins the sampler's refusal sentence moves its pin.
