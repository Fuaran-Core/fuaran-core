- **A declared value on a cycle whose encoding never ends, or whose value never ends, is refused by name** (Phase
  896, `Fuaran.Core.Idl`, DECISIONS.md D318) — class **breaking**, a vocabulary the declaration check newly refuses
  and an encoder error where the process died; no public member moves. `Declare.check` (and `Declare.errors`,
  `Artifact.parse` and every reader behind it) reads each declared value, a member's omit-at-default value and a
  value a presence-keyed case synthesises, and refuses each on a cycle of one of two kinds (operator rulings
  2026-12-14 and 2026-12-16), at its own path, naming a cycle from it member by member. A cycle through values that
  hold the next member, or are of a case that synthesises the next value, is refused as `<owner>, field '<f>': the
  value declared there depends on itself through <a> -> <b> -> <a>, each holding a value whose encoding needs the
  next one's, so its encoding never ends; …`: `R { n: list<R> }` omitted at `[R{n=[]}]`, and a case synthesising a
  value that holds the same case. Where these killed the check, the artifact reader and the encoder with a stack
  overflow, the check now answers, and `Encode.encode` handed such a vocabulary unchecked answers `Error` in the same
  words. A cycle through values that leave the next member out, which then stands for its default, is refused as
  `… the value declared there holds itself through …, so its value never ends; …`: `R { r: R }` omitted at `R{}`,
  `R { m: Box }` omitted at `Box{o=R{}}` with `Box { o: R? }`, and `R { n: list<R> }` omitted at `[R{}]`. The check took
  these before, and the F# and TypeScript generators died expanding the first two. A cycle that mixes the two kinds,
  and a value with no cycle, are taken as before. The rule runs after the nesting rules of D316, and its refusal is
  the check's whole answer. **Migration:** none for a vocabulary whose declared values hold no value that depends on
  itself: no committed or published vocabulary Core reads does. A vocabulary the check now refuses declares a value
  an encoder cannot finish writing, or one a strict host cannot hold. Break the cycle the refusal names: declare one
  member on it with a default that holds no value of the declarations on the cycle (`n` omitted at `[]`), or make
  that member `Optional`.
