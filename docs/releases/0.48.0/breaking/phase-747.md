- **The TypeScript backend meets the F# backend's contract** (Phase 747, `Fuaran.Core.Idl.Codegen`, DECISIONS.md
  D307) — class **breaking**, three moves of the generated TypeScript. (1) The decoder restores an omit-at-default
  record member with the literal completed by its members' own defaults, at every depth, printed by the backend's
  one printer of a value (`Gen.typescriptValue`'s): where a record default's literal left out a member with a
  default, the encoder wrote `"count":undefined` for a document at the default, or threw a level down. (2) A
  presence-keyed union's declaration type declares, in each case, every other case's key absent
  (`{ b?: undefined; a: string } | { a?: undefined; b: number }`), so a value carrying two cases' keys, which the
  encoder throws on, no longer type-checks; `'k' in v` no longer narrows a holder to a case, and `v.k !== undefined`
  does. (3) The TypeScript module, declarations and value entries refuse a host-only member not typed `TFn` with
  the F# entries' refusal and sentence, where they emitted. **Migration:** regenerate the TypeScript modules and
  declaration files; a drift guard over a module whose record default omits a defaulted member, or over a
  declaration file reaching a presence-keyed union, moves once. Replace `'k' in v` narrowing of a holder with
  `v.k !== undefined`.
