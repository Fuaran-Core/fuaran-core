- **A fold visits every value a recursive record holds** (Phase 748, `Fuaran.Core.Idl.Codegen`, DECISIONS.md
  D308) — class **breaking**, the generated text and its answers; no managed surface moves. (1) A fold through a
  recursive record visits every value it holds, where it dropped a member naming a record already on the path:
  through `Chain { head: Tree; tail: Chain? }` three trees long it counts 4 of 4 values, where it counted 2, on
  both hosts. (2) Each record instantiation holding the union is folded by one function of its own, its value
  typed (a private `__fold_<instance name>` in the F# module, an unexported `__fold$<Union>$<instance name>` in
  the TypeScript one), so a member is read off the record its value is: a list of records whose label a later
  record declares no longer breaks the F# module's compile. (3) A record many paths reach is read and emitted
  once: a diamond of records of depth 20 generates in milliseconds, where it took 578 s and 170 M characters of
  F#. The visit order is unchanged. **Migration:** regenerate every module that requests `Derivation.Fold`. A
  fold whose union reaches a record moves its text, and a drift guard over it moves once; it visits the same
  values unless a record recurses, where it now visits the values it missed. A caller that counted on the missed
  values being absent reads them now.
