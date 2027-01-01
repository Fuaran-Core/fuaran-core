- **The package `Fuaran.Core.ContentAddress` is retired; its module is in `Fuaran.Core.Wire`** (Phase 801, DECISIONS.md
  D334) — class **breaking**; no version of the package is published from `0.50.0`. `ContentAddress.ofValue` and
  `ContentAddress.ofCanonicalText` keep their namespace, names, signatures, refusals and digests, so no source line and no
  stored address moves. `Fuaran.Core.Wire` still references `Fuaran.Core.Text` alone. **Migration:** delete the reference
  to `Fuaran.Core.ContentAddress`, reference `Fuaran.Core.Wire` if the project does not already, and rebuild. **The old
  package must not be restored beside Core `0.50.0`:** it defines the same module, and its published binary fails with
  `MethodAccessException` at the first digest, because `Fuaran.Core.Text` no longer grants it the internal constructor. A
  library that depends on the old package brings it in transitively: take that library's release over `0.50.0` first.
