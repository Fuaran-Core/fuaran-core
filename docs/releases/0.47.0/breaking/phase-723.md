- **A layout refusal's rationale is true of an alias fault** (Phase 723, `Fuaran.Core.Idl.Codegen`) — class
  **breaking** in its text alone: no public signature, wire byte or verdict moves. The `UnsupportedConstruct`
  every backend answers for a layout the declaration check refuses carried the rationale `GP5: a backend lays an
  inline declaration out as the declaration check leaves it, or refuses it by name`, printed after an alias fault
  too, which is no inline declaration's. It now reads `GP5: a backend lays a declaration out as the declaration
  check leaves its layout, or refuses it by name`. **Migration:** a consumer that matched the old rationale text
  matches the new one; one that reads the construct, `a layout the declaration check refuses (<fault>)`, is
  unaffected.
