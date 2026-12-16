- **The platform's SHA-256 on .NET, one walk for the render guard, and the DAG's namespace types in a file of their
  own** (Phase 781, `Fuaran.Core.Text`, `Fuaran.Core.Wire`, `Fuaran.Core.OpStream.Dag`) — class **internal**: no
  `api/` row, wire byte, digest or verdict moves. On .NET, `Hash.sha256Bytes`, `Hash.sha256HexOfBytes` and
  `Hash.sha256Hex` answer with `System.Security.Cryptography.SHA256.HashData` (about twelve times faster over 1 MiB
  on the measured machine, `benchmarks/results/2026-12-15-armv8-phase-781.md`); under Fable they run the pure FIPS
  180-4 body exactly as before, and the suite holds that body to the platform's digest on .NET over the known
  answers, the Unicode corpus and every length to 200 bytes. `Json.firstRenderFault` answers its three classes in
  one document-order walk instead of one walk a class, with the same priority, paths and sentences (about 0.4 of
  the guard's cost over a clean value). The DAG's namespace-level types (`DagNode`, `DagBreak`, `MergeConflict`,
  the append and reconcile faults) move to `DagTypes.fs`; `Dag` stays one file under DECISIONS.md D125. `proofs.json`
  row `host-sha256` says which digest each host computes with.
