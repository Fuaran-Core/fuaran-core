- **`0.47.1` publishes `0.47.0`'s content** (Phase 617's landing, `docs/releases/0.47.0.md`) — class **internal**:
  no public signature, wire byte or verdict moves from `v0.47.0`. That tag was placed on `f0855798` before its
  heading turned, so the publish workflow refused it and no `0.47.0` package was ever published; every entry of
  [`0.47.0`](0.47.0.md) reaches a consumer in this version. **Migration:** a consumer moving from `0.46.0` reads
  `0.47.0`'s entries; nothing else changes.
