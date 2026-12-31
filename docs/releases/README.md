# Fuaran.Core — the release ledger

One file per version slot, newest first: what each version changed, the class it was cut as,
and, for a released slot, its release record. The contract every version is held to — the
versioning policy, the surface classes, the stability-critical surfaces, the witness freeze —
is [`STABILITY.md`](../../STABILITY.md); this directory is its ledger.

Each entry below carries the heading its slot file opens with, word for word, and is rendered from
the slot files: the `Release ledger` family holds the entries to that render
(`CORE_APPROVE_DOCS=ledger-index` rewrites them), so a slot is added or re-headed in its own file,
never here. A tag without a file, or a file that does not open with its own heading, is red. A tagged
slot is headed `released <date> as v<version>` and the untagged standing `<Version>` is headed
`DRAFT`. This index is what `Directory.Build.props` points a downstream version check at (`<FuaranStabilityRecord>`).

While a slot is the standing DRAFT its entries are files of their own beside its file,
`<version>/<class>/<name>.md` (`<class>` one of `breaking`, `additive` or `internal`; `<name>` `phase-<n>` or
`pr-<n>`), each holding its bullet exactly as it will print, so two changes in flight never edit one file. The act
that closes the slot (the release commit, with `CORE_APPROVE_DOCS=ledger-index`, or `open-slot`'s advance) prints
them into the slot's file, a section per class, and removes them (DECISIONS.md D274).

## 0.50.0 — DRAFT

[`0.50.0.md`](0.50.0.md)

## 0.49.2 — released 2026-12-22 as `v0.49.2`

[`0.49.2.md`](0.49.2.md)

## 0.49.1 — released 2026-12-20 as `v0.49.1`

[`0.49.1.md`](0.49.1.md)

## 0.49.0 — released 2026-12-16 as `v0.49.0`

[`0.49.0.md`](0.49.0.md)

## 0.48.0 — released 2026-12-15 as `v0.48.0`

[`0.48.0.md`](0.48.0.md)

## 0.47.2 — never released; its entries ship in `0.48.0`

[`0.47.2.md`](0.47.2.md)

## 0.47.1 — released 2026-12-03 as `v0.47.1`

[`0.47.1.md`](0.47.1.md)

## 0.47.0 — released 2026-12-03 as `v0.47.0`

[`0.47.0.md`](0.47.0.md)

## 0.46.0 — released 2026-11-28 as `v0.46.0`

[`0.46.0.md`](0.46.0.md)

## 0.45.1 — never released; its entries ship in `0.46.0`

[`0.45.1.md`](0.45.1.md)

## 0.45.0 — released 2026-11-21 as `v0.45.0`

[`0.45.0.md`](0.45.0.md)

## 0.44.1 — released 2026-11-20 as `v0.44.1`

[`0.44.1.md`](0.44.1.md)

## 0.44.0 — released 2026-11-19 as `v0.44.0`

[`0.44.0.md`](0.44.0.md)

## 0.43.1 — never released; its entries ship in `0.44.0`

[`0.43.1.md`](0.43.1.md)

## 0.43.0 — released 2026-11-16 as `v0.43.0`

[`0.43.0.md`](0.43.0.md)

## 0.42.0 — released 2026-11-10 as `v0.42.0`

[`0.42.0.md`](0.42.0.md)

## 0.41.0 — released 2026-11-07 as `v0.41.0`

[`0.41.0.md`](0.41.0.md)

## 0.40.3 — released 2026-10-23 as `v0.40.3`

[`0.40.3.md`](0.40.3.md)

## 0.40.2 — released 2026-10-22 as `v0.40.2`

[`0.40.2.md`](0.40.2.md)

## 0.40.1 — released 2026-10-21 as `v0.40.1`

[`0.40.1.md`](0.40.1.md)

## 0.40.0 — released 2026-10-21 as `v0.40.0`

[`0.40.0.md`](0.40.0.md)

## 0.39.0 — released 2026-10-20 as `v0.39.0`

[`0.39.0.md`](0.39.0.md)

## 0.38.1 — released 2026-10-16 as `v0.38.1`

[`0.38.1.md`](0.38.1.md)

## 0.38.0 — never released; its entries ship in `0.38.1`

[`0.38.0.md`](0.38.0.md)

## 0.37.0 — released 2026-10-12 as `v0.37.0`

[`0.37.0.md`](0.37.0.md)

## 0.36.0 — released 2026-10-08 as `v0.36.0`

[`0.36.0.md`](0.36.0.md)

## 0.35.2 — released 2026-10-07 as `v0.35.2`

[`0.35.2.md`](0.35.2.md)

## 0.35.1 — released 2026-10-06 as `v0.35.1`

[`0.35.1.md`](0.35.1.md)

## 0.35.0 — never released; its entries ship in `0.35.1`

[`0.35.0.md`](0.35.0.md)

## 0.34.0 — released 2026-10-02 as `v0.34.0`

[`0.34.0.md`](0.34.0.md)

## 0.33.0 — released 2026-10-01 as `v0.33.0`

[`0.33.0.md`](0.33.0.md)

## 0.32.0 — released 2026-09-26 as `v0.32.0`

[`0.32.0.md`](0.32.0.md)

## 0.31.0 — released 2026-09-26 as `v0.31.0`

[`0.31.0.md`](0.31.0.md)

## 0.30.1 — never released; its entries ship in `0.31.0`

[`0.30.1.md`](0.30.1.md)

## 0.30.0 — released 2026-09-23 as `v0.30.0`

[`0.30.0.md`](0.30.0.md)

## 0.29.0 — released 2026-09-21 as `v0.29.0`

[`0.29.0.md`](0.29.0.md)

## 0.28.0 — released 2026-09-20 as `v0.28.0`

[`0.28.0.md`](0.28.0.md)

## 0.27.0 — released 2026-09-19 as `v0.27.0`

[`0.27.0.md`](0.27.0.md)

## 0.26.1 — never released; its entries ship in `0.27.0`

[`0.26.1.md`](0.26.1.md)

## 0.26.0 — released 2026-09-17 as `v0.26.0`

[`0.26.0.md`](0.26.0.md)

## 0.25.0 — the proof programme's certification leg, and the hardening policy's undeclared half — released 2026-09-15 as `v0.25.0`

[`0.25.0.md`](0.25.0.md)

## 0.24.0 — the apply-engine correctness programme and the proof programme's contract changes — released 2026-09-15 as `v0.24.0`

[`0.24.0.md`](0.24.0.md)

## 0.23.0 — the Core API asks routed here from the UI tier (Phase 125) — released 2026-09-13 as `v0.23.0`

[`0.23.0.md`](0.23.0.md)

## 0.22.0 — released 2026-09-12 as `v0.22.0`

[`0.22.0.md`](0.22.0.md)

## 0.21.0 — released 2026-09-07 as `v0.21.0`

[`0.21.0.md`](0.21.0.md)

## 0.20.0 — released 2026-09-04 as `v0.20.0`

[`0.20.0.md`](0.20.0.md)

## 0.19.0 — released 2026-09-04 as `v0.19.0`

[`0.19.0.md`](0.19.0.md)

## 0.18.0 — released 2026-09-02 as `v0.18.0`

[`0.18.0.md`](0.18.0.md)

## 0.17.0 — released 2026-08-30 as `v0.17.0`

[`0.17.0.md`](0.17.0.md)

## 0.16.0 — no release tag; recorded from the version history

[`0.16.0.md`](0.16.0.md)

## 0.15.0 — released 2026-08-28 as `v0.15.0`

[`0.15.0.md`](0.15.0.md)

## 0.14.0 — released 2026-08-27 as `v0.14.0`

[`0.14.0.md`](0.14.0.md)

## 0.13.0 — released 2026-08-26 as `v0.13.0`

[`0.13.0.md`](0.13.0.md)

## 0.12.0 — released 2026-08-21 as `v0.12.0`

[`0.12.0.md`](0.12.0.md)

## 0.11.0 — released 2026-08-21 as `v0.11.0`

[`0.11.0.md`](0.11.0.md)

## 0.10.0 — no release tag; recorded from the version history

[`0.10.0.md`](0.10.0.md)

## 0.9.0 — no release tag; recorded from the version history

[`0.9.0.md`](0.9.0.md)

## 0.8.0 — no release tag; recorded from the version history

[`0.8.0.md`](0.8.0.md)

## 0.7.0 — no release tag; recorded from the version history

[`0.7.0.md`](0.7.0.md)

## 0.6.0 — released 2026-08-21 as `v0.6.0`

[`0.6.0.md`](0.6.0.md)

## 0.5.0 — no release tag; recorded from the version history

[`0.5.0.md`](0.5.0.md)

## 0.4.0 — no release tag; recorded from the version history

[`0.4.0.md`](0.4.0.md)

## 0.3.0 — released 2026-08-19 as `v0.3.0`

[`0.3.0.md`](0.3.0.md)

## 0.2.1 — released 2026-07-31 as `v0.2.1`

[`0.2.1.md`](0.2.1.md)

## 0.2.0 — released 2026-07-26 as `v0.2.0`

[`0.2.0.md`](0.2.0.md)

## 0.1.11 — released 2026-07-24 as `v0.1.11`

[`0.1.11.md`](0.1.11.md)
