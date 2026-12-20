# Zero-boxing column equality and streaming `ColumnCodec` — 2026-12-19 — AMD64 Zen 5

100,000-row allocation and latency measurements for specialised `Vector.Equals` and `ColumnData.Equals` and streaming
`ColumnCodec.decode` and `ColumnCodec.encode`, before and after eliminating generic element boxing and full `JVal`
syntax-tree construction.

- **Machine:** AMD64 Family 26 Model 68 Stepping 0 (AuthenticAMD), 32 logical processors, Windows 10.0.26300.
- **.NET:** runtime 10.0.15 (SDK 10.0.203), Release build of `Fuaran.Core.Column` and its referenced packages.
- **Fable / Node parity:** Fable 5.0.0 (`fable-library-js` 5.0.0) under Node v22.23.4, verified byte-identical across
  all eight column types (`int`, `float`, `bool`, `string`, `date`, `timestamp` across all four `TimeUnit`s, `decimal`,
  `int64`), sliced vector views, `AllValid` and `Mask` validities, lenient decode forms, and every `ColumnError`
  refusal class.
- **Harness:** [`column-equality-codec.fsx`](column-equality-codec.fsx), run from the repository root after a Release
  build (`dotnet build src/Fuaran.Core.Column -c Release --nologo`, then
  `dotnet fsi --optimize+ benchmarks/results/column-equality-codec.fsx`). Each case executes in its own child process,
  builds its inputs outside the timed closure, verifies positive and negative falsifiers before timing, warms up for
  two seconds of wall-clock time, and samples over a five-second budget (5 to 2,000 samples).
- **Trees:** before, `f1d2dd0b`; after, the changes to `Vector.fs`, `ColumnData.fs`, and `ColumnCodec.fs` on top of
  `f1d2dd0b`.

## Equality boxing check (Debug vs Release on .NET 10)

Before specialising `Vector.Equals` and `ColumnData.Equals`, `VectorElements.equal` matched `box a, box b` against
`:? float` and fell back to `Unchecked.equals a b`:

- Under a **Debug** build (no tuple elimination or RyuJIT box-elision), comparing two 100,000-row `Vector<int>` values
  allocated **8,000,000 bytes** per call (two 24-byte boxed `int` objects plus a 32-byte match tuple per row), and
  comparing two 100,000-row `ColumnData` (`Floats`) values allocated **10,400,064 bytes** per call. After
  specialisation, `Vector<int>.Equals` allocates **0 bytes** and `ColumnData.Equals` allocates **0 per-row bytes**
  (96 bytes fixed outer match frame in unoptimised Debug, 0 bytes in Release), with zero primitive `box` instructions
  on any of the eight `ColumnData` cases (`Ints`, `Floats`, `Bools`, `Strs`, `Dates`, `Timestamps`, `Decimals`,
  `Int64s`).
- Under a **Release** build on .NET 10, RyuJIT already elided the non-escaping `box`+`isinst` pair (`0` heap bytes),
  while `GenericEqualityIntrinsic<'T>` and per-row `Validity` dispatch kept primitive comparisons scalar
  (0.17 to 0.42 ms at 100,000 rows). Specialising by vector element type (`MemoryExtensions.SequenceEqual` over
  `ReadOnlySpan<'T>` for `int`, `bool`, and `int64`, and monomorphic backing-array loops for `float` with `-0.0 = 0.0`
  and `NaN = NaN` and for `string`) accelerates 100,000-row comparisons by **5.0x to 71.6x**.

## Before (`f1d2dd0b`, Release)

| case | rows | samples | mean ms | median ms | p95 ms | allocated bytes / call | gen2 / call |
|---|---:|---:|---:|---:|---:|---:|---:|
| Vector.Equals (int) | 100000 | 2000 | 0.2274 | 0.1703 | 0.3407 | 0 | 0.000 |
| Vector.Equals (float) | 100000 | 2000 | 0.2518 | 0.2041 | 0.3611 | 0 | 0.000 |
| ColumnData.Equals (int, null-free) | 100000 | 2000 | 0.2046 | 0.2004 | 0.2161 | 0 | 0.000 |
| ColumnData.Equals (float, null-free) | 100000 | 2000 | 0.3178 | 0.2732 | 0.4928 | 0 | 0.000 |
| ColumnData.Equals (int64, masked) | 100000 | 2000 | 0.4480 | 0.4238 | 0.5982 | 0 | 0.000 |
| ColumnCodec.decode (int, null-free) | 100000 | 373 | 13.4004 | 8.4779 | 38.9206 | 14502210 | 0.040 |
| ColumnCodec.decode (float, null-free) | 100000 | 428 | 11.6969 | 8.0558 | 35.1862 | 15302176 | 0.047 |
| ColumnCodec.decode (float, values-only) | 100000 | 469 | 10.6666 | 6.9748 | 33.3748 | 15302033 | 0.045 |
| ColumnCodec.decode (timestamp_ms, null-free) | 100000 | 251 | 19.9590 | 15.0738 | 43.7524 | 40102412 | 0.064 |
| ColumnCodec.encode (int, null-free) | 100000 | 477 | 10.4808 | 9.0132 | 24.6687 | 42774713 | 0.029 |
| ColumnCodec.encode (float, null-free) | 100000 | 427 | 11.7096 | 9.7015 | 20.5897 | 44330805 | 0.030 |
| ColumnCodec.encode (timestamp_ms, null-free) | 100000 | 222 | 22.6638 | 22.7545 | 32.5184 | 63193963 | 0.401 |

## After (Release)

| case | rows | samples | mean ms | median ms | p95 ms | allocated bytes / call | gen2 / call |
|---|---:|---:|---:|---:|---:|---:|---:|
| Vector.Equals (int) | 100000 | 2000 | 0.0026 | 0.0025 | 0.0026 | 0 | 0.000 |
| Vector.Equals (float) | 100000 | 2000 | 0.0412 | 0.0407 | 0.0444 | 0 | 0.000 |
| ColumnData.Equals (int, null-free) | 100000 | 2000 | 0.0029 | 0.0028 | 0.0032 | 0 | 0.000 |
| ColumnData.Equals (float, null-free) | 100000 | 2000 | 0.0549 | 0.0546 | 0.0565 | 0 | 0.000 |
| ColumnData.Equals (int64, masked) | 100000 | 2000 | 0.0678 | 0.0694 | 0.0729 | 0 | 0.000 |
| ColumnCodec.decode (int, null-free) | 100000 | 977 | 5.1219 | 3.9786 | 8.2016 | 7056357 | 0.020 |
| ColumnCodec.decode (float, null-free) | 100000 | 837 | 5.9784 | 5.0605 | 9.9019 | 8504993 | 0.041 |
| ColumnCodec.decode (float, values-only) | 100000 | 1272 | 3.9323 | 3.3525 | 5.2582 | 2901939 | 0.031 |
| ColumnCodec.decode (timestamp_ms, null-free) | 100000 | 391 | 12.8015 | 8.5757 | 29.2246 | 16904783 | 0.049 |
| ColumnCodec.encode (int, null-free) | 100000 | 2000 | 1.9508 | 1.2018 | 2.8158 | 4980084 | 0.024 |
| ColumnCodec.encode (float, null-free) | 100000 | 851 | 5.8783 | 4.6723 | 11.2471 | 8749673 | 0.042 |
| ColumnCodec.encode (timestamp_ms, null-free) | 100000 | 679 | 7.3631 | 5.5968 | 19.3093 | 12780482 | 0.056 |

## Summary of deltas

- **Equality (`Vector.Equals` and `ColumnData.Equals`):** 0 boxed elements in both Debug (down from 8.0–10.4 MB) and
  Release (0 bytes); median Release latency drops from `0.1703 ms` to `0.0025 ms` (**68.1x**) on `Vector<int>`,
  `0.2004 ms` to `0.0028 ms` (**71.6x**) on `ColumnData` (`Ints`), `0.2732 ms` to `0.0546 ms` (**5.0x**) on
  `ColumnData` (`Floats`), and `0.4238 ms` to `0.0694 ms` (**6.1x**) on masked `ColumnData` (`Int64s`).
- **`ColumnCodec.encode`:** streams directly into a pre-sized `StringBuilder` with zero intermediate `JVal` or list
  allocations. 100,000-row allocations drop by **88.4 %** on `int` (`42.77 MB` → `4.98 MB`, median **7.5x** faster),
  **80.3 %** on `float` (`44.33 MB` → `8.75 MB`, median **2.1x** faster), and **79.8 %** on `timestamp_ms`
  (`63.19 MB` → `12.78 MB`, median **4.1x** faster, gen2 collections down from `0.401` to `0.056` per call).
- **`ColumnCodec.decode`:** streams directly through `Reader.read` (`Reader.ints`, `Reader.floats`, `Reader.strings`)
  without building a `JVal` document tree or synthesising a `JBool true` list when `validity` is omitted. On
  `values-only` (`AllValid`) input, 100,000-row `float` decode allocations drop by **81.0 %** (`15.30 MB` → `2.90 MB`:
  `2.10 MB` `ResizeArray` growth inside `Reader.floats` plus the `0.80 MB` adopted `float[]`, median **2.1x** faster).
  When an explicit 100,000-element `"validity":[true,...]` array is present on the wire, `Reader.items` and
  `Reader.value` inside `Fuaran.Core.Wire` contribute `5.60 MB` (`32 B` per-item closure plus `24 B` `JBool`, as
  `Fuaran.Core.Wire`'s public surface remains frozen in patch slot `0.49.1` with no `Reader.bools`), yielding net
  reductions of **51.3 %** on `int` (`14.50 MB` → `7.06 MB`, median **2.1x** faster), **44.4 %** on `float`
  (`15.30 MB` → `8.50 MB`, or **66.5 %** down from the earlier `25.39 MB` pre-substring-elision baseline), and
  **57.8 %** on `timestamp_ms` (`40.10 MB` → `16.90 MB`, or **62.8 %** down from `45.40 MB`, median **1.8x** faster).
