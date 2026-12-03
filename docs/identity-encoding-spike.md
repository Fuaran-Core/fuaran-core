# Identity encoding spike: a value-to-CBOR identity, and whether it survives a JSON round trip

Phase 766. A measurement, not a contract: the encoder lives in the test project
(`tests/Fuaran.Core.Tests/CborIdentitySpike.fs`), beside the other spikes, and no package, public surface or
conformance file depends on it. Its evidence is `tests/Fuaran.Core.Tests/CborIdentitySpikeTests.fs`, which the
gate runs, and the vector table [`identity-encoding-spike-vectors.json`](identity-encoding-spike-vectors.json),
which that suite writes and holds byte for byte (`FUARAN_REGEN=identity-encoding-spike-vectors` rewrites it).

The question: if a value's identity is SHA-256 over a deterministic CBOR encoding of the value rather than over
JSON text, does the identity survive the value crossing a JSON hop? `JVal` normalises numbers: `JFloat 2.0`
renders `2` and reads back as `JInt 2`, and under the store renderings `JFloat -0.0` renders `-0` and reads back
as `JInt 0`. An identity that told `1.0` from `1` would change at every hop. RFC 8949 section 4.2.2 leaves that
choice to the protocol, so the spike fixes one rule and measures it.

## The encoding under test

RFC 8949 section 4.2.1 deterministic encoding: preferred serialisation (every head in its shortest form),
definite lengths only, and a map's keys in the bytewise lexicographic order of their encodings. A `JObj` is a
map with text keys, a `JArr` an array, a `JStr` a text string, a `JBool` the simple values `f4` / `f5`.

The numeric rule:

1. A `JInt`, and a `JFloat` whose value is an integer in [-2^64, 2^64 - 1], is encoded as that integer (major
   type 0 or 1). So `JFloat 1.0` and `JInt 1` are one value, and every zero, `-0.0` included, is `00`.
2. Every NaN is the one half-width quiet NaN, `f9 7e 00`. The infinities are half-width, `f9 7c 00` and
   `f9 fc 00`.
3. Any other float takes the shortest of half, single and double width that holds it exactly.

The integer range in rule 1 is the range CBOR's major types 0 and 1 hold without a bignum tag. An
integer-valued double outside it (2^64, `1e20`, the largest finite double) is encoded by rule 3. That edge is a
choice the spike makes; the vectors show both sides of it.

The encoder refuses what the spine's guard (`Json.firstRenderFault`, with non-finite floats admitted) refuses:
an ill-formed string, in a value or a key, and a repeated member name. The identity is SHA-256
(`Hash.sha256Bytes`) over the encoding.

## Results

### The encoder writes RFC 8949's bytes

- Every RFC 8949 Appendix A example the value model can hold (41) encodes exactly as the RFC writes it.
- Six Appendix A floats are integers under rule 1, and encode as the integer: `0.0` and `-0.0` as `00`
  (the RFC's preferred `f9 00 00` / `f9 80 00`), `1.0` as `01`, `65504.0` as `19 ff e0`, `100000.0` as
  `1a 00 01 86 a0`, `-4.0` as `23`. These are the rule's departures from preferred serialisation, and the only
  ones.
- 300,000 numbers (100,000 random double bit patterns, 100,000 random singles, 100,000 random halves; each
  output width and the integers are each hit more than 1,000 times) encode exactly as an oracle built from
  .NET's own `Half`, `float32`, `BitConverter` and `uint64` encodes them.

### The JSON hop

The hop is: the guarded canonical writer under each of the four renderings in `Rendering.all` (`V1`, `V2`,
`CrossHost`, `Declared`), then `Json.parse`; the identity survives when the identity of what is read back
equals the identity of the value.

**The number edge cases (49 vectors).** Both zeros; `1`, `1.0`, `-1.0`; `Int32.MaxValue` and `Int32.MinValue`
as `JInt` and as `JFloat`; integer-valued floats outside `Int32` (2^31, -2^31 - 1); 2^53, 2^53 + 2, -2^53;
2^63 and -2^63; the largest double below 2^64; 2^64 and -2^64 - 4096 (past the integer range) and -2^64 (the last
negative integer); `1e20` and the largest finite double; non-integers that fit half (`0.5`, `1.5`), single
(`65503.5`, the largest finite single) and only double (`0.1`, `-4.1`); the smallest normal and subnormal of all
three widths, and the largest double subnormal; NaN, Infinity and -Infinity; strings with control characters
and an astral character; an array mixing `1`, `1.0`, `-0.0` and `"1"`; one object in two member orders; and
single-item arrays nested 512 and 513 deep.

45 of the 49 survive every hop under every rendering. Four do not, under any rendering:

| Vector | Guarded hop (all four renderings) | Unguarded hop |
|---|---|---|
| `float-nan` (`f9 7e 00`) | refused: the guarded writer has no rendering for a non-finite float | `V1`, `V2`: the token `NaN`, which `Json.parse` refuses. `CrossHost`, `Declared`: the quoted token `"NaN"`, which reads back as the string `"NaN"`, identity `63 4e 61 4e` |
| `float-infinity` (`f9 7c 00`) | refused, as above | as above, with `Infinity` |
| `float-minus-infinity` (`f9 fc 00`) | refused, as above | as above, with `-Infinity` |
| `nested-past-the-parse-cap` (513 single-item arrays) | the writer writes it; `Json.parse` refuses it at its nesting cap (`Json.defaultMaxDepth`, 512) | the same |

The same three non-finite values recur among the Appendix A rows; no other vector fails a hop. The array nested
512 deep survives.

**The committed conformance corpus.** Every value of every JSON file under `conformance/` (41 files, 22,335
values: each file's root and every value inside it), through all four renderings' hops: no value loses its
identity. Over the same population the identity partitions the values exactly as the `CrossHost` canonical text
does: two corpus values have equal identities exactly when their `CrossHost` texts are equal.

### Member order

One identity class in the corpus holds two values that differ only in member order:
`conformance/laws/field-laws.json` at `$["vectors"][2]["input"]` and at `$["vectors"][28]["input"]["schema"][0]`,
the same field declaration (`name` `mass`, `type` `float`, `unit` `kg`, a label, a description and one
extension) written once in declaration order and once with its members sorted. No other class has more than one
authored text.

What that means for a store whose ids hash authored order (the `V1` and `V2` renderings, `Json.render`'s text):
today the two values have two ids; under a map identity they have one. A store holding a value in two member
orders would see two ids become one, so a store's existing ids do not map one-to-one onto map identities; and an
id under a map identity cannot be recomputed from an authored-order id, only from the value. Under `CrossHost`,
whose members are sorted, the two values already share bytes, and the partition result above says the map
identity draws no line `CrossHost` does not draw, over this corpus.

## Verdict

**An identity under this encoding survives a JSON round trip for every value JSON can carry**: every finite
number (both zeros, integer-valued floats inside and outside `Int32`, the values at 2^53, 2^63 and 2^64, the
subnormals of all three widths), every well-formed string, any member order, under every rendering in
`Rendering.all`, and every one of the corpus's 22,335 values.

It does not survive in exactly these cases, each one where the JSON side cannot carry the value at all rather
than one where it carries the value and the identity moves:

1. **NaN, Infinity and -Infinity.** The encoding gives each an identity; no guarded rendering writes them. An
   unguarded writer under `V1` or `V2` writes text the parser refuses, and under `CrossHost` or `Declared` writes
   the quoted token, which reads back as a string with another identity.
2. **A value nested deeper than the parser's cap** (512). The writer writes it and `Json.parse` refuses it.

The identity is coarser than `JVal` by design: `JInt 1` and `JFloat 1.0`, `JFloat 0.0` and `JFloat -0.0`, and
every NaN each share one identity. That coarsening is what makes the hop survivable for numbers.

## The encoder's cost

- **Lines:** 204 in `CborIdentitySpike.fs`, of which 128 are code and the rest comments and blank lines.
- **What it needs from the spine:** `Json.firstRenderFault` (the guard), `JVal.nonFiniteToken`,
  `Hash.utf8Bytes` and `Hash.sha256Bytes`. It needs nothing the spine does not already have; what it adds is
  the CBOR head and the float-width arithmetic, which nothing on the spine writes today.

## Fable

The repository runs no Fable compiler (D55), so none was run. The encoder is written in the constructs the
public packages already use under Fable: no `int64`, no `BitConverter`, no `float32` conversion, no format
strings.

- **How a double's bits are obtained.** Every NaN and infinity is classified by `JVal.nonFiniteToken` and
  written as a constant. Otherwise the magnitude is halved while it is at least 2 and doubled while it is below
  1, which gives the binary exponent `e` with the significand in [1, 2); the significand is then doubled until
  it is an integer `t` of `p` bits. Each halving or doubling of a double is exact here (a value of at least 2 is
  normal, and doubling below 1 cannot overflow), so `|f| = t * 2^(e - p + 1)` exactly. A width holds the value
  when `e` is at most its largest exponent and the lowest set bit, `e - p + 1`, is no lower than both its
  subnormal floor and `e` minus its significand bits. The fraction field is `t` scaled by a power of two, minus
  the hidden bit for a normal value.
- **How wide values are written.** An integer argument, or a double's 64-bit pattern, is carried as two
  doubles each below 2^32 (`floor (m / 2^32)` and the remainder), so no intermediate leaves the range a double
  holds exactly; a negative integer's `-1 - n` takes its borrow across the two halves, which keeps -2^64
  (argument 2^64 - 1, not a double) exact. Bytes are taken by division and remainder on doubles.

What the consumer's Fable leg would need in order to run the vectors:

1. The module compiled under Fable. It references only `Fuaran.Core.Wire` and `Fuaran.Core.Text`, both on the
   public Fable surface, but it lives in this repository's test project, so the leg would carry a copy of the one
   file, or the module would first move into a package.
2. A reader of the table's value form, one constructor per form (below). A float is its round-trip digits,
   which a JavaScript `Number` parse reads to the same double; `NaN`, `Infinity`, `-Infinity` and `-0` are
   named.
3. For each row, the encoding compared as lower-case hex with `cbor` and the digest with `sha256`; for each
   refusal row, the refusal's class.

## The vector table

`identity-encoding-spike-vectors.json` is one JSON document, one row per line. Each row of `vectors` has a
`name`, a `value`, and either `cbor` (hex), `sha256` (hex, over the CBOR bytes), `jsonHop` and
`unguardedJsonHop` (per rendering: `same`, or what the hop did instead), or `refused` (the guard's class).

A `value` is written in a form any JSON reader can hold without losing what the encoding reads:

| Form | Value |
|---|---|
| `{"str": s}` | a well-formed string |
| `{"utf16": ["0061", "d800"]}` | a string by its UTF-16 units (an ill-formed one) |
| `{"int": n}` | `JInt n` |
| `{"float": "1.5"}` | `JFloat`, by its round-trip digits, or `NaN`, `Infinity`, `-Infinity`, `-0` |
| `{"bool": b}` | `JBool b` |
| `{"arr": [...]}` | `JArr` |
| `{"obj": [[key, value], ...]}` | `JObj`, members in authored order, each key a `str` or `utf16` form |
| `{"nested": {"depth": n, "leaf": v}}` | `v` inside `n` single-item arrays (so a value nested past a reader's cap is still one row) |

`corpus` gives each conformance file's value count and its root's identity, taken with every `kitVersion` string blanked (the stamp moves at each slot opening, the values do not, so the table holds across one); `memberOrderClasses` counts the
identity classes with more than one authored text, and `memberOrderExamples` lists them.

## What is not shown

- **No other host.** The table is written for another host to answer; no other host has answered it yet, and no
  Fable run was made.
- **No other JSON reader.** The hop is this repository's writer and parser. A reader that differs (one that
  reads every number as a double, or caps nesting elsewhere) is not exercised.
- **Integers past 2^64.** The spike encodes them as floats; bignum tags were not considered.
- **A map against a positional array.** The spike uses a map because it is generic over `JVal`; whether an
  identity should instead be a positional array from a vocabulary is not decided here.
- **What the corpus cannot reach.** The parser never yields an integer-valued `JFloat` inside `Int32`, so the
  corpus cannot exercise the integer collapse; the edge cases do. Two strings that are canonically equivalent in
  Unicode but not equal keep two identities, as their JSON texts do.
- **Cost.** No time or allocation was measured.
- **Stores, addresses and signatures.** No store, address or signature was moved onto the encoding; only the
  values above were encoded.
