/// Phase 766 - spike: a value-to-CBOR identity encoder. Throwaway measurement code, kept for its
/// findings (docs/identity-encoding-spike.md): no package, public surface or corpus file depends on it.
///
/// `encode` writes a `JVal` as RFC 8949 deterministic CBOR (section 4.2.1: preferred serialisation,
/// definite lengths, map keys in the bytewise order of their encodings) under one numeric rule, the
/// rule the spike tests:
///
///   * a `JInt`, and a `JFloat` whose value is an integer in [-2^64, 2^64 - 1] (the range of CBOR's
///     major types 0 and 1), is that integer - so `JFloat 1.0` and `JInt 1` are one value, and every
///     zero, `-0.0` included, is the integer 0;
///   * every NaN is the one half-width quiet NaN (`f9 7e 00`), and the infinities are half-width;
///   * any other float takes the shortest of half, single and double width that holds it exactly.
///
/// It refuses what the spine's guard (`Json.firstRenderFault`, non-finite floats admitted) refuses: an
/// ill-formed string and a repeated member. `identity` is SHA-256 over the encoding.
///
/// FABLE-SAFE BY CONSTRUCTION (the repository runs no Fable compiler; D55): no `int64`, no
/// `BitConverter`, no `float32` conversion. A double's sign, exponent and significand are read with
/// comparisons, halving and doubling (each exact on a double), and every value wider than 32 bits is
/// carried as two doubles, each below 2^32, so no intermediate leaves the 2^53 range a double holds
/// exactly.
module Fuaran.Core.Tests.CborIdentitySpike

open Fuaran.Core

let private two32 = 4294967296.0

/// 2^k for k in [-1074, 1023], by doubling or halving from 1: every step is exact.
let private pow2 (k: int) : float =
    let mutable r = 1.0

    for _ in 1 .. abs k do
        r <- if k > 0 then r * 2.0 else r / 2.0

    r

/// `n` bytes of the integer `v` (0 <= v < 2^(8n), n <= 4), most significant first.
let private appendBE (out: ResizeArray<byte>) (v: float) (n: int) : unit =
    for i in n - 1 .. -1 .. 0 do
        out.Add(byte (int (floor (v / pow2 (8 * i)) % 256.0)))

/// A head: major type `major` with the argument `hi * 2^32 + lo` (each in [0, 2^32)), in its
/// shortest form (RFC 8949 section 4.2.1).
let private head (out: ResizeArray<byte>) (major: int) (hi: float) (lo: float) : unit =
    let mt = major * 32

    if hi > 0.0 then
        out.Add(byte (mt + 27))
        appendBE out hi 4
        appendBE out lo 4
    elif lo < 24.0 then
        out.Add(byte (mt + int lo))
    elif lo < 256.0 then
        out.Add(byte (mt + 24))
        appendBE out lo 1
    elif lo < 65536.0 then
        out.Add(byte (mt + 25))
        appendBE out lo 2
    else
        out.Add(byte (mt + 26))
        appendBE out lo 4

/// An integer value in [-2^64, 2^64 - 1], held exactly in a double: major 0 with `n`, or major 1
/// with `-1 - n`, the borrow taken across the two 32-bit halves.
let private integer (out: ResizeArray<byte>) (n: float) : unit =
    let m = abs n
    let hi = floor (m / two32)
    let lo = m - hi * two32

    if n >= 0.0 then head out 0 hi lo
    elif lo = 0.0 then head out 1 (hi - 1.0) (two32 - 1.0)
    else head out 1 hi (lo - 1.0)

/// The three IEEE 754 binary widths: total bits, significand bits, smallest normal exponent, bias
/// (the largest exponent), CBOR head byte.
let private widths =
    [ 16, 10, -14, 15, 0xf9; 32, 23, -126, 127, 0xfa; 64, 52, -1022, 1023, 0xfb ]

/// A finite, non-zero float in the narrowest width that holds it exactly.
let private floating (out: ResizeArray<byte>) (f: float) : unit =
    // |f| = t * 2^(e - (p - 1)), t an integer of p bits and 2^e <= |f| < 2^(e+1).
    let mutable x = abs f
    let mutable e = 0

    while x >= 2.0 do
        x <- x / 2.0
        e <- e + 1

    while x < 1.0 do
        x <- x * 2.0
        e <- e - 1

    let mutable p = 1

    while x <> floor x do
        x <- x * 2.0
        p <- p + 1

    let low = e - (p - 1)

    let total, mb, emin, bias, initial =
        widths
        |> List.find (fun (_, mb, emin, bias, _) -> e <= bias && low >= emin - mb && low >= e - mb)

    let sign = if f < 0.0 then 1.0 else 0.0

    let expField, frac =
        if e >= emin then
            float (e + bias), x * pow2 (mb - (p - 1)) - pow2 mb
        else
            0.0, x * pow2 (low - (emin - mb))

    // sign | exponent | fraction: whole for half and single, as two 32-bit halves for double.
    out.Add(byte initial)

    if total = 64 then
        let fracHi = floor (frac / two32)
        appendBE out (sign * pow2 31 + expField * pow2 20 + fracHi) 4
        appendBE out (frac - fracHi * two32) 4
    else
        appendBE out (sign * pow2 (total - 1) + expField * pow2 mb + frac) (total / 8)

/// One number under the rule above.
let private number (out: ResizeArray<byte>) (f: float) : unit =
    match JVal.nonFiniteToken f with
    | Some "NaN" -> out.AddRange [| 0xf9uy; 0x7euy; 0x00uy |]
    | Some "Infinity" -> out.AddRange [| 0xf9uy; 0x7cuy; 0x00uy |]
    | Some _ -> out.AddRange [| 0xf9uy; 0xfcuy; 0x00uy |]
    | None when f = floor f && f >= -pow2 64 && f < pow2 64 -> integer out (if f = 0.0 then 0.0 else f)
    | None -> floating out f

/// A text string: its UTF-8 length, then its UTF-8 (the spine's `Hash.utf8Bytes`).
let private text (s: string) : byte[] =
    let utf8 = Hash.utf8Bytes s
    let out = ResizeArray<byte>(utf8.Length + 9)
    head out 3 0.0 (float utf8.Length)
    out.AddRange utf8
    out.ToArray()

/// Bytewise lexicographic order (RFC 8949 section 4.2.1), a shorter prefix first.
let compareBytes (a: byte[]) (b: byte[]) : int =
    let mutable i = 0

    while i < a.Length && i < b.Length && a[i] = b[i] do
        i <- i + 1

    if i < a.Length && i < b.Length then
        compare a[i] b[i]
    else
        compare a.Length b.Length

type private Pending =
    | Value of JVal
    | Raw of byte[]

/// The deterministic CBOR of `v`, or the first value the guard refuses. Iterative, as the spine's
/// writer is, so a value of any nesting depth is answered.
let encode (v: JVal) : Result<byte[], RenderFault> =
    match Json.firstRenderFault true v with
    | Some fault -> Error fault
    | None ->
        let out = ResizeArray<byte>()
        let mutable stack = [ Value v ]

        while not stack.IsEmpty do
            match stack with
            | [] -> ()
            | Raw bytes :: rest ->
                out.AddRange bytes
                stack <- rest
            | Value x :: rest ->
                stack <- rest

                match x with
                | JStr s -> out.AddRange(text s)
                | JInt i -> integer out (float i)
                | JFloat f -> number out f
                | JBool b -> out.Add(if b then 0xf5uy else 0xf4uy)
                | JArr xs ->
                    head out 4 0.0 (float xs.Length)
                    stack <- (xs |> List.map Value) @ rest
                | JObj fields ->
                    head out 5 0.0 (float fields.Length)

                    let members =
                        fields
                        |> List.map (fun (k, x) -> text k, x)
                        |> List.sortWith (fun (a, _) (b, _) -> compareBytes a b)
                        |> List.collect (fun (k, x) -> [ Raw k; Value x ])

                    stack <- members @ rest

        Ok(out.ToArray())

/// The identity of `v`: SHA-256 over `encode v`.
let identity (v: JVal) : Result<byte[], RenderFault> = encode v |> Result.map Hash.sha256Bytes

/// Lower-case hex of `bytes`, by a digit table rather than a format string.
let hex (bytes: byte[]) : string =
    let digits = "0123456789abcdef"

    bytes
    |> Array.map (fun b -> string digits[int b / 16] + string digits[int b % 16])
    |> String.concat ""
