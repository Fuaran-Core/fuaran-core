namespace Fuaran.Core

open System

/// Internal byte-view, strict RFC 3629 UTF-8 validation, 128-bit two's-complement Decimal128 arithmetic,
/// floor-divided UTC Timestamp tick conversion, and LSB-first Arrow bitmap packing/unpacking (Phase 913).
module internal ArrowPrimitives =

#if FABLE_COMPILER
    /// Portable zero-copy slice over a `byte[]` under Fable (`Uint8Array`).
    [<Struct>]
    type ByteView =
        val Buffer: byte[]
        val Offset: int
        val Length: int

        new(buffer: byte[], offset: int, length: int) =
            { Buffer = buffer
              Offset = offset
              Length = length }

        static member OfBytes(bytes: byte[]) =
            if isNull bytes then
                ByteView([||], 0, 0)
            else
                ByteView(bytes, 0, bytes.Length)

        member v.Slice(start: int, count: int) : ByteView =
            ByteView(v.Buffer, v.Offset + start, count)

        member v.ByteAt(i: int) : byte = v.Buffer[v.Offset + i]

        member v.ReadUInt16LE(i: int) : uint16 =
            let p = v.Offset + i
            uint16 v.Buffer[p] ||| (uint16 v.Buffer[p + 1] <<< 8)

        member v.ReadInt16LE(i: int) : int16 = int16 (v.ReadUInt16LE i)

        member v.ReadUInt32LE(i: int) : uint32 =
            let p = v.Offset + i

            uint32 v.Buffer[p]
            ||| (uint32 v.Buffer[p + 1] <<< 8)
            ||| (uint32 v.Buffer[p + 2] <<< 16)
            ||| (uint32 v.Buffer[p + 3] <<< 24)

        member v.ReadInt32LE(i: int) : int = int (v.ReadUInt32LE i)

        member v.ReadUInt64LE(i: int) : uint64 =
            let lo = uint64 (v.ReadUInt32LE i)
            let hi = uint64 (v.ReadUInt32LE(i + 4))
            lo ||| (hi <<< 32)

        member v.ReadInt64LE(i: int) : int64 = int64 (v.ReadUInt64LE i)

        member v.ReadFloat64LE(i: int) : float =
            BitConverter.Int64BitsToDouble(v.ReadInt64LE i)
#else
    open System.Buffers.Binary
    open System.Runtime.InteropServices

    /// Zero-copy slice over `ReadOnlyMemory<byte>` on .NET (works over managed arrays, pooled buffers and unmanaged MemoryManagers).
    [<Struct>]
    type ByteView =
        val Memory: ReadOnlyMemory<byte>

        new(memory: ReadOnlyMemory<byte>) = { Memory = memory }

        static member OfBytes(bytes: byte[]) =
            if isNull bytes then
                ByteView(ReadOnlyMemory<byte>.Empty)
            else
                ByteView(ReadOnlyMemory<byte>(bytes))

        member v.Length: int = v.Memory.Length

        member v.Slice(start: int, count: int) : ByteView = ByteView(v.Memory.Slice(start, count))

        member v.AsMemory() : ReadOnlyMemory<byte> = v.Memory

        member v.ByteAt(i: int) : byte = v.Memory.Span[i]

        member v.ReadUInt16LE(i: int) : uint16 =
            BinaryPrimitives.ReadUInt16LittleEndian(v.Memory.Span.Slice(i, 2))

        member v.ReadInt16LE(i: int) : int16 =
            BinaryPrimitives.ReadInt16LittleEndian(v.Memory.Span.Slice(i, 2))

        member v.ReadUInt32LE(i: int) : uint32 =
            BinaryPrimitives.ReadUInt32LittleEndian(v.Memory.Span.Slice(i, 4))

        member v.ReadInt32LE(i: int) : int =
            BinaryPrimitives.ReadInt32LittleEndian(v.Memory.Span.Slice(i, 4))

        member v.ReadUInt64LE(i: int) : uint64 =
            BinaryPrimitives.ReadUInt64LittleEndian(v.Memory.Span.Slice(i, 8))

        member v.ReadInt64LE(i: int) : int64 =
            BinaryPrimitives.ReadInt64LittleEndian(v.Memory.Span.Slice(i, 8))

        member v.ReadFloat64LE(i: int) : float =
            BitConverter.Int64BitsToDouble(BinaryPrimitives.ReadInt64LittleEndian(v.Memory.Span.Slice(i, 8)))
#endif

    /// Little-endian primitive writes into a `byte[]`.
    let inline writeUInt16LE (buf: byte[]) (pos: int) (v: uint16) : unit =
        buf[pos] <- byte (v &&& 0xFFus)
        buf[pos + 1] <- byte ((v >>> 8) &&& 0xFFus)

    let inline writeInt16LE (buf: byte[]) (pos: int) (v: int16) : unit = writeUInt16LE buf pos (uint16 v)

    let inline writeUInt32LE (buf: byte[]) (pos: int) (v: uint32) : unit =
        buf[pos] <- byte (v &&& 0xFFu)
        buf[pos + 1] <- byte ((v >>> 8) &&& 0xFFu)
        buf[pos + 2] <- byte ((v >>> 16) &&& 0xFFu)
        buf[pos + 3] <- byte ((v >>> 24) &&& 0xFFu)

    let inline writeInt32LE (buf: byte[]) (pos: int) (v: int) : unit = writeUInt32LE buf pos (uint32 v)

    let inline writeUInt64LE (buf: byte[]) (pos: int) (v: uint64) : unit =
        writeUInt32LE buf pos (uint32 (v &&& 0xFFFFFFFFUL))
        writeUInt32LE buf (pos + 4) (uint32 (v >>> 32))

    let inline writeInt64LE (buf: byte[]) (pos: int) (v: int64) : unit = writeUInt64LE buf pos (uint64 v)

    let inline writeFloat64LE (buf: byte[]) (pos: int) (v: float) : unit =
        writeInt64LE buf pos (BitConverter.DoubleToInt64Bits v)

    /// Round `n` up to the next multiple of `align` (`align` a power of two).
    let inline alignUp (align: int) (n: int) : int = (n + (align - 1)) &&& ~~~(align - 1)

    /// Read bit `i` from an LSB-first Arrow packed bitmap (`(byte[i >>> 3] >>> (i &&& 7)) &&& 1`).
    let inline readBit (view: ByteView) (i: int) : bool =
        let b = view.ByteAt(i >>> 3)
        ((b >>> (i &&& 7)) &&& 1uy) <> 0uy

    /// Write an LSB-first packed bitmap of `length` bits using predicate `isSet`.
    let packBits (length: int) (isSet: int -> bool) : byte[] =
        let byteLen = (length + 7) / 8
        let out = Array.zeroCreate<byte> byteLen

        for i in 0 .. length - 1 do
            if isSet i then
                let idx = i >>> 3
                out[idx] <- out[idx] ||| (1uy <<< (i &&& 7))

        out

    /// Strict RFC 3629 UTF-8 validation and portable UTF-8 to string decoding.
    module Utf8Strict =

        let inline private isCont (b: byte) : bool = (b &&& 0xC0uy) = 0x80uy

        /// Returns `-1` when `view[start .. start + length - 1]` is valid RFC 3629 UTF-8,
        /// or the relative byte offset `0 .. length - 1` of the first invalid sequence.
        let firstInvalidOffset (view: ByteView) (start: int) (length: int) : int =
            let mutable i = 0
            let mutable bad = -1

            while bad < 0 && i < length do
                let b0 = view.ByteAt(start + i)

                if b0 < 0x80uy then
                    i <- i + 1
                elif b0 >= 0xC2uy && b0 <= 0xDFuy then
                    if i + 1 < length && isCont (view.ByteAt(start + i + 1)) then
                        i <- i + 2
                    else
                        bad <- i
                elif b0 = 0xE0uy then
                    if
                        i + 2 < length
                        && (let b1 = view.ByteAt(start + i + 1) in b1 >= 0xA0uy && b1 <= 0xBFuy)
                        && isCont (view.ByteAt(start + i + 2))
                    then
                        i <- i + 3
                    else
                        bad <- i
                elif (b0 >= 0xE1uy && b0 <= 0xECuy) || (b0 >= 0xEEuy && b0 <= 0xEFuy) then
                    if
                        i + 2 < length
                        && isCont (view.ByteAt(start + i + 1))
                        && isCont (view.ByteAt(start + i + 2))
                    then
                        i <- i + 3
                    else
                        bad <- i
                elif b0 = 0xEDuy then
                    // Reject UTF-16 surrogates U+D800..U+DFFF (0xED 0xA0..0xBF _)
                    if
                        i + 2 < length
                        && (let b1 = view.ByteAt(start + i + 1) in b1 >= 0x80uy && b1 <= 0x9Fuy)
                        && isCont (view.ByteAt(start + i + 2))
                    then
                        i <- i + 3
                    else
                        bad <- i
                elif b0 = 0xF0uy then
                    if
                        i + 3 < length
                        && (let b1 = view.ByteAt(start + i + 1) in b1 >= 0x90uy && b1 <= 0xBFuy)
                        && isCont (view.ByteAt(start + i + 2))
                        && isCont (view.ByteAt(start + i + 3))
                    then
                        i <- i + 4
                    else
                        bad <- i
                elif b0 >= 0xF1uy && b0 <= 0xF3uy then
                    if
                        i + 3 < length
                        && isCont (view.ByteAt(start + i + 1))
                        && isCont (view.ByteAt(start + i + 2))
                        && isCont (view.ByteAt(start + i + 3))
                    then
                        i <- i + 4
                    else
                        bad <- i
                elif b0 = 0xF4uy then
                    // Reject code points above U+10FFFF (0xF4 0x90..0xBF _ _)
                    if
                        i + 3 < length
                        && (let b1 = view.ByteAt(start + i + 1) in b1 >= 0x80uy && b1 <= 0x8Fuy)
                        && isCont (view.ByteAt(start + i + 2))
                        && isCont (view.ByteAt(start + i + 3))
                    then
                        i <- i + 4
                    else
                        bad <- i
                else
                    bad <- i

            bad

        /// Decode a slice already verified by `firstInvalidOffset` into a UTF-16 string.
        let decodeValidated (view: ByteView) (start: int) (length: int) : string =
            if length = 0 then
                ""
            else
#if FABLE_COMPILER
                let chars = ResizeArray<char>(length)
                let mutable i = 0

                while i < length do
                    let b0 = int (view.ByteAt(start + i))

                    if b0 < 0x80 then
                        chars.Add(char b0)
                        i <- i + 1
                    elif b0 < 0xE0 then
                        let b1 = int (view.ByteAt(start + i + 1))
                        let cp = ((b0 &&& 0x1F) <<< 6) ||| (b1 &&& 0x3F)
                        chars.Add(char cp)
                        i <- i + 2
                    elif b0 < 0xF0 then
                        let b1 = int (view.ByteAt(start + i + 1))
                        let b2 = int (view.ByteAt(start + i + 2))
                        let cp = ((b0 &&& 0x0F) <<< 12) ||| ((b1 &&& 0x3F) <<< 6) ||| (b2 &&& 0x3F)
                        chars.Add(char cp)
                        i <- i + 3
                    else
                        let b1 = int (view.ByteAt(start + i + 1))
                        let b2 = int (view.ByteAt(start + i + 2))
                        let b3 = int (view.ByteAt(start + i + 3))

                        let cp =
                            ((b0 &&& 0x07) <<< 18)
                            ||| ((b1 &&& 0x3F) <<< 12)
                            ||| ((b2 &&& 0x3F) <<< 6)
                            ||| (b3 &&& 0x3F)

                        let adj = cp - 0x10000
                        chars.Add(char (0xD800 + (adj >>> 10)))
                        chars.Add(char (0xDC00 + (adj &&& 0x3FF)))
                        i <- i + 4

                String(chars.ToArray())
#else
                System.Text.Encoding.UTF8.GetString(view.AsMemory().Span.Slice(start, length))
#endif

    /// Exact 128-bit signed two's-complement Decimal128 <-> canonical DecimalText conversion
    /// using four 32-bit limbs (`uint64` intermediate arithmetic, portable across .NET and Fable).
    module Decimal128Wire =

        /// Parse canonical decimal text into `(negative, significantDigits, fracDigits)`.
        let tryDecompose (text: string) : Result<struct (bool * string * int), string> =
            match DecimalText.tryCanonical text with
            | None -> Error(sprintf "'%s' is not valid decimal text" text)
            | Some canon ->
                let neg = canon[0] = '-'
                let start = if neg then 1 else 0
                let dot = canon.IndexOf '.'

                let allDigits, fracLen =
                    if dot < 0 then
                        canon.Substring start, 0
                    else
                        canon.Substring(start, dot - start) + canon.Substring(dot + 1), canon.Length - dot - 1

                let trimmed = allDigits.TrimStart '0'
                Ok(struct (neg && trimmed.Length > 0, trimmed, fracLen))

        /// Multiply a 4-limb unsigned 128-bit integer `(w0..w3)` by 10 and add `digit` (`0..9`),
        /// returning `false` on 128-bit unsigned overflow.
        let private mul10Add (limbs: uint32[]) (digit: uint32) : bool =
            let mutable carry = uint64 digit

            for k in 0..3 do
                let prod = uint64 limbs[k] * 10UL + carry
                limbs[k] <- uint32 (prod &&& 0xFFFFFFFFUL)
                carry <- prod >>> 32

            carry = 0UL

        /// Encode decomposed `(negative, trimmedDigits, fracDigits)` at uniform column `targetScale` (`0..38`)
        /// into little-endian signed two's-complement `(lo, hi)` 64-bit words.
        let tryEncodeAtScale
            (negative: bool)
            (trimmedDigits: string)
            (fracDigits: int)
            (targetScale: int)
            : Result<struct (uint64 * uint64), unit> =
            if trimmedDigits.Length = 0 then
                Ok(struct (0UL, 0UL))
            else
                let padZeros = targetScale - fracDigits
                let totalDigits = trimmedDigits.Length + padZeros

                // Arrow Decimal128 maximum precision is 38 decimal digits.
                if padZeros < 0 || totalDigits > 38 then
                    Error()
                else
                    let limbs = Array.zeroCreate<uint32> 4
                    let mutable ok = true

                    for i in 0 .. trimmedDigits.Length - 1 do
                        if ok then
                            let d = uint32 (int trimmedDigits[i] - int '0')
                            ok <- mul10Add limbs d

                    for _ in 1..padZeros do
                        if ok then
                            ok <- mul10Add limbs 0u

                    if not ok then
                        Error()
                    else
                        let ulo = uint64 limbs[0] ||| (uint64 limbs[1] <<< 32)
                        let uhi = uint64 limbs[2] ||| (uint64 limbs[3] <<< 32)
                        let signBit = 0x8000000000000000UL

                        if not negative then
                            if (uhi &&& signBit) <> 0UL then
                                Error()
                            else
                                Ok(struct (ulo, uhi))
                        else if uhi > signBit || (uhi = signBit && ulo <> 0UL) then
                            Error()
                        elif uhi = signBit && ulo = 0UL then
                            Ok(struct (0UL, signBit))
                        else
                            let nlo = ~~~ulo + 1UL
                            let carry = if nlo = 0UL then 1UL else 0UL
                            let nhi = ~~~uhi + carry
                            Ok(struct (nlo, nhi))

        /// Decode little-endian signed two's-complement `(lo, hi)` at `scale` (`0..38`, `precision` `1..38`)
        /// into canonical `DecimalText`, checking that the magnitude does not exceed `precision` digits.
        let tryDecodeToCanonical (precision: int) (scale: int) (lo: uint64) (hi: uint64) : Result<string, string> =
            if lo = 0UL && hi = 0UL then
                Ok "0"
            else
                let signBit = 0x8000000000000000UL
                let negative = (hi &&& signBit) <> 0UL

                let ulo, uhi =
                    if not negative then
                        lo, hi
                    else
                        let nlo = ~~~lo + 1UL
                        let carry = if nlo = 0UL then 1UL else 0UL
                        let nhi = ~~~hi + carry
                        nlo, nhi

                let limbs =
                    [| uint32 (ulo &&& 0xFFFFFFFFUL)
                       uint32 (ulo >>> 32)
                       uint32 (uhi &&& 0xFFFFFFFFUL)
                       uint32 (uhi >>> 32) |]

                let revDigits = ResizeArray<char>(40)

                let isNonZero () =
                    limbs[0] <> 0u || limbs[1] <> 0u || limbs[2] <> 0u || limbs[3] <> 0u

                while isNonZero () do
                    let mutable rem = 0UL

                    for k in 3..-1..0 do
                        let cur = (rem <<< 32) ||| uint64 limbs[k]
                        limbs[k] <- uint32 (cur / 10UL)
                        rem <- cur % 10UL

                    revDigits.Add(char (int '0' + int rem))

                if revDigits.Count > precision then
                    Error(
                        sprintf
                            "Decimal128 value has %d digits, exceeding declared precision %d"
                            revDigits.Count
                            precision
                    )
                else
                    let count = revDigits.Count
                    let digitsArr = Array.zeroCreate<char> count

                    for idx = 0 to count - 1 do
                        digitsArr[idx] <- revDigits[count - 1 - idx]

                    let digits = String(digitsArr)

                    let raw =
                        if scale = 0 then
                            (if negative then "-" else "") + digits
                        elif digits.Length <= scale then
                            let zeros = String('0', scale - digits.Length)
                            (if negative then "-0." else "0.") + zeros + digits
                        else
                            let splitAt = digits.Length - scale

                            (if negative then "-" else "")
                            + digits.Substring(0, splitAt)
                            + "."
                            + digits.Substring splitAt

                    match DecimalText.tryCanonical raw with
                    | Some c -> Ok c
                    | None -> Error(sprintf "decoded Decimal128 '%s' failed canonical normalisation" raw)

    /// Exact conversion between `(floorSecond, fraction)` and signed 64-bit Arrow epoch ticks.
    module TimestampWire =

        let private minInt64Big = bigint Int64.MinValue
        let private maxInt64Big = bigint Int64.MaxValue

        let tryEncodeTicks (unit: TimeUnit) (second: float) (fraction: int) : Result<int64, unit> =
            if not (TemporalText.isInstantInRange unit second fraction) then
                Error()
            else
                let ticksBig =
                    bigint (int64 second) * bigint (TimeUnit.scale unit) + bigint fraction

                if ticksBig < minInt64Big || ticksBig > maxInt64Big then
                    Error()
                else
                    Ok(int64 ticksBig)

        let tryDecodeTicks (unit: TimeUnit) (ticks: int64) : Result<struct (float * int), string> =
            let scale = int64 (TimeUnit.scale unit)
            let q = ticks / scale
            let r = ticks % scale

            let sec64, frac = if r < 0L then q - 1L, int (r + scale) else q, int r

            let sec = float sec64

            if TemporalText.isInstantInRange unit sec frac then
                Ok(struct (sec, frac))
            else
                Error(sprintf "epoch ticks %d at unit %A fall outside canonical 0000..9999 range" ticks unit)
