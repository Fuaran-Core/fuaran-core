// 100,000-row allocation and latency measurements for `Vector.Equals`, `ColumnData.Equals`,
// `ColumnCodec.decode`, and `ColumnCodec.encode`.
//
// Run from the repository root, after a Release build of the column package:
//
//   dotnet build src/Fuaran.Core.Column -c Release --nologo
//   dotnet fsi --optimize+ benchmarks/results/column-equality-codec.fsx
//
// With no arguments the script runs every case, EACH IN ITS OWN PROCESS (re-invoking itself with
// `-- <case> <size>`), and prints the results table. One case is:
//   dotnet fsi --optimize+ benchmarks/results/column-equality-codec.fsx -- eq-vec-int 100000
//
// Inputs are built outside the timed closure; each case warms up for two seconds of wall-clock time,
// then samples until a five-second budget is spent (at least five samples, at most 2,000). Every case
// verifies both positive and negative falsifiers before timing.

#r "../../src/Fuaran.Core.Column/bin/Release/net10.0/Fuaran.Core.Text.dll"
#r "../../src/Fuaran.Core.Column/bin/Release/net10.0/Fuaran.Core.Wire.dll"
#r "../../src/Fuaran.Core.Column/bin/Release/net10.0/Fuaran.Core.Unit.dll"
#r "../../src/Fuaran.Core.Column/bin/Release/net10.0/Fuaran.Core.Column.dll"

open System
open System.Diagnostics
open Fuaran.Core

let measure (name: string) (size: int) (f: unit -> unit) =
    let warm = TimeSpan.FromSeconds 2.0
    let budget = TimeSpan.FromSeconds 5.0
    let sw = Stopwatch.StartNew()

    while sw.Elapsed < warm do
        f ()

    let times = ResizeArray<float>()
    let bytes = ResizeArray<int64>()
    let gen2Before = GC.CollectionCount 2
    let total = Stopwatch.StartNew()

    while times.Count < 5 || (total.Elapsed < budget && times.Count < 2000) do
        let a0 = GC.GetAllocatedBytesForCurrentThread()
        let t0 = Stopwatch.GetTimestamp()
        f ()
        let t1 = Stopwatch.GetTimestamp()
        bytes.Add(GC.GetAllocatedBytesForCurrentThread() - a0)
        times.Add(float (t1 - t0) * 1000.0 / float Stopwatch.Frequency)

    let gen2 = float (GC.CollectionCount 2 - gen2Before) / float times.Count
    let sorted = times |> Seq.sort |> Array.ofSeq

    let pick (q: float) =
        sorted.[min (sorted.Length - 1) (int (ceil (q * float sorted.Length)) - 1)]

    printfn
        "RESULT|%s|%d|%d|%.4f|%.4f|%.4f|%.0f|%.3f"
        name
        size
        times.Count
        (Seq.average times)
        (pick 0.5)
        (pick 0.95)
        (bytes |> Seq.map float |> Seq.average)
        gen2

let fail msg =
    eprintfn "%s" msg
    exit 2

let mutable sink = false

let encoded (column: Column) (ty: ColumnType) =
    ColumnCodec.encode (
        Embedded
            { Schema = [ Field.create column.Name ty ]
              Columns = [ column ] }
    )

let tsUnit = TimeUnit.Milliseconds

let timestamps (n: int) =
    Column.ofTimestamps
        "t"
        tsUnit
        (Vector.ofArray [| for i in 0 .. n - 1 -> 1.7e9 + float i |])
        (Some(Vector.ofArray [| for i in 0 .. n - 1 -> (i * 7) % 1000 |]))
        AllValid

let decodeCase (name: string) (size: int) (wire: string) (expected: Column) =
    match ColumnCodec.decode wire with
    | Ok(Embedded { Columns = [ c ] }) when Column.length c = size && c = expected -> ()
    | other -> fail (sprintf "decode falsifier failed for %s: %A" name (other |> Result.map ignore))

    match ColumnCodec.decode (wire + " trailing") with
    | Error(NotJson _) -> ()
    | other -> fail (sprintf "decode negative falsifier failed for %s: %A" name (other |> Result.map ignore))

    measure name size (fun () ->
        match ColumnCodec.decode wire with
        | Ok _ -> sink <- not sink
        | Error _ -> fail "unexpected decode error")

let encodeCase (name: string) (size: int) (column: Column) (ty: ColumnType) =
    let src =
        Embedded
            { Schema = [ Field.create column.Name ty ]
              Columns = [ column ] }

    let expected = Canonical.write Rendering.CrossHost (ColumnCodec.encodeJson src)
    let actual = ColumnCodec.encode src

    if actual <> expected then
        fail (sprintf "encode canonical byte falsifier failed for %s" name)

    match ColumnCodec.decode actual with
    | Ok(Embedded { Columns = [ c ] }) when c = column -> ()
    | other -> fail (sprintf "encode round-trip falsifier failed for %s: %A" name (other |> Result.map ignore))

    measure name size (fun () ->
        let out = ColumnCodec.encode src
        sink <- out.Length > 0)

let run (case: string) (size: int) =
    match case with
    | "eq-vec-int" ->
        let a = Vector.ofArray [| for i in 0 .. size - 1 -> i * 3 + 1 |]
        let b = Vector.ofArray [| for i in 0 .. size - 1 -> i * 3 + 1 |]

        let c =
            Vector.ofArray [| for i in 0 .. size - 1 -> if i = size - 1 then -1 else i * 3 + 1 |]

        if not (a.Equals(box b)) || a.Equals(box c) then
            fail "Vector.Equals (int) falsifier failed"

        let boxedB = box b
        measure "Vector.Equals (int)" size (fun () -> sink <- a.Equals(boxedB))
    | "eq-vec-float" ->
        let mk signFlip alterLast =
            Vector.ofArray
                [| for i in 0 .. size - 1 ->
                       if alterLast && i = size - 1 then 999.0
                       elif i % 97 = 0 then (if signFlip then -nan else nan)
                       elif i % 53 = 0 then (if signFlip then -0.0 else 0.0)
                       else float i * 0.5 |]

        let a = mk false false
        let b = mk true false
        let c = mk true true

        if not (a.Equals(box b)) || a.Equals(box c) then
            fail "Vector.Equals (float) falsifier failed"

        let boxedB = box b
        measure "Vector.Equals (float)" size (fun () -> sink <- a.Equals(boxedB))
    | "eq-col-int" ->
        let a =
            (Column.ofInts "x" (Vector.ofArray [| for i in 0 .. size - 1 -> i * 3 + 1 |]) AllValid).Data

        let b =
            (Column.ofInts "x" (Vector.ofArray [| for i in 0 .. size - 1 -> i * 3 + 1 |]) AllValid).Data

        let c =
            (Column.ofInts
                "x"
                (Vector.ofArray [| for i in 0 .. size - 1 -> if i = size - 1 then -1 else i * 3 + 1 |])
                AllValid)
                .Data

        if not (a.Equals(box b)) || a.Equals(box c) then
            fail "ColumnData.Equals (int, null-free) falsifier failed"

        let boxedB = box b
        measure "ColumnData.Equals (int, null-free)" size (fun () -> sink <- a.Equals(boxedB))
    | "eq-col-float" ->
        let mk signFlip alterLast =
            let v =
                Vector.ofArray
                    [| for i in 0 .. size - 1 ->
                           if alterLast && i = size - 1 then 999.0
                           elif i % 97 = 0 then (if signFlip then -nan else nan)
                           elif i % 53 = 0 then (if signFlip then -0.0 else 0.0)
                           else float i * 0.5 |]

            (Column.ofFloats "x" v AllValid).Data

        let a = mk false false
        let b = mk true false
        let c = mk true true

        if not (a.Equals(box b)) || a.Equals(box c) then
            fail "ColumnData.Equals (float, null-free) falsifier failed"

        let boxedB = box b
        measure "ColumnData.Equals (float, null-free)" size (fun () -> sink <- a.Equals(boxedB))
    | "eq-col-int64-mask" ->
        let maskA = Validity.ofArray [| for i in 0 .. size - 1 -> i % 10 <> 0 |]
        let maskB = Validity.ofArray [| for i in 0 .. size - 1 -> i % 10 <> 0 |]

        let a =
            (Column.ofInt64s
                "x"
                (Vector.ofArray [| for i in 0 .. size - 1 -> if i % 10 = 0 then 111L else 9007199254740993L + int64 i |])
                maskA)
                .Data

        let b =
            (Column.ofInt64s
                "x"
                (Vector.ofArray [| for i in 0 .. size - 1 -> if i % 10 = 0 then 222L else 9007199254740993L + int64 i |])
                maskB)
                .Data

        let c =
            (Column.ofInt64s
                "x"
                (Vector.ofArray
                    [| for i in 0 .. size - 1 ->
                           if i = size - 1 then -1L
                           elif i % 10 = 0 then 222L
                           else 9007199254740993L + int64 i |])
                maskB)
                .Data

        if not (a.Equals(box b)) || a.Equals(box c) then
            fail "ColumnData.Equals (int64, masked) falsifier failed"

        let boxedB = box b
        measure "ColumnData.Equals (int64, masked)" size (fun () -> sink <- a.Equals(boxedB))
    | "decode-int" ->
        let col =
            Column.ofInts "x" (Vector.ofArray [| for i in 0 .. size - 1 -> i |]) AllValid

        decodeCase "ColumnCodec.decode (int, null-free)" size (encoded col IntType) col
    | "decode-float" ->
        let col =
            Column.ofFloats "x" (Vector.ofArray [| for i in 0 .. size - 1 -> float i * 0.5 |]) AllValid

        decodeCase "ColumnCodec.decode (float, null-free)" size (encoded col FloatType) col
    | "decode-float-values-only" ->
        let vals = [| for i in 0 .. size - 1 -> float i * 0.5 |]
        let col = Column.ofFloats "x" (Vector.ofArray vals) AllValid
        let sb = Text.StringBuilder()

        sb.Append("""{"schema":[{"name":"x","type":"float"}],"columns":{"x":{"values":[""")
        |> ignore

        for i in 0 .. size - 1 do
            if i > 0 then
                sb.Append(',') |> ignore

            sb.Append(FloatLayout.canonical vals.[i]) |> ignore

        sb.Append("""]}}}""") |> ignore
        decodeCase "ColumnCodec.decode (float, values-only)" size (string sb) col
    | "decode-ts" ->
        let col = timestamps size
        decodeCase "ColumnCodec.decode (timestamp_ms, null-free)" size (encoded col (TimestampType tsUnit)) col
    | "encode-int" ->
        let col =
            Column.ofInts "x" (Vector.ofArray [| for i in 0 .. size - 1 -> i |]) AllValid

        encodeCase "ColumnCodec.encode (int, null-free)" size col IntType
    | "encode-float" ->
        let col =
            Column.ofFloats "x" (Vector.ofArray [| for i in 0 .. size - 1 -> float i * 0.5 |]) AllValid

        encodeCase "ColumnCodec.encode (float, null-free)" size col FloatType
    | "encode-ts" ->
        let col = timestamps size
        encodeCase "ColumnCodec.encode (timestamp_ms, null-free)" size col (TimestampType tsUnit)
    | other -> fail (sprintf "unknown case %s" other)

let args = fsi.CommandLineArgs |> Array.skip 1

match args with
| [| case; size |] -> run case (int size)
| [||] ->
    let self = fsi.CommandLineArgs.[0]

    let cases =
        [ "eq-vec-int", 100000
          "eq-vec-float", 100000
          "eq-col-int", 100000
          "eq-col-float", 100000
          "eq-col-int64-mask", 100000
          "decode-int", 100000
          "decode-float", 100000
          "decode-float-values-only", 100000
          "decode-ts", 100000
          "encode-int", 100000
          "encode-float", 100000
          "encode-ts", 100000 ]

    printfn
        "machine: %s, %d logical processors, %s"
        (Environment.GetEnvironmentVariable "PROCESSOR_IDENTIFIER")
        Environment.ProcessorCount
        Runtime.InteropServices.RuntimeInformation.OSDescription

    printfn ".NET: %s" (Environment.Version.ToString())
    printfn ""
    printfn "| case | rows | samples | mean ms | median ms | p95 ms | allocated bytes / call | gen2 / call |"
    printfn "|---|---:|---:|---:|---:|---:|---:|---:|"

    for c, s in cases do
        let psi =
            ProcessStartInfo("dotnet", sprintf "fsi --optimize+ \"%s\" -- %s %d" self c s)

        psi.RedirectStandardOutput <- true
        psi.UseShellExecute <- false
        use p = Process.Start psi
        let out = p.StandardOutput.ReadToEnd()
        p.WaitForExit()

        if p.ExitCode <> 0 then
            failwithf "case %s %d exited %d" c s p.ExitCode

        for line in out.Split('\n') do
            if line.StartsWith "RESULT|" then
                let f = line.Trim().Split('|')
                printfn "| %s | %s | %s | %s | %s | %s | %s | %s |" f.[1] f.[2] f.[3] f.[4] f.[5] f.[6] f.[7] f.[8]
| _ -> failwith "usage: column-equality-codec.fsx [-- <case> <size>]"
