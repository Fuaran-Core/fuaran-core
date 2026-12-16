// Phase 781: THE GUARD (`Json.firstRenderFault`) over a clean value, one walk for its three classes, against
// the three single-class scans run in sequence, which is the walk count the guard had before Phase 781 (a walk
// a class), and against `Json.render` of the same value, the walk a guarded writer makes after the guard.
//
// Run from the repository root, after a Release build of the wire package:
//
//   dotnet build src/Fuaran.Core.Wire -c Release --nologo
//   dotnet fsi --optimize+ benchmarks/results/render-guard-phase-781.fsx
//
// The falsifier: before anything is timed, the guard must find no fault in the clean value and must name the
// same path as `Json.firstNonFinite` in a value with a NaN appended, so a guard that stopped looking would
// fail the run rather than time fast. Each case warms for two seconds, then samples for five (at least five
// samples); the figure is the median.
#r "../../src/Fuaran.Core.Wire/bin/Release/net10.0/Fuaran.Core.Text.dll"
#r "../../src/Fuaran.Core.Wire/bin/Release/net10.0/Fuaran.Core.Wire.dll"

open System
open System.Diagnostics
open Fuaran.Core

let doc (n: int) =
    JArr
        [ for i in 0 .. n - 1 ->
              JObj
                  [ "id", JStr(string i)
                    "name", JStr("item-" + string i + "-café")
                    "v", JFloat(float i * 0.5)
                    "tags", JArr [ JStr "a"; JStr "b" ]
                    "nested", JObj [ "x", JFloat 1.0; "y", JBool true ] ] ]

let time (f: unit -> unit) =
    let sw = Stopwatch.StartNew()

    while sw.Elapsed < TimeSpan.FromSeconds 2.0 do
        f ()

    let xs = ResizeArray<float>()
    let total = Stopwatch.StartNew()

    while xs.Count < 5 || (total.Elapsed < TimeSpan.FromSeconds 5.0 && xs.Count < 2000) do
        let t0 = Stopwatch.GetTimestamp()
        f ()
        xs.Add(float (Stopwatch.GetTimestamp() - t0) * 1000.0 / float Stopwatch.Frequency)

    let s = xs |> Seq.sort |> Array.ofSeq
    s[s.Length / 2], xs.Count

for n in [ 10; 1000; 100000 ] do
    let v = doc n

    if (Json.firstRenderFault false v).IsSome then
        failwith "the value is not clean"

    let bad = JArr [ v; JObj [ "k", JFloat nan ] ]

    if
        (Json.firstRenderFault false bad) |> Option.map (fun f -> f.Path)
        <> (Json.firstNonFinite bad |> Option.map fst)
    then
        failwith "guard disagrees"

    let fused, c1 = time (fun () -> Json.firstRenderFault false v |> ignore)

    let three, c2 =
        time (fun () ->
            (Json.firstNonFinite v, Json.firstIllFormedString v, Json.firstRepeatedMember v)
            |> ignore)

    let render, c3 = time (fun () -> Json.render v |> ignore)

    printfn
        "RESULT|items=%d|guard (one walk) %.4f ms (%d)|three single-class walks %.4f ms (%d)|render %.4f ms (%d)"
        n
        fused
        c1
        three
        c2
        render
        c3
