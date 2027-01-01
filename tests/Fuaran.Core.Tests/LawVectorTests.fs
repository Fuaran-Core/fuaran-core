module Fuaran.Core.Tests.LawVectorTests

open System
open System.IO
open Expecto
open Fuaran.Core

// ---------------------------------------------------------------------------
//  The exported law vectors this repository owns — the `capabilityLaws`
//  vectors (Phase 235) — checked the way a host checks them, and the corpus
//  copy of them held to what this kit renders.
//
//  `LawVectorExport` renders them; nothing here writes into the shared corpus.
//  Emitting is an explicit command (`render laws <dir>`), because the corpus is
//  a separate repository and a suite that wrote into it on every run would
//  dirty a shared clone.
//
//  The `transformLaws` reference vectors and their checks — the sample the law
//  certifies, every vector true of the reference evaluator, the committed file
//  and the corpus copy current, and Phase 216's two readings of a stale copy —
//  left this repository with the evaluator they are answers of, in Phase 258
//  (DECISIONS.md D66). They are the compute repository's now:
//  https://github.com/Fuaran-Core/fuaran-core-compute.
// ---------------------------------------------------------------------------

let private field (name: string) (el: JVal) : JVal option =
    match el with
    | JObj ms -> ms |> List.tryPick (fun (k, v) -> if k = name then Some v else None)
    | _ -> None

let private str (name: string) (el: JVal) : string option =
    match field name el with
    | Some(JStr s) -> Some s
    | _ -> None

// ---------------------------------------------------------------------------
//  Reading a corpus copy against this kit's render — the helpers Phase 216 wrote for the
//  transform vectors' copy, kept for the capability copy's reading below. `kitVersion` is DERIVED
//  from `<Version>`, so a version move restales a copy without any vector changing, and a report
//  must tell that apart from a copy whose vectors differ.
// ---------------------------------------------------------------------------

/// The rendered member carrying the derived stamp.
[<Literal>]
let private stampMember = "kitVersion"

let private emitHere = "dotnet run --project tools/Fuaran.Core.Tools -- render laws"

let private emitCopy =
    "dotnet run --project tools/Fuaran.Core.Tools -- render laws <corpus dir>"

/// The registry's own normalisation, not a second one beside it: `OwnedConformance.fingerprint` IS
/// `String.concat "\n"` of these lines, so the reading below refines the equality
/// the workspace copy registry applies rather than inventing a neighbouring one that could drift from it.
let private fingerprintLines = OwnedConformance.fingerprintLines

// Ordinal throughout, for the reason `OwnedConformance.fingerprintLines` records: the
// culture-sensitive overload of `StartsWith` is not the question anyone means to ask of a
// rendered JSON member.
let private isStampLine (line: string) =
    line.TrimStart().StartsWith("\"" + stampMember + "\"", StringComparison.Ordinal)

/// The stamp as the file itself declares it — read back through the parser rather than off the
/// line, so a report never quotes a version the document does not actually carry.
let private stampOf (text: string) : string option =
    match Json.parse text with
    | Ok doc -> str stampMember doc
    | Error _ -> None

/// A readable window onto one long line, centred on `col`. Centred rather than truncated because
/// a vector line is a whole wire string: two of them shown from the left look identical for a
/// hundred characters and the reader learns nothing about where they parted.
let private window (col: int) (line: string) : string =
    let start = max 0 (col - 40)
    let len = min 110 (line.Length - start)

    (if start > 0 then "… " else "")
    + line.Substring(start, len)
    + (if start + len < line.Length then " …" else "")

/// The first character position at which two lines part.
let private firstDivergence (a: string) (b: string) : int =
    let shared = min a.Length b.Length

    match Seq.tryFindIndex (fun i -> a[i] <> b[i]) (seq { 0 .. shared - 1 }) with
    | Some i -> i
    | None -> shared

let private banner (heading: string) (body: string list) : string =
    let rule = String.replicate 78 "="

    String.concat
        "\n"
        ([ ""; rule; "  " + heading; rule ]
         @ [ for l in body -> "  " + l ]
         @ [ rule; "" ])

// ---------------------------------------------------------------------------
//  Phase 235 — the capabilityLaws vectors, checked the way a host checks them.
// ---------------------------------------------------------------------------
//  Moved here from the UI tier, which rendered them against its own Core pin. Each vector is read
//  back through the public codecs a host has — the capability declaration through
//  `CapabilityCodec.decode`, the args as plain `{name, value}` pairs (keyed by qualified hole name since Phase 712) — and its recorded answer is
//  recomputed rather than trusted, so a perturbed `expected` is named by its id.

let private jstrOf (v: JVal) : string option =
    match v with
    | JStr s -> Some s
    | _ -> None

let private argsOf (v: JVal option) : (string * string) list option =
    match v with
    | Some(JArr items) ->
        let pairs =
            items
            |> List.map (fun a ->
                match str "name" a, str "value" a with
                | Some name, Some value -> Some(name, value)
                | _ -> None)

        if List.forall Option.isSome pairs then
            Some(List.choose id pairs)
        else
            None
    | _ -> None

/// The verdict members `validateArgs` answers with, in the file's host-neutral words.
let private capabilityVerdict (r: Result<unit, InvokeError>) : (string * JVal) list =
    match r with
    | Ok() -> [ "verdict", JStr "accept" ]
    | Error(ArgOutOfSpace(name, _, _)) -> [ "verdict", JStr "reject"; "error", JStr "argOutOfSpace"; "name", JStr name ]
    | Error(UnknownArg(name, _)) -> [ "verdict", JStr "reject"; "error", JStr "unknownArg"; "name", JStr name ]
    | Error _ -> [ "verdict", JStr "reject"; "error", JStr "unexpected" ]

/// A vector's finding against a host whose `validateArgs` is `validate`; `None` when it agrees.
let private checkCapabilityVectorWith
    (validate: Capability -> (string * string) list -> Result<unit, InvokeError>)
    (v: JVal)
    : string option =
    let id = str "id" v |> Option.defaultValue "<no id>"
    let input = field "input" v |> Option.defaultValue (JObj [])

    let expected =
        match field "expected" v with
        | Some(JObj ms) -> ms
        | _ -> []

    let decl (name: string) =
        match str name input with
        | None -> Error(sprintf "%s: input.%s missing" id name)
        | Some d ->
            match CapabilityCodec.decode d with
            | Ok c -> Ok(d, c)
            | Error m -> Error(sprintf "%s: input.%s did not decode (%s)" id name m)

    let differs (actual: (string * JVal) list) =
        if actual = expected then
            None
        else
            Some(sprintf "%s: this kit answers %A but the vector records %A" id actual expected)

    match str "case" v, argsOf (field "args" input) with
    | Some "validateArgs", Some args ->
        match decl "capability" with
        | Error m -> Some m
        | Ok(_, c) -> differs (capabilityVerdict (validate c args))
    | Some "invocationKey", Some args ->
        match decl "capability" with
        | Error m -> Some m
        | Ok(_, c) ->
            // `capturedValue` is the sample's own draw, not something the kit computes from the
            // inputs; it is carried through and checked against the draw separately.
            let captured = expected |> List.filter (fun (k, _) -> k = "capturedValue")

            differs (
                [ "key", JStr(Capability.invocationKey c args)
                  "determinismTag", JStr(Capability.determinismTag c) ]
                @ captured
            )
    | Some "declarationRoundTrip", _ ->
        match decl "declaration" with
        | Error m -> Some m
        | Ok(d, c) ->
            let back = CapabilityCodec.encode c

            if back <> d then
                Some(sprintf "%s: decode-then-encode did not return the input bytes" id)
            else
                differs [ "declaration", JStr back ]
    | Some "registryEnumerate", _ ->
        match field "declarations" input with
        | Some(JArr ds) ->
            let decoded =
                ds |> List.map (fun d -> jstrOf d |> Option.map CapabilityCodec.decode)

            match
                decoded
                |> List.fold
                    (fun acc d ->
                        match acc, d with
                        | Ok r, Some(Ok c) -> CapabilityRegistry.register c r |> Result.mapError (sprintf "%A")
                        | Error e, _ -> Error e
                        | _, Some(Error m) -> Error m
                        | _, None -> Error "a declaration is not a string")
                    (Ok CapabilityRegistry.empty)
            with
            | Error m -> Some(sprintf "%s: the declarations did not register (%s)" id m)
            | Ok r -> differs [ "ids", JArr(CapabilityRegistry.enumerate r |> List.map (fun c -> JStr c.Id)) ]
        | _ -> Some(sprintf "%s: input.declarations missing" id)
    // Phase 642: the declaration reader's refusal, as its code and the path to the fault.
    | Some "declarationRefused", _ ->
        match str "declaration" input with
        | None -> Some(sprintf "%s: input.declaration missing" id)
        | Some d ->
            let segment (p: PathSegment) =
                match p with
                | PathSegment.Key k -> JStr k
                | PathSegment.Index i -> JStr(string i)

            differs (
                match CapabilityCodec.decodeDetailedWith ReadPolicy.Lenient d with
                | Ok _ -> [ "verdict", JStr "accept" ]
                | Error e ->
                    [ "verdict", JStr "reject"
                      "code", JStr(string e.Code)
                      "path", JArr(e.Path |> List.map segment) ]
            )
    // Phase 642: a one-node pipeline type-checked against a registry holding the capability alone.
    | Some "pipelineTypeCheck", _ ->
        match decl "capability", str "pipeline" input |> Option.map CapabilityPipeline.decode with
        | Error m, _ -> Some m
        | _, None -> Some(sprintf "%s: input.pipeline missing" id)
        | _, Some(Error m) -> Some(sprintf "%s: input.pipeline did not decode (%s)" id m)
        | Ok(_, c), Some(Ok p) ->
            match CapabilityRegistry.register c CapabilityRegistry.empty with
            | Error e -> Some(sprintf "%s: the capability did not register (%A)" id e)
            | Ok r ->
                differs (
                    match CapabilityPipeline.typeCheck (CapabilityLookup.ofRegistry r) p with
                    | Ok() -> [ "verdict", JStr "accept" ]
                    | Error(PipelineError.PipelineOutputContradicts(node, cap, _, _)) ->
                        [ "verdict", JStr "reject"
                          "error", JStr "pipelineOutputContradicts"
                          "node", JStr node
                          "capability", JStr cap ]
                    | Error _ -> [ "verdict", JStr "reject"; "error", JStr "unexpected" ]
                )
    | Some other, _ -> Some(sprintf "%s: unknown case `%s`" id other)
    | None, _ -> Some(sprintf "%s: no case" id)

let private checkCapabilityVector: JVal -> string option =
    checkCapabilityVectorWith Capability.validateArgs

let private capabilityVectorsOf (json: string) : Result<JVal list, string> =
    match Json.parse json with
    | Error m -> Error("the capability vector file did not parse: " + m)
    | Ok doc ->
        match field "vectors" doc with
        | Some(JArr items) -> Ok items
        | _ -> Error "the capability vector file carries no `vectors` array"

/// Report the reading through the channel its severity earns. Printed either way: a finding that
/// only a failure would have shown is a finding the ordinary local run does not make.
let private announce (text: string) (fatal: bool) =
    printfn "%s" text
    Console.Out.Flush()

    if fatal then
        failtest text

// ---------------------------------------------------------------------------
//  Phase 276 — the decimal documents, read back the way a host reads them: from the parsed file,
//  with the kit called on each vector's INPUT and held to the file's EXPECTED. A vector the kit
//  disagrees with is named, so a perturbed file goes red here before it reaches a host.
// ---------------------------------------------------------------------------

/// The union case a `%A` rendering opens with: its leading letters, whatever the payload after them.
let private caseName (rendered: string) : string =
    rendered |> Seq.takeWhile Char.IsLetter |> Seq.map string |> String.concat ""

let private decimalVectorsOf (json: string) : Result<JVal list, string> =
    match Json.parse json with
    | Error m -> Error("the decimal vector file did not parse: " + m)
    | Ok doc ->
        match field "vectors" doc with
        | Some(JArr items) -> Ok items
        | _ -> Error "the decimal vector file carries no `vectors` array"

let private allAggFns =
    [ Sum; Mean; Min; Max; Count; Median; StdDev; First; Last; CountDistinct ]

let private cellOfJson (v: JVal) : Cell option =
    match str "kind" v, str "text" v with
    | Some "null", None -> Some Null
    | Some "int", Some t ->
        match
            System.Int32.TryParse(
                t,
                Globalization.NumberStyles.AllowLeadingSign,
                Globalization.CultureInfo.InvariantCulture
            )
        with
        | true, i -> Some(Int i)
        | _ -> None
    | Some "decimal", Some t -> Some(Decimal t)
    | _ -> None

/// The kit's answer to one vector's input, as the `(verdict, member, value)` it must carry, or why
/// the input could not be read.
let private decimalAnswer (case: string) (input: JVal) : Result<string * string * string, string> =
    let accept m v = Ok("accept", m, v)
    let reject e = Ok("reject", "error", e)

    let cellsOf () =
        match field "cells" input with
        | Some(JArr items) ->
            let cells = items |> List.choose cellOfJson

            if List.length cells = List.length items then
                Ok cells
            else
                Error "a cell did not read"
        | _ -> Error "input.cells missing"

    let columnClass (e: ColumnError) = caseName (sprintf "%A" e)

    match case with
    | "canonical" ->
        match str "text" input with
        | Some t ->
            match DecimalText.tryCanonical t with
            | Some c -> accept "canonical" c
            | None -> reject (LawVectorExport.Decimals.refusalClass [ t ])
        | None -> Error "input.text missing"
    | "compare"
    | "add" ->
        match str "a" input, str "b" input with
        | Some a, Some b when case = "compare" ->
            match DecimalText.compare a b with
            | Some c -> accept "order" (string c)
            | None -> reject (LawVectorExport.Decimals.refusalClass [ a; b ])
        | Some a, Some b ->
            match DecimalText.add a b with
            | Some s -> accept "sum" s
            | None -> reject (LawVectorExport.Decimals.refusalClass [ a; b ])
        | _ -> Error "input.a / input.b missing"
    | "toFloat" ->
        match str "text" input with
        | Some t ->
            match DecimalText.tryToFloat t, DecimalText.tryCanonical t with
            | Some f, _ -> accept "float" (FloatLayout.canonical f)
            | None, Some _ -> reject "pastFloatRange"
            | None, None -> reject (LawVectorExport.Decimals.refusalClass [ t ])
        | None -> Error "input.text missing"
    | "codecDecode" ->
        match str "document" input with
        | Some doc ->
            match ColumnCodec.decode doc with
            | Ok src -> accept "canonical" (ColumnCodec.encode src)
            | Error e -> reject (columnClass e)
        | None -> Error "input.document missing"
    | "codecEncode" ->
        cellsOf ()
        |> Result.bind (fun cells ->
            match LawVectorExport.Decimals.source cells |> Result.bind ColumnCodec.tryEncode with
            | Ok text -> accept "canonical" text
            | Error e -> reject (columnClass e))
    | "aggregate" ->
        match str "fn" input with
        | Some tag ->
            match allAggFns |> List.tryFind (fun f -> LawVectorExport.Decimals.aggFnTag f = tag) with
            | None -> Error("unknown fn " + tag)
            | Some fn ->
                cellsOf ()
                |> Result.bind (fun cells ->
                    match LawVectorExport.Decimals.aggregate fn cells with
                    | Ok cell -> accept "token" (Cell.token cell)
                    | Error e -> reject (caseName (sprintf "%A" e)))
        | None -> Error "input.fn missing"
    | other -> Error("unknown case " + other)

// ---------------------------------------------------------------------------
//  Phase 427 — the field vectors (laws/field-laws.json), checked by calling the kit.
// ---------------------------------------------------------------------------

let private fieldVectorsOf (json: string) : Result<JVal list, string> =
    match Json.parse json with
    | Error m -> Error("the field vector file did not parse: " + m)
    | Ok doc ->
        match field "vectors" doc with
        | Some(JArr items) -> Ok items
        | _ -> Error "the field vector file carries no `vectors` array"

/// A schema from a vector member — the entry objects, read by the column codec's own reader.
let private schemaOfJson (v: JVal option) : Result<Schema, string> =
    match v with
    | Some(JArr items) ->
        (Ok [], items)
        ||> List.fold (fun acc el ->
            acc
            |> Result.bind (fun fields ->
                match ColumnCodec.decodeField el with
                | Ok f -> Ok(fields @ [ f ])
                | Error e -> Error("a schema entry did not read: " + ColumnCodec.errorString e)))
    | _ -> Error "a schema member is missing or not an array"

/// The kit's answer to one field vector's input: the verdict and the expected members, each as the
/// canonical text the file carries (a JSON member that is not a string is compared by `Canon`).
let private fieldAnswer (case: string) (input: JVal) : Result<string * (string * string) list, string> =
    let accept members = Ok("accept", members)
    let reject e = Ok("reject", [ "error", e ])
    let columnClass (e: ColumnError) = caseName (sprintf "%A" e)

    match case with
    | "fieldEncode" ->
        match ColumnCodec.decodeField input with
        | Ok f -> accept [ "canonical", Canonical.write Rendering.CrossHost (ColumnCodec.fieldJson f) ]
        | Error e -> Error("the input members did not read as a field: " + ColumnCodec.errorString e)
    | "codecDecode" ->
        match str "document" input with
        | Some doc ->
            match ColumnCodec.decode doc with
            | Ok src -> accept [ "canonical", ColumnCodec.encode src ]
            | Error e -> reject (columnClass e)
        | None -> Error "input.document missing"
    | "fingerprint" ->
        schemaOfJson (field "schema" input)
        |> Result.map (fun s -> "accept", [ "fingerprint", Schema.fingerprint s ])
    | "delta"
    | "classify" ->
        schemaOfJson (field "old" input)
        |> Result.bind (fun old ->
            schemaOfJson (field "target" input)
            |> Result.bind (fun target ->
                let delta = Schema.diff old target

                if case = "delta" then
                    match Schema.patch old delta with
                    | Ok patched ->
                        accept
                            [ "canonical", SchemaDeltaCodec.encode delta
                              "patched", LawVectorExport.Fields.schemaText patched ]
                    | Error e -> Error(sprintf "the delta did not replay: %A" e)
                else
                    match field "dependsOn" input with
                    | Some(JArr deps) ->
                        let deps = deps |> List.choose jstrOf

                        let tag =
                            match Schema.classify deps delta with
                            | SchemaCompat.Compatible -> "compatible"
                            | SchemaCompat.Breaking _ -> "breaking"
                            | SchemaCompat.Unknown _ -> "unknown"

                        accept [ "compat", tag ]
                    | _ -> Error "input.dependsOn missing"))
    | other -> Error("unknown case " + other)

/// `None` when the vector is true of this kit; otherwise what disagreed.
let private checkFieldVector (v: JVal) : string option =
    let id = str "id" v |> Option.defaultValue "<no id>"

    match str "case" v, field "input" v, field "expected" v with
    | Some case, Some input, Some expected ->
        match fieldAnswer case input with
        | Error m -> Some(sprintf "%s: %s" id m)
        | Ok(verdict, members) ->
            let fileValue (name: string) =
                match field name expected with
                | Some(JStr s) -> Some s
                | Some other -> Some(Canonical.write Rendering.CrossHost other)
                | None -> None

            let disagreements =
                ("verdict", verdict) :: members
                |> List.choose (fun (name, value) ->
                    match fileValue name with
                    | Some fv when fv = value -> None
                    | fv -> Some(sprintf "%s: the file expects %s=%A, the kit answers %s" id name fv value))

            match disagreements with
            | [] -> None
            | d :: _ -> Some d
    | _ -> Some(sprintf "%s: case, input or expected missing" id)

/// `None` when the vector is true of this kit; otherwise what disagreed.
let private checkDecimalVector (v: JVal) : string option =
    let id = str "id" v |> Option.defaultValue "<no id>"

    match str "case" v, field "input" v, field "expected" v with
    | Some case, Some input, Some expected ->
        match decimalAnswer case input with
        | Error m -> Some(sprintf "%s: %s" id m)
        | Ok(verdict, memberName, value) ->
            // `order` is a JSON number in the file; every other member is a string.
            let scalar (name: string) =
                match field name expected with
                | Some(JStr s) -> Some s
                | Some(JInt n) -> Some(string n)
                | _ -> None

            match scalar "verdict", scalar memberName with
            | Some fileVerdict, Some fileValue when fileVerdict = verdict && fileValue = value -> None
            | fileVerdict, fileValue ->
                Some(
                    sprintf
                        "%s: the file expects %A %s=%A, the kit answers %s %s=%s"
                        id
                        fileVerdict
                        memberName
                        fileValue
                        verdict
                        memberName
                        value
                )
    | _ -> Some(sprintf "%s: case, input or expected missing" id)

// ---------------------------------------------------------------------------
//  Phase 235 — the corpus copy of capability-laws.json, pinned byte for byte.
// ---------------------------------------------------------------------------
//  The move carried the renderer over unchanged, and this is the pin that says so: the corpus copy
//  must be what THIS renderer produces, line for line and byte for byte, with no exception. Until
//  Phase 661 it admitted one — the invocation keys Phase 225 moved, while the copy waited for the UI
//  tier's Core pin raise (fuaran#1860). That re-sync landed, and from then the copy was this kit's
//  render, so the exception admitted nothing and went. A copy that differs is reported with the line
//  where it parts from the render, and as a stamp-only difference when the `kitVersion` line is all
//  that differs (Phase 216's two readings): both are divergences, and both are fatal where asked.

type private CapabilityCopyReading =
    | CapabilityFresh
    | CapabilityCopyMissing
    | CapabilityDiffers of detail: string

let private classifyCapabilityCopy (copyText: string) (kitText: string) : CapabilityCopyReading =
    let copy = fingerprintLines copyText
    let kit = fingerprintLines kitText

    if copy = kit then
        CapabilityFresh
    elif copy.Length <> kit.Length then
        CapabilityDiffers(sprintf "the corpus copy has %d lines, this kit renders %d" copy.Length kit.Length)
    else
        let differing =
            [ for i in 0 .. copy.Length - 1 do
                  if copy[i] <> kit[i] then
                      yield i ]

        if differing |> List.forall (fun i -> isStampLine copy[i] && isStampLine kit[i]) then
            CapabilityDiffers(
                sprintf
                    "only the stamp differs: the corpus copy carries kitVersion %s, this kit renders %s"
                    (stampOf copyText |> Option.defaultValue "?")
                    (stampOf kitText |> Option.defaultValue "?")
            )
        else
            let i =
                differing
                |> List.find (fun i -> not (isStampLine copy[i] && isStampLine kit[i]))

            let col = firstDivergence copy[i] kit[i]

            CapabilityDiffers(
                sprintf
                    "line %d parts at character %d —
    corpus copy: %s
    this kit:    %s"
                    (i + 1)
                    (col + 1)
                    (window col copy[i])
                    (window col kit[i])
            )

[<Tests>]
let tests =
    testList
        "LawVectors"
        [

          testCase "a fingerprint drops a BOM and NOTHING else - the equality has no hole in its first character"
          <| fun _ ->
              // Found by taking the reading from the registry's own normalisation rather than from
              // a copy of it: `StartsWith(string)` compares by the current culture, under which
              // U+FEFF is IGNORABLE, so the obvious spelling answered true for every text and
              // quietly removed the first character of any document that had no BOM. Both sides of
              // a comparison lost the same character, so nothing was ever reported wrongly - but
              // the one equality this repository's published copies are held to was blind to their
              // first byte, and could not tell an empty document from a crash.
              Expect.equal (OwnedConformance.fingerprint "{ \"a\": 1 }") "{ \"a\": 1 }" "no BOM, nothing dropped"

              Expect.equal
                  (OwnedConformance.fingerprint "\uFEFF{ \"a\": 1 }")
                  "{ \"a\": 1 }"
                  "a leading BOM is dropped, and only it"

              Expect.equal (OwnedConformance.fingerprint "") "" "an empty document fingerprints rather than throwing"
              Expect.equal (OwnedConformance.fingerprint "\n\n  \n") "" "a document of blank lines fingerprints empty"

              Expect.notEqual
                  (OwnedConformance.fingerprint "{ \"a\": 1 }")
                  (OwnedConformance.fingerprint "[ \"a\", 1 ]")
                  "two documents differing only in their first character are not the same copy"

              Expect.equal
                  (String.concat "\n" (fingerprintLines (LawVectorExport.Capabilities.render ())))
                  (OwnedConformance.fingerprint (LawVectorExport.Capabilities.render ()))
                  "the reading's lines ARE the fingerprint's, by construction"

          testCase "presence decides whether the copy is compared; the ask decides only what a finding costs"
          <| fun _ ->
              // The four quadrants, hermetically: a synthesised corpus root and a directory that is
              // not one, so nothing here depends on whether this machine happens to hold the corpus.
              let scratch =
                  Path.Combine(Path.GetTempPath(), "fuaran-core-216-" + Guid.NewGuid().ToString("N"))

              let corpus = Path.Combine(scratch, "corpus")
              let notCorpus = Path.Combine(scratch, "not-a-corpus")

              try
                  Directory.CreateDirectory(Path.Combine(corpus, LawVectorExport.familyDirName))
                  |> ignore

                  Directory.CreateDirectory notCorpus |> ignore

                  File.WriteAllText(Path.Combine(corpus, "manifest.json"), "{ \"schema\": \"s\", \"idl\": \"i\" }")

                  let ask = Some "1"
                  let dont = None

                  let at (askValue: string option) (dir: string) =
                      SiblingCorpus.freshnessWith askValue (Some dir) LawVectorExport.familyDirName scratch

                  match at dont corpus with
                  | SiblingCorpus.Compare(root, fatal) ->
                      Expect.equal root corpus "a present corpus is compared even when the leg was not asked for"
                      Expect.isFalse fatal "and a finding against it is not fatal there"
                  | other -> failtestf "an unasked-for run with a corpus present read as %A" other

                  match at ask corpus with
                  | SiblingCorpus.Compare(_, fatal) -> Expect.isTrue fatal "the ask is what makes a finding fatal"
                  | other -> failtestf "an asked-for run with a corpus present read as %A" other

                  match at dont notCorpus with
                  | SiblingCorpus.NotChecked(why, fatal) ->
                      Expect.isFalse fatal "no corpus and no ask is reported, not failed"
                      Expect.stringContains why "NOT CHECKED" "and it says so in those words"
                  | other -> failtestf "an unasked-for run with no corpus read as %A" other

                  match at ask notCorpus with
                  | SiblingCorpus.NotChecked(_, fatal) ->
                      Expect.isTrue fatal "asked for and absent still FAILS — D31 is unchanged"
                  | other -> failtestf "an asked-for run with no corpus read as %A" other
              finally
                  try
                      Directory.Delete(scratch, true)
                  with _ ->
                      ()

          // ---- Phase 235: capabilityLaws, emitted here rather than by the UI tier ----------------

          testCase
              "the exported capability sample is one capabilityLaws certifies, and each draw gets the verdict the law demands"
          <| fun _ ->
              // The law over the exported seed: the sample is a sample of a PASSING run.
              for r in
                  Conformance.capabilityLaws LawVectorExport.Capabilities.seed LawVectorExport.Capabilities.iterations do
                  Expect.isTrue r.Passed (sprintf "%s: %A" r.Law r.Counterexample)

              // And each computed expectation is the one the law demands, asserted directly rather than
              // through the renderer, so a renderer that recorded the wrong class could not pass.
              for d in LawVectorExport.Capabilities.draws () do
                  Expect.equal
                      (Capability.validateArgs d.Cap [ "x", string d.Lo ])
                      (Ok())
                      (sprintf "iteration %d: the in-space arg is accepted" d.Iteration)

                  match Capability.validateArgs d.Cap [ "x", string (d.Hi + 1) ] with
                  | Error(ArgOutOfSpace _) -> ()
                  | other -> failtestf "iteration %d: out-of-space was not ArgOutOfSpace (%A)" d.Iteration other

                  // Phase 568 — the other halves of each bound's pair: the range is inclusive at both ends.
                  Expect.equal
                      (Capability.validateArgs d.Cap [ "x", string d.Hi ])
                      (Ok())
                      (sprintf "iteration %d: the upper bound is accepted" d.Iteration)

                  match Capability.validateArgs d.Cap [ "x", string (d.Lo - 1) ] with
                  | Error(ArgOutOfSpace _) -> ()
                  | other -> failtestf "iteration %d: past the lower bound was not ArgOutOfSpace (%A)" d.Iteration other

                  match Capability.validateArgs d.Cap [ "nope", string d.Lo ] with
                  | Error(UnknownArg _) -> ()
                  | other -> failtestf "iteration %d: an unknown arg was not UnknownArg (%A)" d.Iteration other

              Expect.isFalse
                  ((LawVectorExport.Capabilities.render ()).Contains "\"unexpected\"")
                  "a vector carried a refusal outside the two the law distinguishes"

          testCase "every rendered document vector reads back through the public codecs and is true of this kit"
          <| fun _ ->
              // Phase 644: the document family is replayed by the capability family's own checker, case
              // for case, which is what lets a port adopt it with the reader it already has.
              match capabilityVectorsOf (LawVectorExport.Documents.render ()) with
              | Error m -> failtest m
              | Ok vectors ->
                  Expect.equal (List.length vectors) 18 "eighteen document vectors"

                  Expect.isEmpty
                      (vectors |> List.choose checkCapabilityVector)
                      "every document vector is true of this kit"

                  Expect.equal
                      (File.ReadAllText(
                          Path.Combine(OwnedConformance.root (), "laws", LawVectorExport.Documents.fileName)
                      ))
                      (LawVectorExport.Documents.render ())
                      "the committed file is the render"

          testCase
              "every argument-object vector reads back through the public codecs and is true of this kit (Phase 714)"
          <| fun _ ->
              let text = LawVectorExport.Arguments.render ()

              let str (name: string) (el: JVal) =
                  match Decoder.field name Decoder.str el with
                  | Ok s -> s
                  | Error e -> failtestf "%s: %s" name (DecodeError.render e)

              let at (name: string) (el: JVal) =
                  match el with
                  | JObj ms ->
                      match ms |> List.tryFind (fun (k, _) -> k = name) with
                      | Some(_, v) -> v
                      | None -> failtestf "no member %s" name
                  | other -> failtestf "not an object: %A" other

              let vectors =
                  match Json.parse text with
                  | Ok doc ->
                      match at "vectors" doc with
                      | JArr vs -> vs
                      | other -> failtestf "vectors is not a list: %A" other
                  | Error e -> failtestf "the file does not parse: %s" e

              Expect.equal (List.length vectors) 22 "the schema and twenty-one objects"

              for v in vectors do
                  let id = str "id" v
                  let input = at "input" v
                  let expected = at "expected" v

                  let cap =
                      match CapabilityCodec.decode (str "capability" input) with
                      | Ok c -> c
                      | Error e -> failtestf "%s: the declaration does not decode: %s" id e

                  match str "case" v with
                  | "argumentSchema" ->
                      Expect.equal
                          (str "schema" expected)
                          (Canonical.write Rendering.CrossHost (Function.toJsonSchema cap.Signature))
                          id
                  | "decodeArgs" ->
                      let answer =
                          match CapabilityCodec.decodeArgs cap (str "arguments" input) with
                          | Ok args ->
                              JObj
                                  [ "verdict", JStr "accept"
                                    "args",
                                    JArr(args |> List.map (fun (n, x) -> JObj [ "name", JStr n; "value", JStr x ])) ]
                          | Error es ->
                              JObj
                                  [ "verdict", JStr "reject"
                                    "refusals",
                                    JArr(
                                        es
                                        |> List.map (fun e ->
                                            JObj
                                                [ "code", JStr(DecodeError.codeName e.Code)
                                                  "path",
                                                  JArr(
                                                      e.Path
                                                      |> List.map (function
                                                          | PathSegment.Key k -> JStr k
                                                          | PathSegment.Index i -> JStr(string i))
                                                  ) ])
                                    ) ]

                      Expect.equal (Json.render expected) (Json.render answer) id
                  | other -> failtestf "%s: an unknown case %s" id other

              Expect.equal
                  (File.ReadAllText(Path.Combine(OwnedConformance.root (), "laws", LawVectorExport.Arguments.fileName)))
                  text
                  "the committed file is the render"

          testCase
              "the argument vectors tell a tree read as authored from one sorted, collapsed or left as given (D298)"
          <| fun _ ->
              // What a host that read the family's description before D298 would answer for a tree:
              // its cross-host canonical text. The vectors must refuse that reading, and the reading
              // that hands the tree's text on untouched, and must not refuse this kit's.
              let field (name: string) (el: JVal) =
                  match el with
                  | JObj ms ->
                      match ms |> List.tryFind (fun (k, _) -> k = name) with
                      | Some(_, v) -> v
                      | None -> failtestf "no member %s" name
                  | other -> failtestf "not an object: %A" other

              let text (el: JVal) =
                  match el with
                  | JStr s -> s
                  | other -> failtestf "not a string: %A" other

              let parsed (s: string) =
                  match Json.parse s with
                  | Ok el -> el
                  | Error e -> failtestf "does not parse: %s" e

              // (vector id, the tree as the vector's text gives it, the value the vector expects for it)
              let trees =
                  match field "vectors" (parsed (LawVectorExport.Arguments.render ())) with
                  | JArr vs ->
                      vs
                      |> List.choose (fun v ->
                          let expected = field "expected" v

                          if
                              text (field "case" v) <> "decodeArgs"
                              || text (field "verdict" expected) <> "accept"
                          then
                              None
                          else
                              let given = text (field "arguments" (field "input" v))

                              let read =
                                  match field "args" expected with
                                  | JArr args ->
                                      args
                                      |> List.tryFind (fun a -> text (field "name" a) = "body")
                                      |> Option.map (fun a -> text (field "value" a))
                                  | other -> failtestf "args is not a list: %A" other

                              read
                              |> Option.map (fun r -> text (field "id" v), given, field "body" (parsed given), r))
                  | other -> failtestf "vectors is not a list: %A" other

              let refusing (reading: JVal -> string) =
                  trees
                  |> List.filter (fun (_, _, tree, read) -> reading tree <> read)
                  |> List.map (fun (id, _, _, _) -> id)

              Expect.isEmpty (refusing Json.render) "this kit's reading passes every vector"

              Expect.equal
                  (refusing (Canonical.write Rendering.CrossHost))
                  [ "arguments-tree-as-authored"; "arguments-tree-negative-zero" ]
                  "a tree read as its cross-host canonical text is refused by both tree vectors, and by no other"

              // Sorted members alone, the float rule left as the kit's: the first vector's finding.
              let rec sorted (v: JVal) =
                  match v with
                  | JObj ms -> JObj(ms |> List.map (fun (k, x) -> k, sorted x) |> List.sortBy fst)
                  | JArr xs -> JArr(xs |> List.map sorted)
                  | other -> other

              Expect.equal
                  (refusing (sorted >> Json.render))
                  [ "arguments-tree-as-authored" ]
                  "sorting a tree's members is refused by the member-order vector"

              // The canonical float alone, the members left as authored: the second vector's finding.
              Expect.equal
                  (refusing (Canonical.write Rendering.Declared))
                  [ "arguments-tree-negative-zero" ]
                  "collapsing a tree's negative zero is refused by the negative-zero vector"

              // The tree's own text, handed on untouched: what the seam keys when it is given the string
              // directly, and not what `decodeArgs` answers once the text holds white space or a number
              // in another spelling. Such a reader answers a substring of the argument text.
              Expect.equal
                  (trees
                   |> List.filter (fun (_, given, _, read) -> not (given.Contains read))
                   |> List.map (fun (id, _, _, _) -> id))
                  [ "arguments-tree-as-authored"; "arguments-tree-negative-zero" ]
                  "a tree handed on as the text gave it is refused by both tree vectors"

          testCase "every rendered capability vector reads back through the public codecs and is true of this kit"
          <| fun _ ->
              match capabilityVectorsOf (LawVectorExport.Capabilities.render ()) with
              | Error m -> failtest m
              | Ok vectors ->
                  Expect.equal
                      (List.length vectors)
                      (12 * LawVectorExport.Capabilities.iterations + 2)
                      "twelve vectors per declared iteration (Phase 642 added the two refusals, each beside its acceptance), and the retired member's two (Phase 711)"

                  let failures = vectors |> List.choose checkCapabilityVector
                  Expect.isEmpty failures (sprintf "%A" failures)

                  // `capturedValue` is the draw, which the kit does not compute from the inputs — so it
                  // is held to the draw here.
                  let captured =
                      vectors
                      |> List.choose (fun v ->
                          match str "case" v, field "expected" v with
                          | Some "invocationKey", Some e ->
                              match field "capturedValue" e with
                              | Some(JInt n) -> Some n
                              | _ -> None
                          | _ -> None)

                  Expect.equal
                      captured
                      (LawVectorExport.Capabilities.draws () |> List.map _.Realized)
                      "each invocation-key vector carries its iteration's drawn capture value"

          testCase "the capability checker names a perturbed vector — the oracle leg can go red"
          <| fun _ ->
              let kit = LawVectorExport.Capabilities.render ()

              let perturbed =
                  match kit.IndexOf("\"verdict\": \"accept\"", StringComparison.Ordinal) with
                  | -1 -> failtest "the rendered file carries no accept verdict to perturb"
                  | i -> kit.Substring(0, i) + "\"verdict\": \"reject\"" + kit.Substring(i + 19)

              match capabilityVectorsOf perturbed with
              | Error m -> failtest m
              | Ok vectors ->
                  let failures = vectors |> List.choose checkCapabilityVector
                  Expect.equal (List.length failures) 1 "exactly the perturbed vector is named"
                  Expect.stringContains (List.head failures) "capability-0-accept" "and by its id"

          // Phase 568 — the planted defect: a host whose range check is one unit off a bound, early or
          // late, at either end, is a host that answers every vector as the reference does under that
          // bound shifted (the D226 simulation), and each of the four must fail the vector at or past it.
          testCase
              "go-red: a host one unit off either bound of an integer range, early or late, fails the capability vectors"
          <| fun _ ->
              let shifted (dLo: int) (dHi: int) (c: Capability) =
                  { c with
                      Signature =
                          { c.Signature with
                              Holes =
                                  c.Signature.Holes
                                  |> List.map (fun h ->
                                      match h.Kind with
                                      | ValueHole(IntRange(lo, hi)) ->
                                          { h with
                                              Kind = ValueHole(IntRange(lo + dLo, hi + dHi)) }
                                      | _ -> h) } }

              match capabilityVectorsOf (LawVectorExport.Capabilities.render ()) with
              | Error m -> failtest m
              | Ok vectors ->
                  for host, dLo, dHi, pinnedBy in
                      [ "the lower bound early", 1, 0, "accept"
                        "the lower bound late", -1, 0, "past-lower-bound"
                        "the upper bound early", 0, -1, "at-upper-bound"
                        "the upper bound late", 0, 1, "out-of-space" ] do
                      let failed =
                          vectors
                          |> List.choose (
                              checkCapabilityVectorWith (fun c args -> Capability.validateArgs (shifted dLo dHi c) args)
                          )
                          |> List.map (fun f -> f.Split(':').[0])

                      printfn "a host off %s fails %d capability vectors: %A" host failed.Length failed

                      Expect.isTrue
                          (failed |> List.exists (fun id -> id.EndsWith("-" + pinnedBy)))
                          (sprintf "a host off %s fails the %s vectors" host pinnedBy)

          testCase "the rendered capability artefact is LF-only and byte-stable across renders"
          <| fun _ ->
              let once = LawVectorExport.Capabilities.render ()
              Expect.equal once (LawVectorExport.Capabilities.render ()) "two renders produce the same bytes"
              Expect.isFalse (once.Contains "\r") "no CR may reach a corpus byte-compared across three OSes"

          testCase
              "the committed conformance/laws/capability-laws.json agrees with this kit (its freshness is the exporter table\'s)"
          <| fun _ ->
              let path = LawVectorExport.capabilityPath (OwnedConformance.root ())

              if not (File.Exists path) then
                  failtestf
                      "this repository carries no %s at '%s' — re-run `render laws` (no argument writes into conformance/) and commit the result"
                      LawVectorExport.Capabilities.fileName
                      path
              else
                  let committed = File.ReadAllText path

                  match capabilityVectorsOf committed with
                  | Error m -> failtest ("the committed capability vectors did not read: " + m)
                  | Ok vectors ->
                      let failures = vectors |> List.choose checkCapabilityVector

                      Expect.isEmpty
                          failures
                          (sprintf "the committed capability vectors disagree with this kit: %A" failures)

          testCase "the corpus copy of laws/capability-laws.json is this renderer's output byte for byte"
          <| fun _ ->
              match SiblingCorpus.freshness LawVectorExport.familyDirName with
              | SiblingCorpus.NotChecked(why, true) -> failtest why
              | SiblingCorpus.NotChecked(why, false) ->
                  printfn "%s" (banner "CAPABILITY CORPUS COPY NOT CHECKED" [ why ])
                  Console.Out.Flush()
                  skiptest why
              | SiblingCorpus.Compare(root, fatal) ->
                  let copy = LawVectorExport.capabilityPath root

                  let reading =
                      if File.Exists copy then
                          classifyCapabilityCopy (File.ReadAllText copy) (LawVectorExport.Capabilities.render ())
                      else
                          CapabilityCopyMissing

                  match reading with
                  | CapabilityFresh -> ()
                  | CapabilityCopyMissing ->
                      announce
                          (banner
                              "CAPABILITY CORPUS COPY MISSING"
                              [ sprintf "expected at  %s" copy
                                SiblingCorpus.pinSummary root
                                "    " + emitCopy ])
                          fatal
                  | CapabilityDiffers detail ->
                      announce
                          (banner
                              "CAPABILITY CORPUS COPY DIFFERS"
                              [ sprintf "copy  %s" copy
                                SiblingCorpus.pinSummary root
                                ""
                                detail
                                ""
                                "    " + emitHere
                                "    " + emitCopy ])
                          fatal

          testCase "the capability copy reading admits no lag: a moved stamp or a moved invocation key is a divergence"
          <| fun _ ->
              // The go-red, hermetically. Since Phase 661 nothing is admitted: the two moves the
              // retired key-lag reading excused are each a divergence, and the stamp-only one says so.
              let kit = LawVectorExport.Capabilities.render ()

              Expect.equal (classifyCapabilityCopy kit kit) CapabilityFresh "an unperturbed copy is fresh"

              match classifyCapabilityCopy (kit.Replace("\"kitVersion\": \"", "\"kitVersion\": \"old-")) kit with
              | CapabilityDiffers detail -> Expect.stringContains detail "only the stamp differs" "named as stamp-only"
              | other -> failtestf "a stamp-only copy read as %A" other

              let keyMoved =
                  System.Text.RegularExpressions
                      .Regex("\"key\": \"[^\"]*\"", System.Text.RegularExpressions.RegexOptions.CultureInvariant)
                      .Replace(kit, (fun (m: System.Text.RegularExpressions.Match) -> m.Value.Replace("#", "#00")), 1)

              Expect.notEqual keyMoved kit "the perturbation moved an invocation key"

              match classifyCapabilityCopy keyMoved kit with
              | CapabilityDiffers detail -> Expect.stringContains detail "parts at character" "named by its line"
              | other -> failtestf "a copy whose invocation key moved read as %A" other

          // ---- Phase 276: the exact decimal's documents ----------------------------------------

          testCase "every rendered decimal vector reads back from the file and is true of this kit"
          <| fun _ ->
              match decimalVectorsOf (LawVectorExport.Decimals.render ()) with
              | Error m -> failtest m
              | Ok vectors ->
                  Expect.equal
                      (List.length vectors)
                      (List.length (LawVectorExport.Decimals.allVectors ()))
                      "one rendered vector per authored input"

                  let failures = vectors |> List.choose checkDecimalVector
                  Expect.isEmpty failures (sprintf "every vector agrees with the kit: %A" failures)

          testCase "the decimal documents reach every case, and both verdicts in every case that can refuse"
          <| fun _ ->
              let vectors = LawVectorExport.Decimals.allVectors ()

              let verdicts case =
                  vectors
                  |> List.filter (fun v -> v.Case = case)
                  |> List.map (fun v -> v.Expected |> List.head |> snd |> CorpusFile.renderCell)
                  |> List.distinct
                  |> List.sort

              // `codecEncode` and `aggregate` refuse too; every case does, so every case shows both.
              for case in
                  [ "canonical"
                    "compare"
                    "add"
                    "toFloat"
                    "codecDecode"
                    "codecEncode"
                    "aggregate" ] do
                  Expect.equal
                      (verdicts case)
                      [ "\"accept\""; "\"reject\"" ]
                      (sprintf "the %s vectors carry an accept and a refusal" case)

              let ids = vectors |> List.map _.Id
              Expect.equal (List.distinct ids) ids "vector ids are unique"

          testCase "the decimal checker names a perturbed vector — the oracle leg can go red"
          <| fun _ ->
              let kit = LawVectorExport.Decimals.render ()

              for good, bad in
                  [ "\"canonical\": \"12.5\"", "\"canonical\": \"12.50\""
                    "\"sum\": \"1\"", "\"sum\": \"1.0\""
                    "\"order\": -1", "\"order\": 1"
                    "\"error\": \"TypeMismatch\"", "\"error\": \"MalformedShape\"" ] do
                  let i = kit.IndexOf(good, StringComparison.Ordinal)
                  Expect.isGreaterThanOrEqual i 0 (sprintf "the render carries %s to perturb" good)
                  let perturbed = kit.Substring(0, i) + bad + kit.Substring(i + good.Length)

                  match decimalVectorsOf perturbed with
                  | Error m -> failtest m
                  | Ok vectors ->
                      Expect.equal
                          (vectors |> List.choose checkDecimalVector |> List.length)
                          1
                          (sprintf "perturbing %s is one named disagreement" good)

          testCase "the rendered decimal artefact is LF-only, ASCII-escaped where it must be, and byte-stable"
          <| fun _ ->
              let once = LawVectorExport.Decimals.render ()
              Expect.equal once (LawVectorExport.Decimals.render ()) "two renders produce the same bytes"
              Expect.isFalse (once.Contains "\r") "no CR may reach a corpus byte-compared across three OSes"

              Expect.stringContains
                  once
                  (sprintf "\"kitVersion\": \"%s\"" (LawVectorExport.kitVersion ()))
                  "stamped with this kit's version"

          // ---- Phase 893: the 64-bit integer's documents ----------------------------------------

          testCase "the int64 documents render byte-stable, reach every case with both verdicts, and carry unique ids"
          <| fun _ ->
              let once = LawVectorExport.Int64s.render ()
              Expect.equal once (LawVectorExport.Int64s.render ()) "two renders produce the same bytes"
              Expect.isFalse (once.Contains "\r") "no CR may reach a corpus byte-compared across three OSes"
              let vectors = LawVectorExport.Int64s.allVectors ()

              for case in [ "canonical"; "codecDecode"; "codecEncode"; "aggregate" ] do
                  Expect.equal
                      (vectors
                       |> List.filter (fun v -> v.Case = case)
                       |> List.map (fun v -> v.Expected |> List.head |> snd |> CorpusFile.renderCell)
                       |> List.distinct
                       |> List.sort)
                      [ "\"accept\""; "\"reject\"" ]
                      (sprintf "the %s vectors carry an accept and a refusal" case)

              let ids = vectors |> List.map _.Id
              Expect.equal (List.distinct ids) ids "vector ids are unique"

          testCase
              "the committed conformance/laws/decimal-laws.json agrees with this kit (its freshness is the exporter table\'s)"
          <| fun _ ->
              let path = LawVectorExport.decimalPath (OwnedConformance.root ())

              if not (File.Exists path) then
                  failtestf
                      "this repository carries no %s at '%s' — re-run `render laws` (no argument writes into conformance/) and commit the result"
                      LawVectorExport.Decimals.fileName
                      path
              else
                  let committed = File.ReadAllText path

                  match decimalVectorsOf committed with
                  | Error m -> failtest ("the committed decimal vectors did not read: " + m)
                  | Ok vectors ->
                      Expect.isEmpty
                          (vectors |> List.choose checkDecimalVector)
                          "the committed decimal vectors agree with this kit"

          testCase "the corpus copy of laws/decimal-laws.json is this renderer's output"
          <| fun _ ->
              match SiblingCorpus.freshness LawVectorExport.familyDirName with
              | SiblingCorpus.NotChecked(why, true) -> failtest why
              | SiblingCorpus.NotChecked(why, false) ->
                  printfn "%s" (banner "DECIMAL CORPUS COPY NOT CHECKED" [ why ])
                  Console.Out.Flush()
                  skiptest why
              | SiblingCorpus.Compare(root, fatal) ->
                  let copy = LawVectorExport.decimalPath root

                  if not (File.Exists copy) then
                      announce
                          (banner
                              "DECIMAL CORPUS COPY MISSING"
                              [ sprintf "expected at  %s" copy
                                SiblingCorpus.pinSummary root
                                "    " + emitCopy ])
                          fatal
                  elif
                      OwnedConformance.fingerprint (File.ReadAllText copy)
                      <> OwnedConformance.fingerprint (LawVectorExport.Decimals.render ())
                  then
                      announce
                          (banner
                              "DECIMAL CORPUS COPY DIFFERS"
                              [ sprintf "copy  %s" copy
                                SiblingCorpus.pinSummary root
                                "    " + emitHere
                                "    " + emitCopy ])
                          fatal

          // -------------------------------------------------------------------
          //  Phase 427 — the field vectors.
          // -------------------------------------------------------------------

          testCase "every rendered field vector reads back from the file and is true of this kit"
          <| fun _ ->
              match fieldVectorsOf (LawVectorExport.Fields.render ()) with
              | Error m -> failtest m
              | Ok vectors ->
                  Expect.equal
                      (List.length vectors)
                      (List.length (LawVectorExport.Fields.allVectors ()))
                      "one rendered vector per authored input"

                  let failures = vectors |> List.choose checkFieldVector
                  Expect.isEmpty failures (sprintf "every vector agrees with the kit: %A" failures)

          testCase "the field documents reach every case, and both verdicts where a case can refuse"
          <| fun _ ->
              let vectors = LawVectorExport.Fields.allVectors ()
              let cases = vectors |> List.map _.Case |> List.distinct |> List.sort

              Expect.equal
                  cases
                  [ "classify"; "codecDecode"; "delta"; "fieldEncode"; "fingerprint" ]
                  "the five cases a host mirrors"

              let verdicts (case: string) =
                  vectors
                  |> List.filter (fun v -> v.Case = case)
                  |> List.map (fun v ->
                      v.Expected
                      |> List.find (fun (k, _) -> k = "verdict")
                      |> snd
                      |> CorpusFile.renderCell)
                  |> List.distinct
                  |> List.sort

              Expect.equal (verdicts "codecDecode") [ "\"accept\""; "\"reject\"" ] "decode reaches both verdicts"

              let compats =
                  vectors
                  |> List.filter (fun v -> v.Case = "classify")
                  |> List.map (fun v ->
                      v.Expected
                      |> List.find (fun (k, _) -> k = "compat")
                      |> snd
                      |> CorpusFile.renderCell)
                  |> List.distinct
                  |> List.sort

              Expect.equal compats [ "\"breaking\""; "\"compatible\""; "\"unknown\"" ] "classify reaches every verdict"

              Expect.isTrue
                  (vectors
                   |> List.exists (fun v ->
                       v.Case = "delta"
                       && (v.Expected
                           |> List.exists (fun (k, s) ->
                               k = "canonical" && (CorpusFile.renderCell s).Contains "amended"))))
                  "a delta vector carries the amended member"

              Expect.isTrue
                  (vectors
                   |> List.exists (fun v ->
                       v.Case = "delta"
                       && (v.Expected
                           |> List.exists (fun (k, s) ->
                               k = "canonical" && not ((CorpusFile.renderCell s).Contains "amended")))))
                  "and one does not, so the pre-427 delta bytes are pinned"

          testCase "the field checker names a perturbed vector — the oracle leg can go red"
          <| fun _ ->
              let kit = LawVectorExport.Fields.render ()

              let perturbed =
                  match kit.IndexOf("\"fingerprint\": \"", StringComparison.Ordinal) with
                  | -1 -> failtest "the rendered file carries no fingerprint to perturb"
                  | i -> kit.Substring(0, i) + "\"fingerprint\": \"0" + kit.Substring(i + 16)

              match fieldVectorsOf perturbed with
              | Error m -> failtest m
              | Ok vectors ->
                  let failures = vectors |> List.choose checkFieldVector
                  Expect.equal (List.length failures) 1 "exactly the perturbed vector is named"
                  Expect.stringContains (List.head failures) "fingerprint-two-columns" "and by its id"

          testCase "the rendered field artefact is LF-only and byte-stable across renders"
          <| fun _ ->
              let once = LawVectorExport.Fields.render ()
              Expect.equal once (LawVectorExport.Fields.render ()) "two renders produce the same bytes"
              Expect.isFalse (once.Contains "\r") "no CR may reach a corpus byte-compared across three OSes"

          testCase
              "the committed conformance/laws/field-laws.json agrees with this kit (its freshness is the exporter table\'s)"
          <| fun _ ->
              let path = LawVectorExport.fieldPath (OwnedConformance.root ())

              if not (File.Exists path) then
                  failtestf
                      "this repository carries no %s at '%s' — re-run `render laws` (no argument writes into conformance/) and commit the result"
                      LawVectorExport.Fields.fileName
                      path
              else
                  let committed = File.ReadAllText path

                  match fieldVectorsOf committed with
                  | Error m -> failtest ("the committed field vectors did not read: " + m)
                  | Ok vectors ->
                      Expect.isEmpty
                          (vectors |> List.choose checkFieldVector)
                          "the committed field vectors agree with this kit"

          testCase "the corpus copy of laws/field-laws.json is this renderer's output"
          <| fun _ ->
              match SiblingCorpus.freshness LawVectorExport.familyDirName with
              | SiblingCorpus.NotChecked(why, true) -> failtest why
              | SiblingCorpus.NotChecked(why, false) ->
                  printfn "%s" (banner "FIELD CORPUS COPY NOT CHECKED" [ why ])
                  Console.Out.Flush()
                  skiptest why
              | SiblingCorpus.Compare(root, fatal) ->
                  let copy = LawVectorExport.fieldPath root

                  if not (File.Exists copy) then
                      announce
                          (banner
                              "FIELD CORPUS COPY MISSING"
                              [ sprintf "expected at  %s" copy
                                SiblingCorpus.pinSummary root
                                "    " + emitCopy ])
                          fatal
                  elif
                      OwnedConformance.fingerprint (File.ReadAllText copy)
                      <> OwnedConformance.fingerprint (LawVectorExport.Fields.render ())
                  then
                      announce
                          (banner
                              "FIELD CORPUS COPY DIFFERS"
                              [ sprintf "copy  %s" copy
                                SiblingCorpus.pinSummary root
                                "    " + emitHere
                                "    " + emitCopy ])
                          fatal

          // -------------------------------------------------------------------
          //  Phase 394 — the corpus laws/manifest.json rows beside the files.
          // -------------------------------------------------------------------

          testCase "the manifest restamp moves exactly the derived members of exactly Core's rows"
          <| fun _ ->
              // A manifest shaped like the corpus's: Core's two rows stale in every derived member, a
              // row Core does not own, and a description that MENTIONS the members inside a string.
              let stale =
                  String.concat
                      "\n"
                      [ "{"
                        "  \"version\": 1,"
                        "  \"families\": ["
                        "    { \"id\": \"capabilityLaws\", \"kind\": \"law-vectors\", \"file\": \"capability-laws.json\", \"kitVersion\": \"0.1.0\", \"seed\": 1, \"iterations\": 2, \"vectors\": 3, \"description\": \"mentions \\\"kitVersion\\\": \\\"9.9.9\\\" and \\\"vectors\\\": 7 in prose\" },"
                        "    { \"id\": \"decimal\", \"kind\": \"law-vectors\", \"file\": \"decimal-laws.json\", \"kitVersion\": \"0.1.0\", \"vectors\": 3, \"description\": \"d\" },"
                        "    { \"id\": \"transformLaws\", \"kind\": \"law-vectors\", \"file\": \"transform-laws.json\", \"kitVersion\": \"0.1.0\", \"vectors\": 16, \"description\": \"another producer's row\" }"
                        "  ],"
                        "  \"notExported\": []"
                        "}"
                        "" ]

              let rows =
                  [ "capabilityLaws",
                    LawVectorExport.derivedMembers (LawVectorExport.Capabilities.render ())
                    |> Result.defaultWith failwith
                    "decimal",
                    LawVectorExport.derivedMembers (LawVectorExport.Decimals.render ())
                    |> Result.defaultWith failwith ]

              let files =
                  [ "capabilityLaws", Some(LawVectorExport.Capabilities.render ())
                    "decimal", Some(LawVectorExport.Decimals.render ()) ]

              Expect.isNonEmpty
                  (LawVectorExport.manifestFindings stale files)
                  "the go-red: stale rows are findings before the restamp"

              match LawVectorExport.restampManifest stale rows with
              | Error why -> failtestf "the restamp refused a well-formed manifest: %s" why
              | Ok restamped ->
                  Expect.isEmpty (LawVectorExport.manifestFindings restamped files) "every derived member now agrees"

                  let kit = LawVectorExport.kitVersion ()
                  let staleLines = stale.Split('\n')
                  let newLines = restamped.Split('\n')
                  Expect.equal newLines.Length staleLines.Length "no line is added or dropped"

                  for i in 0 .. staleLines.Length - 1 do
                      if
                          not (
                              staleLines[i].Contains "\"capabilityLaws\""
                              || staleLines[i].Contains "\"decimal\""
                          )
                      then
                          Expect.equal newLines[i] staleLines[i] "a line outside Core's rows is byte-identical"

                  Expect.stringContains restamped (sprintf "\"kitVersion\": \"%s\"" kit) "the stamp is this kit's"

                  Expect.stringContains
                      restamped
                      "mentions \\\"kitVersion\\\": \\\"9.9.9\\\" and \\\"vectors\\\": 7 in prose"
                      "a member named inside a string is untouched"

                  Expect.stringContains
                      restamped
                      "\"kitVersion\": \"0.1.0\", \"vectors\": 16"
                      "another producer's row is untouched"

                  Expect.equal
                      (LawVectorExport.restampManifest restamped rows)
                      (Ok restamped)
                      "the restamp is idempotent"

          testCase "the manifest restamp refuses a row it cannot edit surgically"
          <| fun _ ->
              let rows =
                  [ "decimal",
                    LawVectorExport.derivedMembers (LawVectorExport.Decimals.render ())
                    |> Result.defaultWith failwith ]

              let manifest (row: string) =
                  "{\n  \"families\": [\n    " + row + "\n  ]\n}\n"

              let refusal (text: string) =
                  match LawVectorExport.restampManifest text rows with
                  | Error why -> why
                  | Ok _ -> failtestf "restamped a manifest it should have refused:\n%s" text

              Expect.stringContains
                  (refusal (manifest "{ \"id\": \"capabilityLaws\", \"kitVersion\": \"0.1.0\", \"vectors\": 1 }"))
                  "no one-line row for `decimal`"
                  "an absent row is refused — adding a family to the shared index is an edit made once"

              Expect.stringContains
                  (refusal (manifest "{ \"id\": \"decimal\", \"kitVersion\": \"0.1.0\" }"))
                  "declares no `vectors` member"
                  "a row missing a derived member is refused"

              Expect.stringContains
                  (refusal (
                      manifest (
                          "{ \"id\": \"decimal\", \"kitVersion\": \"0.1.0\", \"vectors\": 1 },\n    "
                          + "{ \"id\": \"decimal\", \"kitVersion\": \"0.1.0\", \"vectors\": 1 }"
                      )
                  ))
                  "2 rows for `decimal`"
                  "a repeated row is refused"

          testCase "the corpus laws/manifest.json rows describe the files beside them"
          <| fun _ ->
              match SiblingCorpus.freshness LawVectorExport.familyDirName with
              | SiblingCorpus.NotChecked(why, true) -> failtest why
              | SiblingCorpus.NotChecked(why, false) ->
                  printfn "%s" (banner "LAWS MANIFEST ROWS NOT CHECKED" [ why ])
                  Console.Out.Flush()
                  skiptest why
              | SiblingCorpus.Compare(root, fatal) ->
                  let manifest = LawVectorExport.manifestPath root

                  let findings =
                      if File.Exists manifest then
                          LawVectorExport.manifestRows
                          |> List.map (fun (id, fileName) ->
                              let path = Path.Combine(LawVectorExport.familyDir root, fileName)

                              id,
                              (if File.Exists path then
                                   Some(File.ReadAllText path)
                               else
                                   None))
                          |> LawVectorExport.manifestFindings (File.ReadAllText manifest)
                      else
                          [ sprintf "no %s at '%s'" LawVectorExport.manifestFileName manifest ]

                  if not findings.IsEmpty then
                      announce
                          (banner
                              "LAWS MANIFEST ROWS DISAGREE WITH THE FILES BESIDE THEM"
                              ([ sprintf "manifest  %s" manifest; SiblingCorpus.pinSummary root; "" ]
                               @ findings
                               @ [ ""
                                   "`render laws <corpus dir>` restamps the rows with the files (Phase 394):"
                                   "    " + emitCopy ]))
                          fatal

          // Phase 564 — this repository's own law-family index, at home only.
          testCase "the own law index is written at the family's home and is never handed to a corpus checkout"
          <| fun _ ->
              let row =
                  Exporters.tableWith (fun () -> [])
                  |> List.find (fun e -> e.Family = LawVectorExport.familyDirName)

              let rows = Approval.registry.Value
              let own = LawVectorExport.manifestPath (OwnedConformance.root ())

              let atHome =
                  Exporters.filesFor rows None row (Exporters.Own(OwnedConformance.root ()))

              Expect.isTrue
                  (atHome |> List.exists (fun (p, _) -> Path.GetFullPath p = Path.GetFullPath own))
                  "the family's home receives its own index"

              let corpus =
                  Path.Combine(Path.GetTempPath(), "core-564-laws-" + string (Guid.NewGuid()))

              let elsewhere = Exporters.filesFor rows None row (Exporters.Elsewhere corpus)

              Expect.isFalse
                  (elsewhere
                   |> List.exists (fun (p, _) -> Path.GetFileName p = LawVectorExport.manifestFileName))
                  "a corpus checkout's laws/manifest.json is its shared index: the own index is never handed to it"

              Expect.equal
                  (LawVectorExport.ownManifest (LawVectorExport.emitted "")).Families.Length
                  (LawVectorExport.emitted "").Length
                  "the own index has one row per law file this repository emits" ]
