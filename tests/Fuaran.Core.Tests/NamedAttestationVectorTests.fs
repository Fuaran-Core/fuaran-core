module Fuaran.Core.Tests.NamedAttestationVectorTests

open System.IO
open Expecto
open Fuaran.Core

// ---------------------------------------------------------------------------
//  Phase 765 — the named attestation's vectors (`laws/named-attestation-laws.json`, DECISIONS.md D326)
//  read back the way a port reads them: every vector is answered twice, by production and by a reading of
//  the file's own description that calls no op-stream function, so a description that no longer says how a
//  record is judged fails here. That the committed bytes are the emitter's is the laws row of
//  `ExportersTests`.
// ---------------------------------------------------------------------------

let private field (name: string) (el: JVal) : JVal option =
    match el with
    | JObj ms -> ms |> List.tryPick (fun (k, v) -> if k = name then Some v else None)
    | _ -> None

let private text (name: string) (el: JVal) : string =
    match field name el with
    | Some(JStr s) -> s
    | other -> failwithf "`%s` is not a string: %A" name other

let private items (name: string) (el: JVal) : JVal list =
    match field name el with
    | Some(JArr xs) -> xs
    | other -> failwithf "`%s` is not an array: %A" name other

/// The SHA-256 of a well-formed string's UTF-8 bytes, by the platform rather than by the kernel.
let private digest (s: string) : string =
    System.Security.Cryptography.SHA256.HashData(System.Text.UTF8Encoding(false, true).GetBytes s)
    |> System.Convert.ToHexString
    |> _.ToLowerInvariant()

let private optional (name: string) (el: JVal) : string option =
    field name el |> Option.map (fun _ -> text name el)

let private linesOf (input: JVal) : string list =
    items "records" input
    |> List.map (function
        | JStr l -> l
        | other -> failwithf "a record line is not a string: %A" other)

let private accepting (input: JVal) : bool =
    field "acceptsLegacyHash" input = Some(JBool true)

// ---- by production ----

let private witness: StreamWitness<string, unit, unit> =
    { Apply = fun _ st -> Ok st
      Encode = JsonString.quote
      Decode = Json.parse >> Result.bind (Decoder.describing Decoder.str) }

let private sink: IAttestationSink =
    { new IAttestationSink with
        member _.Sign head =
            Some
                { Head = head
                  KeyId = "k"
                  Signature = "signed:" + head }

        member _.Verify attestation head =
            attestation.Signature = "signed:" + head }

let private ok (r: Result<'T, 'E>) : 'T =
    match r with
    | Ok x -> x
    | Error e -> failwithf "unexpected refusal: %A" e

let private recordsIn (input: JVal) : OpRecord<string> list =
    linesOf input |> String.concat "\n" |> Jsonl.read witness |> ok

/// Every party in the file is a human.
let private partyIn (input: JVal) : Actor option =
    optional "party" input |> Option.map (Json.parse >> ok >> text "id" >> Human)

let private mintByProduction (input: JVal) : (string * JVal) list =
    let encoding = (EncodingProfile.tryParse (text "encoding" input)).Value
    let chainHash = (ChainHash.tryParse (text "chainHash" input)).Value
    let records = recordsIn input

    match
        (match partyIn input with
         | None -> Attestation.attestHead sink encoding chainHash witness.Encode records
         | Some p -> Attestation.attestHeadAs sink encoding chainHash witness.Encode p records)
    with
    | Ok(Some named) ->
        [ "signs", JStr named.Attestation.Head
          "encoding", JStr named.Encoding.Value
          "chainHash", JStr named.ChainHash.Value ]
    | Ok None -> failwith "the vectors' sink signs"
    | Error(AttestRefusal.LegacyChainHash h) -> [ "refusal", JStr "legacyChainHash"; "chainHash", JStr h ]
    | Error(AttestRefusal.NotUnderNames(e, h)) ->
        [ "refusal", JStr "notUnderNames"; "encoding", JStr e; "chainHash", JStr h ]

let private verifyByProduction (input: JVal) : (string * JVal) list =
    let named =
        { Attestation =
            { Head = text "signed" input
              KeyId = "k"
              Signature = text "signature" input }
          Encoding = optional "encoding" input
          ChainHash = optional "chainHash" input }

    let records = recordsIn input

    match
        (match partyIn input, accepting input with
         | None, false -> Attestation.verifyNamed sink witness.Encode named records
         | None, true -> Attestation.verifyNamedAcceptingLegacyHash sink witness.Encode named records
         | Some p, false -> Attestation.verifyNamedAs sink witness.Encode p named records
         | Some p, true -> Attestation.verifyNamedAsAcceptingLegacyHash sink witness.Encode p named records)
    with
    | Ok() -> [ "answer", JStr "verified" ]
    | Error(NamedAttestationFault.UnknownEncoding n) -> [ "fault", JStr "unknownEncoding"; "name", JStr n ]
    | Error(NamedAttestationFault.UnknownChainHash n) -> [ "fault", JStr "unknownChainHash"; "name", JStr n ]
    | Error(NamedAttestationFault.LegacyChainHash n) -> [ "fault", JStr "legacyChainHash"; "name", JStr n ]
    | Error(NamedAttestationFault.NotUnderNames(e, h)) ->
        [ "fault", JStr "notUnderNames"; "encoding", JStr e; "chainHash", JStr h ]
    | Error(NamedAttestationFault.NotThisSubject(signed, subject)) ->
        [ "fault", JStr "notThisSubject"
          "signed", JStr signed
          "subject", JStr subject ]
    | Error NamedAttestationFault.SignatureRefused -> [ "fault", JStr "signatureRefused" ]
    | Error(NamedAttestationFault.Descriptor f) -> failwithf "no vector seals a descriptor: %A" f

// ---- by the description ----

/// FNV-1a over a string's UTF-16 code units, 8 lowercase hex digits.
let private fnv1a (s: string) : string =
    (0x811c9dc5u, s)
    ||> Seq.fold (fun h c -> (h ^^^ uint32 c) * 0x01000193u)
    |> sprintf "%08x"

/// The hash a name means, over `prev`, `|` and the payload.
let private hashNamed (name: string) : (string -> string -> string) option =
    match name with
    | "fnv1a-32" -> Some(fun prev payload -> fnv1a (prev + "|" + payload))
    | "sha256" -> Some(fun prev payload -> digest (prev + "|" + payload))
    | _ -> None

/// A human's JSON, its id's control characters spelled as the encoding spells them.
let private spelled (encoding: string) (actor: JVal) : string =
    let id =
        text "id" actor
        |> Seq.map (fun c ->
            match c with
            | '\n' when encoding = "v1" -> "\\n"
            | '\r' when encoding = "v1" -> "\\r"
            | '\t' when encoding = "v1" -> "\\t"
            | c when c < ' ' -> sprintf "\\u%04x" (int c)
            | c -> string c)
        |> String.concat ""

    sprintf """{"kind":"%s","id":"%s"}""" (text "kind" actor) id

let private parsed (line: string) : JVal = Json.parse line |> ok

let private headOf (input: JVal) : string =
    match List.tryLast (linesOf input) with
    | None -> ""
    | Some l -> text "hash" (parsed l)

let private isUnder (encoding: string) (hash: string -> string -> string) (input: JVal) : bool =
    match List.tryLast (linesOf input) |> Option.map parsed with
    | None -> true
    | Some l ->
        let seq =
            match field "seq" l with
            | Some(JInt n) -> n
            | other -> failwithf "a seq is no integer: %A" other

        let payload =
            sprintf """{"seq":%d,"actor":%s,"op":"%s"}""" seq (spelled encoding (field "actor" l).Value) (text "op" l)

        hash (text "prevHash" l) payload = text "hash" l

let private subjectOf (encoding: string) (hash: string -> string -> string) (input: JVal) : string =
    match optional "party" input with
    | None -> headOf input
    | Some p -> hash (headOf input) ("attest|" + spelled encoding (parsed p))

let private mintByDescription (input: JVal) : (string * JVal) list =
    let encoding, name = text "encoding" input, text "chainHash" input
    let hash = (hashNamed name).Value

    if name = "fnv1a-32" then
        [ "refusal", JStr "legacyChainHash"; "chainHash", JStr name ]
    elif not (isUnder encoding hash input) then
        [ "refusal", JStr "notUnderNames"
          "encoding", JStr encoding
          "chainHash", JStr name ]
    else
        [ "signs", JStr(subjectOf encoding hash input)
          "encoding", JStr encoding
          "chainHash", JStr name ]

let private verifyByDescription (input: JVal) : (string * JVal) list =
    let encoding = optional "encoding" input |> Option.defaultValue "v2"
    let name = optional "chainHash" input |> Option.defaultValue "fnv1a-32"
    let signed = text "signed" input

    match hashNamed name with
    | _ when encoding <> "v1" && encoding <> "v2" -> [ "fault", JStr "unknownEncoding"; "name", JStr encoding ]
    | None -> [ "fault", JStr "unknownChainHash"; "name", JStr name ]
    | Some _ when name = "fnv1a-32" && not (accepting input) -> [ "fault", JStr "legacyChainHash"; "name", JStr name ]
    | Some hash when not (isUnder encoding hash input) ->
        [ "fault", JStr "notUnderNames"
          "encoding", JStr encoding
          "chainHash", JStr name ]
    | Some hash when signed <> subjectOf encoding hash input ->
        [ "fault", JStr "notThisSubject"
          "signed", JStr signed
          "subject", JStr(subjectOf encoding hash input) ]
    | Some _ when text "signature" input <> "signed:" + signed -> [ "fault", JStr "signatureRefused" ]
    | Some _ -> [ "answer", JStr "verified" ]

/// Every vector's disagreements with production and with the description.
let private check (file: JVal) : (string * string) list =
    [ for v in items "vectors" file do
          let input = (field "input" v).Value

          let want =
              match field "expected" v with
              | Some(JObj ms) -> ms
              | other -> failwithf "`expected` is not an object: %A" other

          let answers =
              match text "case" v with
              | "chainHash" ->
                  let answer (hash: (string -> string -> string) option) =
                      match hash with
                      | Some h -> [ "digest", JStr(h (text "prev" input) (text "payload" input)) ]
                      | None -> [ "fault", JStr "unknownChainHash" ]

                  let name = text "name" input

                  [ "production", answer (ChainHash.tryParse name |> Option.map ChainHash.hashFn)
                    "the description", answer (hashNamed name) ]
              | "mint" ->
                  [ "production", mintByProduction input
                    "the description", mintByDescription input ]
              | "verify" ->
                  [ "production", verifyByProduction input
                    "the description", verifyByDescription input ]
              | other -> failwithf "unknown case %s" other

          for by, got in answers do
              if got <> want then
                  yield text "id" v, sprintf "%s answers %A, the file says %A" by got want ]

let private committed () : JVal =
    let path =
        Path.Combine(OwnedConformance.root (), "laws", LawVectorExport.NamedAttestations.fileName)

    match Json.parse (File.ReadAllText path) with
    | Ok j -> j
    | Error e -> failwithf "%s does not parse: %A" path e

[<Tests>]
let tests =
    testList
        "Phase 765 - the named attestation's vectors"
        [ testCase "the reference reads its own vectors back and answers every one as the file says"
          <| fun _ -> Expect.equal (check (committed ())) [] "every vector agrees, by production and by the description"

          testCase "the vectors say what the decision says"
          <| fun _ ->
              let vectors = items "vectors" (committed ())

              let expected (id: string) =
                  vectors
                  |> List.find (fun v -> text "id" v = id)
                  |> field "expected"
                  |> Option.get
                  |> fun e ->
                      [ "answer"; "refusal"; "fault" ]
                      |> List.pick (fun member' -> optional member' e)

              for id, answer in
                  [ "named-mint-the-legacy-hash", "legacyChainHash"
                    "named-mint-the-legacy-hash-by-a-party", "legacyChainHash"
                    "named-mint-a-hosts-own-hash", "notUnderNames"
                    "named-verify-v1", "verified"
                    "named-verify-v1-over-the-v2-chain", "notUnderNames"
                    "named-verify-v2", "verified"
                    "named-verify-sha256-over-the-fnv1a-32-chain", "notUnderNames"
                    "named-verify-no-encoding-reads-v2", "verified"
                    "named-verify-no-encoding-is-not-v1", "notUnderNames"
                    "named-verify-the-legacy-hash", "legacyChainHash"
                    "named-verify-the-legacy-hash-accepted", "verified"
                    "named-verify-unnamed", "legacyChainHash"
                    "named-verify-unnamed-accepted", "verified"
                    "named-verify-an-unknown-encoding", "unknownEncoding"
                    "named-verify-an-unknown-hash", "unknownChainHash"
                    "named-verify-another-head", "notThisSubject"
                    "named-verify-a-bad-signature", "signatureRefused" ] do
                  Expect.equal (expected id) answer id

          testCase "the checker names a perturbed vector: the read-back can go red"
          <| fun _ ->
              let bent =
                  match committed () with
                  | JObj ms ->
                      ms
                      |> List.map (function
                          | "vectors", JArr(JObj v :: rest) ->
                              let v' =
                                  v
                                  |> List.map (fun (k, x) ->
                                      if k = "expected" then
                                          k, JObj [ "digest", JStr "00000000" ]
                                      else
                                          k, x)

                              "vectors", JArr(JObj v' :: rest)
                          | m -> m)
                      |> JObj
                  | other -> other

              let found = check bent
              Expect.equal (found |> List.map fst |> List.distinct) [ "named-hash-fnv1a-32" ] "the bent vector is named"
              Expect.equal found.Length 2 "by production and by the description" ]
