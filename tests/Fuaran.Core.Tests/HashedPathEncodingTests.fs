module Fuaran.Core.Tests.HashedPathEncodingTests

open Expecto
open Fuaran.Core

// Phase 762 (DECISIONS.md D300) — the function and query hashed paths name their encoding. The content
// pack's signature fingerprint and a slot tree's spelling take an `EncodingProfile`; the capability and query
// registries' keyed journals take their `StreamConfig` from the caller. Each entry that names none delegates
// under `v2` or `StreamConfig.canonical`, and the pins below hold every key, fingerprint and journal hash
// equal to what the commit this phase starts from (645dd62b) computed. `Seam.dispatchCapturedIn` is reached through
// both registries' twins.

// ---- a signature over every value space ----

let private hole (name: string) (space: ValueSpace) : SigEntry =
    { Addr = name
      Name = name
      Kind = ValueHole space
      Required = false }

/// One optional hole per value space. The enum's second member holds a tab, so the signature's tool schema
/// spells a control character and its fingerprint differs between `v1` and `v2`.
let private everySpaceSig: Signature =
    { Name = "every-space"
      Holes =
        [ hole "i" (IntRange(0, 100))
          hole "f" (FloatRange(0.0, 10.0))
          hole "s" (StringLen(0, 20))
          hole "e" (Enum [ "a"; "b\tc" ])
          hole "any" AnyString
          { hole "t" AnyString with
              Kind = SlotHole(Some "para") }
          { hole "u" AnyString with
              Kind = SlotHole None }
          hole "d" (Document(Some "Order")) ]
      Effect =
        { Host = ReadsHost
          Determinism = Effect.network } }

/// A signature whose tool schema spells no control character: the same fingerprint under both encodings.
let private plainSig: Signature =
    { Name = "plain"
      Holes =
        [ { hole "h0" (IntRange(0, 100)) with
              Required = true } ]
      Effect = Effect.pureDeterministic }

let private everySpace: Capability =
    Capability.create "every-space" everySpaceSig Server (Returns.Value AnyString)

let private fingerprintUnder (p: EncodingProfile) (sg: Signature) : string =
    Function.toSchema sg |> Json.renderWith p |> Hash.fnv1a

/// The value a name is paired with in a pin table.
let private lookup (name: string) (pairs: (string * 'v) list) : 'v =
    pairs |> List.find (fst >> (=) name) |> snd

// ---- the pins: what 645dd62b computed ----

/// `ContentPack.signatureFingerprint` at 645dd62b.
let private everySpaceFingerprint = "632d00f4"

let private plainFingerprint = "ef3593e1"

/// One argument per value space, as a model writes it: the tree's members out of sorted order, a string
/// holding a line feed at depth, a float zero and a number written `1.50`.
let private memberText: (string * string) list =
    [ "i", "7"
      "f", "1.50"
      "s", "\"x\\ny\""
      "e", "\"b\\tc\""
      "any", "\"q\\tr\""
      "t", """{"kind":"para","text":"a\nb","b":1,"a":2,"z":-0.0}"""
      "u", """{"kind":"x","n":[1,2.50]}"""
      "d", """{"b":"x\ny","a":1}""" ]

/// `Capability.invocationKey` over `CapabilityCodec.decodeArgs` of each one-member object, at 645dd62b.
let private keyPins: (string * string) list =
    [ "i", "every-space#0d40cefb"
      "f", "every-space#1b09571d"
      "s", "every-space#838f68c5"
      "e", "every-space#047d1492"
      "any", "every-space#06a995d3"
      "t", "every-space#41724a70"
      "u", "every-space#47bde430"
      "d", "every-space#ed9df320" ]

/// The key, and the FNV-1a of the grant's pre-image, over every member at once, at 645dd62b.
let private allKeyPin = "every-space#c0aa9105"

let private allPreimagePin = "bf5c309c"

let private objectOf (members: (string * string) list) : string =
    "{"
    + (members |> List.map (fun (n, v) -> "\"" + n + "\":" + v) |> String.concat ",")
    + "}"

let private decoded (text: string) : (string * string) list =
    match CapabilityCodec.decodeArgs everySpace text with
    | Ok args -> args
    | Error e -> failwithf "decodeArgs refused %s: %A" text e

let private decodedIn (p: EncodingProfile) (text: string) : (string * string) list =
    match Json.parse text with
    | Error e -> failwithf "not JSON: %s" e
    | Ok el ->
        match CapabilityCodec.decodeArgsJsonIn p everySpace el with
        | Ok args -> args
        | Error e -> failwithf "decodeArgsJsonIn refused %s: %A" text e

// ---- content packs ----

let private entryOf (id: string) (sg: Signature) : FunctionEntry =
    FunctionRegistry.entry (Capability.create id sg BuildTime (Returns.Value(SlotTree(Some "doc"))))

let private registryOf (entries: FunctionEntry list) : FunctionRegistry<unit> =
    entries
    |> List.fold
        (fun r e ->
            match FunctionRegistry.register e r with
            | Ok r' -> r'
            | Error err -> failwithf "register failed: %A" err)
        FunctionRegistry.empty

let private packOf (version: string) : PackManifest =
    { PackId = "pk"
      Domain = "d"
      PackVersion = 1
      Functions =
        [ { NewId = "curried"
            BaseId = "every-space"
            BaseSignatureVersion = version
            BoundNames = Set.ofList [ "i" ] } ] }

let private loadVersion (version: string) =
    ContentPack.load (packOf version) (registryOf [ entryOf "every-space" everySpaceSig ])

// ---- keyed journals ----

let private enc (s: string) = "\"" + s + "\""

/// A host's own config: the canonical spelling over another genesis, so a journal chained under it is told
/// apart from a canonical one at its first record.
let private hostConfig: StreamConfig =
    { StreamConfig.canonical with
        Genesis = "g762" }

let private netSig: Signature =
    { Name = "net"
      Holes =
        [ { hole "n" (IntRange(0, 9)) with
              Required = true } ]
      Effect =
        { Host = ReadsHost
          Determinism = Effect.network } }

/// A network capability whose id holds a tab, so its invocation key, which a keyed record quotes under its
/// config, is spelled differently under `legacyEscape` and `canonical`.
let private tabbedReg: CapabilityRegistry<unit> =
    CapabilityRegistry.register
        (Capability.create "net\tx" netSig Server (Returns.Value AnyString))
        CapabilityRegistry.empty
    |> function
        | Ok r -> r
        | Error e -> failwithf "register failed: %A" e

let private capabilityJournal
    (dispatch:
        CapabilityRegistry<unit>
            -> string
            -> (Capability -> unit -> Deferred<string>)
            -> KeyedCapture list
            -> CapturedDispatch<string, InvokeError>)
    : KeyedCapture list =
    let step n body (j: KeyedCapture list) = (dispatch tabbedReg n body j).Journal

    []
    |> step "1" (fun _ () -> Ready "ok")
    |> step "2" (fun _ () -> Failed "down")
    |> step "3" (fun _ () -> Pending)

let private rowsSchema = [ Field.create "a" IntType; Field.create "b" StringType ]

let private rowsQuery: Query =
    { Id = "rows"
      Params = []
      ResultSchema = rowsSchema
      Effect =
        { Host = ReadsHost
          Determinism = Effect.network }
      Source = Ref "rows"
      TimeoutMs = None
      PageSize = None
      Where = []
      OrderBy = [] }

let private rowsReg: QueryRegistry<unit> =
    QueryRegistry.register rowsQuery QueryRegistry.empty
    |> function
        | Ok r -> r
        | Error e -> failwithf "register failed: %A" e

let private page (token: string option) : QueryResult =
    { Rows =
        { Schema = rowsSchema
          Columns =
            [ Column.ofInts "a" (Vector.ofList [ 1 ]) AllValid
              Column.ofStrs "b" (Vector.ofList [ "x" ]) AllValid ] }
      PageNum = 0
      TotalRowCount = None
      NextPageToken = token }

/// The four captured query verbs under one config, each journalling a completion; the paged ones at `p1`.
let private queryForms
    (cfg: StreamConfig option)
    : (string * string option * (KeyedCapture list -> CapturedDispatch<QueryResult, QueryError>)) list =
    let h = OpStream.defaultHash
    let w = QueryCodec.encodeResult
    let ready = Ready(page None)

    match cfg with
    | None ->
        [ "dispatchCaptured", None, QueryRegistry.dispatchCaptured h w rowsReg () None "rows" [] (fun _ -> ready)
          "dispatchPageCaptured",
          Some "p1",
          QueryRegistry.dispatchPageCaptured h w rowsReg () None "rows" [] (Some "p1") (fun _ _ -> ready)
          "dispatchCapturedWith",
          None,
          QueryRegistry.dispatchCapturedWith h w rowsReg () None "rows" [] (fun _ _ -> Ok ready)
          "dispatchPageCapturedWith",
          Some "p1",
          QueryRegistry.dispatchPageCapturedWith h w rowsReg () None "rows" [] (Some "p1") (fun _ _ _ -> Ok ready) ]
    | Some c ->
        [ "dispatchCaptured", None, QueryRegistry.dispatchCapturedIn c h w rowsReg () None "rows" [] (fun _ -> ready)
          "dispatchPageCaptured",
          Some "p1",
          QueryRegistry.dispatchPageCapturedIn c h w rowsReg () None "rows" [] (Some "p1") (fun _ _ -> ready)
          "dispatchCapturedWith",
          None,
          QueryRegistry.dispatchCapturedWithIn c h w rowsReg () None "rows" [] (fun _ _ -> Ok ready)
          "dispatchPageCapturedWith",
          Some "p1",
          QueryRegistry.dispatchPageCapturedWithIn c h w rowsReg () None "rows" [] (Some "p1") (fun _ _ _ -> Ok ready) ]

/// A query capture left open by a pending resolver, then settled with `page`, under `cfg` (`None`: the entries
/// that name no config).
let private settledQuery (cfg: StreamConfig option) : KeyedCapture list =
    let h = OpStream.defaultHash
    let w = QueryCodec.encodeResult
    let admitted = QueryRegistry.tryFind "rows" rowsReg |> Option.get

    let pending =
        match cfg with
        | None -> QueryRegistry.dispatchCaptured h w rowsReg () None "rows" [] (fun _ -> Pending) []
        | Some c -> QueryRegistry.dispatchCapturedIn c h w rowsReg () None "rows" [] (fun _ -> Pending) []

    let settled =
        match cfg with
        | None -> QueryRegistry.settleCaptured h w admitted [] None pending.Ticket.Value (Ok(page None)) pending.Journal
        | Some c ->
            QueryRegistry.settleCapturedIn c h w admitted [] None pending.Ticket.Value (Ok(page None)) pending.Journal

    match settled with
    | Ok s -> s.Journal
    | Error e -> failwithf "settle refused: %A" e

let private hashesOf (j: KeyedCapture list) : string list = j |> List.map _.Hash

/// Each query form's journal hashes, and the settled capture's, at 645dd62b.
let private queryJournalPins: (string * string list) list =
    [ "dispatchCaptured", [ "60d92fac"; "0c9750ac" ]
      "dispatchPageCaptured", [ "834c21cd"; "fb74831c" ]
      "dispatchCapturedWith", [ "60d92fac"; "0c9750ac" ]
      "dispatchPageCapturedWith", [ "834c21cd"; "fb74831c" ]
      "settleCaptured", [ "60d92fac"; "0c9750ac" ] ]

/// The tabbed capability's journal hashes under `CapabilityRegistry.dispatchCaptured`, at 645dd62b.
let private capabilityJournalPin: string list =
    [ "bc2ce61a"; "811b9878"; "1fbab298"; "c6a06b53"; "791d22b2" ]

[<Tests>]
let tests =
    testList
        "HashedPathEncoding (Phase 762)"
        [ testList
              "the signature fingerprint"
              [ testCase "signatureFingerprint computes what the starting commit computed"
                <| fun _ ->
                    Expect.equal (ContentPack.signatureFingerprint everySpaceSig) everySpaceFingerprint "every space"
                    Expect.equal (ContentPack.signatureFingerprint plainSig) plainFingerprint "plain"

                testCase "signatureFingerprintIn hashes the tool schema rendered under the encoding it is named"
                <| fun _ ->
                    for p in EncodingProfile.all do
                        for sg in [ everySpaceSig; plainSig ] do
                            Expect.equal
                                (ContentPack.signatureFingerprintIn p sg)
                                (fingerprintUnder p sg)
                                (sg.Name + " / " + EncodingProfile.name p)

                    Expect.notEqual
                        (ContentPack.signatureFingerprintIn EncodingProfile.V1 everySpaceSig)
                        (ContentPack.signatureFingerprintIn EncodingProfile.V2 everySpaceSig)
                        "a tab in the schema is spelled apart"

                testCase "signatureFingerprint is the fingerprint under a literal v2"
                <| fun _ ->
                    for sg in [ everySpaceSig; plainSig ] do
                        Expect.equal
                            (ContentPack.signatureFingerprint sg)
                            (ContentPack.signatureFingerprintIn EncodingProfile.V2 sg)
                            sg.Name ]

          testList
              "a content pack records its fingerprint's encoding"
              [ testCase "pack records the bare v2 fingerprint, as at the starting commit, and packIn v2 is pack"
                <| fun _ ->
                    let e = entryOf "every-space" everySpaceSig
                    let pf = ContentPack.pack "curried" (Set.ofList [ "i" ]) e
                    Expect.equal pf.BaseSignatureVersion everySpaceFingerprint "pack"
                    Expect.equal (ContentPack.packIn EncodingProfile.V2 "curried" (Set.ofList [ "i" ]) e) pf "packIn v2"

                testCase "packIn v1 records the encoding's name before the v1 fingerprint"
                <| fun _ ->
                    let pf =
                        ContentPack.packIn
                            EncodingProfile.V1
                            "curried"
                            (Set.ofList [ "i" ])
                            (entryOf "every-space" everySpaceSig)

                    Expect.equal
                        pf.BaseSignatureVersion
                        ("v1:" + fingerprintUnder EncodingProfile.V1 everySpaceSig)
                        "v1"

                testCase "a pack naming v1 loads when its fingerprint is the base's under v1"
                <| fun _ ->
                    match loadVersion ("v1:" + fingerprintUnder EncodingProfile.V1 everySpaceSig) with
                    | Ok r -> Expect.isSome (FunctionRegistry.tryFind "curried" r) "the curried entry is registered"
                    | Error e -> failtestf "refused: %A" e

                testCase "a pack packIn v1 minted loads, over a schema with a control character and over one without"
                <| fun _ ->
                    for sg in [ everySpaceSig; plainSig ] do
                        let e = entryOf sg.Name sg

                        let bound =
                            if sg.Name = "plain" then
                                Set.ofList [ "h0" ]
                            else
                                Set.ofList [ "i" ]

                        let m =
                            { PackId = "pk"
                              Domain = "d"
                              PackVersion = 1
                              Functions = [ ContentPack.packIn EncodingProfile.V1 "curried" bound e ] }

                        Expect.isOk (ContentPack.load m (registryOf [ e ])) sg.Name

                testCase "a pack naming no encoding is read as a literal v2: the v1 fingerprint, unnamed, is refused"
                <| fun _ ->
                    let v1 = fingerprintUnder EncodingProfile.V1 everySpaceSig

                    match loadVersion v1 with
                    | Error(SignatureVersionMismatch("pk", "every-space", declared, actual)) ->
                        Expect.equal declared v1 "declared"
                        Expect.equal actual everySpaceFingerprint "actual: the bare v2 fingerprint"
                    | other -> failtestf "expected a mismatch, got %A" other

                testCase "a pack naming v2 loads, and the unnamed v2 fingerprint loads"
                <| fun _ ->
                    Expect.isOk (loadVersion ("v2:" + everySpaceFingerprint)) "named"
                    Expect.isOk (loadVersion everySpaceFingerprint) "unnamed"

                testCase "a named mismatch reports the live fingerprint under the same name"
                <| fun _ ->
                    match loadVersion "v1:00000000" with
                    | Error(SignatureVersionMismatch(_, _, "v1:00000000", actual)) ->
                        Expect.equal actual ("v1:" + fingerprintUnder EncodingProfile.V1 everySpaceSig) "actual"
                    | other -> failtestf "expected a mismatch, got %A" other

                testCase "a name no encoding has is read as no name, and refused as the starting commit refused it"
                <| fun _ ->
                    match loadVersion ("v9:" + everySpaceFingerprint) with
                    | Error(SignatureVersionMismatch(_, _, _, actual)) ->
                        Expect.equal actual everySpaceFingerprint "actual: the bare v2 fingerprint"
                    | other -> failtestf "expected a mismatch, got %A" other ]

          testList
              "a slot tree's spelling"
              [ testCase "every value space's invocation key and grant pre-image are the starting commit's"
                <| fun _ ->
                    for name, text in memberText do
                        let args = decoded (objectOf [ name, text ])
                        Expect.equal (Capability.invocationKey everySpace args) (lookup name keyPins) name

                    let all = decoded (objectOf memberText)
                    Expect.equal (Capability.invocationKey everySpace all) allKeyPin "every member"

                    Expect.equal
                        (Hash.fnv1a (Capability.invocationPreimage everySpace all))
                        allPreimagePin
                        "the grant's pre-image"

                testCase "decodeArgsJsonIn v2 reads what decodeArgs reads, member for member"
                <| fun _ ->
                    for name, text in memberText do
                        let t = objectOf [ name, text ]
                        Expect.equal (decodedIn EncodingProfile.V2 t) (decoded t) name

                    Expect.equal
                        (decodedIn EncodingProfile.V2 (objectOf memberText))
                        (decoded (objectOf memberText))
                        "all"

                testCase "decodeArgsIn reads text as decodeArgsJsonIn reads its parse"
                <| fun _ ->
                    for p in EncodingProfile.all do
                        let t = objectOf memberText

                        Expect.equal
                            (CapabilityCodec.decodeArgsIn p everySpace t)
                            (Ok(decodedIn p t))
                            (EncodingProfile.name p)

                testCase "under v1 only a tree holding a control character is spelled apart, as authored"
                <| fun _ ->
                    for name, text in memberText do
                        let t = objectOf [ name, text ]
                        let v1 = decodedIn EncodingProfile.V1 t

                        if name = "t" then
                            Expect.equal
                                v1
                                [ "t", """{"kind":"para","text":"a\nb","b":1,"a":2,"z":-0}""" ]
                                "the tree as authored, its line feed short"

                            Expect.notEqual
                                (Capability.invocationKey everySpace v1)
                                (lookup name keyPins)
                                "a key apart from v2's"
                        else
                            Expect.equal v1 (decoded t) name ]

          testList
              "the keyed journals take their config from the caller"
              [ testCase "the capability journal's hashes are the starting commit's"
                <| fun _ ->
                    let j =
                        capabilityJournal (fun r n body j ->
                            CapabilityRegistry.dispatchCaptured
                                OpStream.defaultHash
                                enc
                                r
                                ()
                                None
                                "net\tx"
                                [ "n", n ]
                                body
                                j)

                    let c = CapabilityRegistry.tryFind "net\tx" tabbedReg |> Option.get

                    let before =
                        j
                        |> FunctionTests.beforeIdentities825
                            [ for n in [ "1"; "2"; "3" ] -> Capability.invocationPreimage c [ "n", n ] ]

                    Expect.equal (hashesOf before) capabilityJournalPin "hashes, all but the identities"

                testCase "CapabilityRegistry.dispatchCapturedIn chains under the config it is handed"
                <| fun _ ->
                    let under cfg =
                        capabilityJournal (fun r n body j ->
                            CapabilityRegistry.dispatchCapturedIn
                                cfg
                                OpStream.defaultHash
                                enc
                                r
                                ()
                                None
                                "net\tx"
                                [ "n", n ]
                                body
                                j)

                    let unnamed =
                        capabilityJournal (fun r n body j ->
                            CapabilityRegistry.dispatchCaptured
                                OpStream.defaultHash
                                enc
                                r
                                ()
                                None
                                "net\tx"
                                [ "n", n ]
                                body
                                j)

                    Expect.equal (under StreamConfig.canonical) unnamed "canonical is the unnamed entry"

                    for name, cfg in
                        [ "canonical", StreamConfig.canonical
                          "legacyEscape", StreamConfig.legacyEscape
                          "host", hostConfig ] do
                        Expect.isTrue
                            (KeyedCapture.verifyKeyedCaptures cfg OpStream.defaultHash (under cfg))
                            (name + ": verifies under its own config")

                    Expect.notEqual (hashesOf (under StreamConfig.legacyEscape)) (hashesOf unnamed) "legacyEscape apart"

                    Expect.isFalse
                        (KeyedCapture.verifyKeyedCaptures
                            StreamConfig.canonical
                            OpStream.defaultHash
                            (under StreamConfig.legacyEscape))
                        "legacyEscape's journal does not verify under canonical"

                    Expect.equal (under hostConfig |> List.head).PrevHash "g762" "the host config's genesis"

                testCase "the query journals' hashes are the starting commit's"
                <| fun _ ->
                    let admitted = QueryRegistry.tryFind "rows" rowsReg |> Option.get

                    let hashesBefore token j =
                        j
                        |> FunctionTests.beforeIdentities825 [ Query.invocationPreimagePage admitted [] token ]
                        |> hashesOf

                    for name, token, run in queryForms None do
                        Expect.equal (hashesBefore token (run []).Journal) (lookup name queryJournalPins) name

                    Expect.equal
                        (hashesBefore None (settledQuery None))
                        (lookup "settleCaptured" queryJournalPins)
                        "settle"

                testCase "every captured query verb and settleCapturedIn chain under the config they are handed"
                <| fun _ ->
                    let unnamed = queryForms None

                    for name, _, run in queryForms (Some StreamConfig.canonical) do
                        let _, _, base' = unnamed |> List.find (fun (n, _, _) -> n = name)
                        Expect.equal (run []).Journal (base' []).Journal (name + ": canonical is the unnamed entry")

                    Expect.equal (settledQuery (Some StreamConfig.canonical)) (settledQuery None) "settle: canonical"

                    for name, _, run in queryForms (Some hostConfig) do
                        let j = (run []).Journal
                        Expect.equal (List.head j).PrevHash "g762" (name + ": the host config's genesis")

                        Expect.isTrue
                            (KeyedCapture.verifyKeyedCaptures hostConfig OpStream.defaultHash j)
                            (name + ": verifies under it")

                        Expect.isFalse
                            (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical OpStream.defaultHash j)
                            (name + ": and not under canonical")

                    let settled = settledQuery (Some hostConfig)
                    Expect.equal settled.Length 2 "settle: an attempt and its settlement"

                    Expect.isTrue
                        (KeyedCapture.verifyKeyedCaptures hostConfig OpStream.defaultHash settled)
                        "settle: verifies under the host config"

                    Expect.isFalse
                        (KeyedCapture.verifyKeyedCaptures StreamConfig.canonical OpStream.defaultHash settled)
                        "settle: and not under canonical" ] ]
