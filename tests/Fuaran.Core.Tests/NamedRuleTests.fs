/// D294 — every hashed path takes its byte rule from the caller.
///
/// STABILITY.md asks a change to rendered bytes to ship as a NEW `EncodingProfile` case with a route
/// across every path that hashes the moved bytes. That rule can be met only for a path whose call
/// site is handed its rule. A site that names the live one — `Json.render`, `JsonString.quote`,
/// `Actor.encode`, `StreamConfig.canonical`, or an alias of one — has no case to name, so it moves the
/// moment the live rule does, whatever its store declared. Eight sites did until D294. This family is
/// what turns red if one starts doing so again, in three parts:
///
///   1. THE SITE VECTORS. For one fixed input per site, holding the characters the two profiles spell
///      differently, the bytes or the hash the site writes under each named rule, pinned. The `v2`
///      column was MEASURED: a probe drove the tree this change was cut from (`e7d6a7d`), where each
///      site named the live rule, and these are its outputs, so the column is the claim that no hash
///      moved. The `v1` column is where a site that ignores its rule shows.
///   2. THE PLANTED GO-REDS, kept in the suite. Each site's twin that follows the live rule whatever
///      it is handed, which is what the site was, is refused by name; so is a twin whose bytes moved
///      under a name it kept. A vector family that cannot fail these two holds nothing.
///   3. THE CENSUS. Source-reading, as `Hash.Roster` is: every use of a live name under `src/`, the
///      conformance kit apart, sits inside a definition the roster below names, with the reason it
///      may. A new use inside a hashed path is not on the roster and fails by file and line.
///
/// The routes are held beside them: a keyed capture journal and an attributed stream cross between
/// two configs and come back, and the three records no rehash can carry (a descriptor's seal, a
/// party's signature, a pack's pin) are refused under a rule they were not made under.
module Fuaran.Core.Tests.NamedRuleTests

open System.IO
open System.Text.RegularExpressions
open Expecto
open Fuaran.Core

// ---------------------------------------------------------------------------
//  the two named rules, on every surface a site takes one through
// ---------------------------------------------------------------------------

/// One named byte rule as each layer spells it: the profile `Wire` renders under, the config the op
/// stream builds its pre-images under, and the rendering both name.
type private Rule =
    { Name: string
      Profile: EncodingProfile
      Config: StreamConfig
      Rendering: Rendering }

let private v1 =
    { Name = "v1"
      Profile = EncodingProfile.V1
      Config = StreamConfig.legacyEscape
      Rendering = Rendering.V1 }

let private v2 =
    { Name = "v2"
      Profile = EncodingProfile.V2
      Config = StreamConfig.canonical
      Rendering = Rendering.V2 }

/// The rule a site that takes none would follow: whichever one `EncodingProfile.current` names.
let private live =
    [ v1; v2 ] |> List.find (fun r -> r.Profile = EncodingProfile.current)

// ---------------------------------------------------------------------------
//  the fixed inputs
// ---------------------------------------------------------------------------

let private h = OpStream.defaultHash

/// An actor whose strings hold a line feed and a tab.
let private party = Agent("m\n", "1", "bot\t")

/// A signature whose schema holds a line feed (its name), a tab (a hole's address) and a carriage
/// return (an enum's case).
let private sg: Signature =
    { Name = "fn\nname"
      Holes =
        [ { Addr = "h\t0"
            Name = "h0"
            Kind = ValueHole(Enum [ "a\rb"; "c" ])
            Required = true } ]
      Effect = Effect.pureDeterministic }

/// `sg` as a registered base function, for a pack to pin.
let private baseEntry: FunctionEntry =
    FunctionRegistry.entry (Capability.create "base" sg BuildTime (Returns.Value(SlotTree(Some "doc"))))

let private claim: AttestationClaim =
    { StreamId = "s\n1"
      Head = { Seq = 2; PrevHash = "ab\tc" }
      Party = party
      Algorithm = "alg\r"
      SignedAt = 1767225600L
      KeyId = "k\n"
      Evidence = [ "c\t1", "pass\n" ] }

let private anchor: Anchor = { Seq = 1; PrevHash = "prev" }

/// A witness whose op encoding holds nothing either rule escapes, so what differs under two rules is
/// what the SITE spells, never the domain's encoder.
let private sw: StreamWitness<string, string list, string> =
    { Apply = fun op st -> Ok(st @ [ op ])
      Encode = fun op -> "\"" + op + "\""
      Decode = fun s -> Ok(s.Trim('"')) }

let private encState (ops: string list) =
    "[" + (ops |> List.map (fun o -> "\"" + o + "\"") |> String.concat ",") + "]"

let private streamOf (r: Rule) = OpStream.ofConfig r.Config h sw

/// A recording sink: signs `sig:<subject>` and accepts exactly that.
let private sink: IAttestationSink =
    { new IAttestationSink with
        member _.Sign head =
            Some
                { Head = head
                  KeyId = "k1"
                  Signature = "sig:" + head }

        member _.Verify attestation head = attestation.Signature = "sig:" + head }

/// A three-node line minted under `minted`'s stream, compacted at its middle node.
let private compacted (minted: Rule) : Dag.Compaction<string list, string> =
    let s = streamOf minted

    let built (r: Result<Dag.Written<string>, _>) =
        match r with
        | Ok w -> w.Id, w.Dag
        | Error e -> failtestf "the fixture DAG did not build: %A" e

    let g, d1 = Dag.append s party "g" "" Dag.empty |> built
    let a, d2 = Dag.append s party "a" g d1 |> built
    let _, d3 = Dag.append s party "b" a d2 |> built

    match Dag.compactAt h encState sw [] d3 a with
    | Ok c -> c
    | Error e -> failtestf "the fixture DAG did not compact: %A" e

/// A verdict of `firstBreakFrom`, as one word and the node it names.
let private verdictOf (b: Dag.CheckpointBreak option) : string =
    match b with
    | None -> "intact"
    | Some(Dag.CheckpointBreak.Node n) -> sprintf "%A at %s, expected %s" n.Reason n.NodeId n.Expected
    | Some other -> sprintf "%A" other

/// A capability with a tree hole and a document hole, and a model's argument object for it: the tree
/// holds the three characters and a float, in an authored order that is not the sorted one.
let private argsCap =
    Capability.create
        "fill"
        { Name = "fill"
          Holes =
            [ { Addr = "h-body"
                Name = "body"
                Kind = SlotHole(Some "para")
                Required = true }
              { Addr = "h-order"
                Name = "order"
                Kind = ValueHole(Document None)
                Required = false } ]
          Effect = Effect.pureDeterministic }
        Server
        Returns.Nothing

let private argsObject =
    JObj
        [ "body",
          JObj
              [ "kind", JStr "para"
                "text", JStr "line one\nline two\ttab\r"
                "n", JFloat 1.5
                "b", JInt 1
                "a", JInt 2 ]
          "order", JObj [ "b", JStr "x\ny"; "a", JArr [ JFloat 2.5 ] ] ]

let private readArgs (r: Rule) : (string * string) list =
    match CapabilityCodec.decodeArgsJson r.Rendering argsCap argsObject with
    | Ok args -> args
    | Error e -> failtestf "the fixture arguments did not read: %A" e

/// A network capability whose id, the prefix of its invocation key, holds a line feed.
let private netCap =
    Capability.create
        "net\nid"
        { Name = "net"
          Holes =
            [ { Addr = "n"
                Name = "n"
                Kind = ValueHole AnyString
                Required = true } ]
          Effect =
            { Effect.pureDeterministic with
                Determinism = Effect.network } }
        Server
        (Returns.Value AnyString)

let private netReg =
    match CapabilityRegistry.register netCap CapabilityRegistry.empty with
    | Ok reg -> reg
    | Error e -> failwithf "the fixture capability did not register: %A" e

/// Three captured dispatches of `netCap` under `cfg`: one answered, one refused with a reason holding
/// a line feed and a tab, one left pending.
let private capabilityJournal (cfg: StreamConfig) : KeyedCapture list =
    let dispatch n body journal =
        (CapabilityRegistry.dispatchCaptured
            cfg
            h
            (fun (s: string) -> "\"" + s + "\"")
            netReg
            ()
            None
            "net\nid"
            [ "n", n ]
            body
            journal)
            .Journal

    []
    |> dispatch "1" (fun _ () -> Ready "ok")
    |> dispatch "2" (fun _ () -> Failed "no\nroute\t")
    |> dispatch "3" (fun _ () -> Pending)

let private querySchema = [ Field.create "a" IntType ]

/// A network query whose id holds a line feed.
let private query: Query =
    { Id = "rows\nid"
      Params = []
      ResultSchema = querySchema
      Effect =
        { Host = ReadsHost
          Determinism = Effect.network }
      Source = Ref "rows"
      TimeoutMs = None
      PageSize = None
      Where = []
      OrderBy = [] }

let private queryReg =
    match QueryRegistry.register query QueryRegistry.empty with
    | Ok reg -> reg
    | Error e -> failwithf "the fixture query did not register: %A" e

let private page: QueryResult =
    { Rows =
        { Schema = querySchema
          Columns = [ Column.ofInts "a" (Vector.ofList [ 1; 2 ]) AllValid ] }
      PageNum = 0
      TotalRowCount = None
      NextPageToken = None }

/// A query dispatch answered at once, then a page left pending and settled later with a refusal.
let private queryJournal (cfg: StreamConfig) : KeyedCapture list =
    let w = QueryCodec.encodeResult

    let first =
        QueryRegistry.dispatchCaptured cfg h w queryReg () None query.Id [] (fun _ -> Ready page) []

    let pending =
        QueryRegistry.dispatchPageCaptured
            cfg
            h
            w
            queryReg
            ()
            None
            query.Id
            []
            (Some "p\t1")
            (fun _ _ -> Pending)
            first.Journal

    match
        QueryRegistry.settleCaptured
            cfg
            h
            w
            (QueryRegistry.tryFind query.Id queryReg |> Option.get)
            []
            (Some "p\t1")
            pending.Ticket.Value
            (Error(ResolveFault.Failed("down\nhard", [])))
            pending.Journal
    with
    | Ok s -> s.Journal
    | Error e -> failtestf "the fixture settlement was refused: %A" e

let private hashesOf (j: KeyedCapture list) : string =
    j |> List.map (fun c -> c.Hash) |> String.concat ","

let private attributed: Attributed<string> =
    { Actor = "a\n"
      Session = "s\t"
      Turn = Some 1
      At = "t\r"
      Op = "op" }

/// One record of an attributed stream, lifted and chained under `r`.
let private attributedRecords (r: Rule) : OpRecord<Attributed<string>> list =
    let s = OpStream.ofConfig r.Config h (Attributed.liftWitness r.Config sw)

    match OpStream.append s party attributed [] [] with
    | Ok(_, recs) -> recs
    | Error e -> failtestf "the fixture attributed op did not append: %A" e

// ---------------------------------------------------------------------------
//  1. the site vectors
// ---------------------------------------------------------------------------

/// One hashed path: what it writes for its fixed input under a rule, and the two pins.
type private Site =
    {
        /// The public verb, as a consumer calls it.
        Name: string
        /// The bytes or the hash the site writes under a rule.
        Under: Rule -> string
        /// Pinned under `v1`: `0.30.0`'s spelling. A site that ignores its rule does not write it.
        V1: string
        /// Pinned under `v2`, MEASURED from the tree before D294, where the site named the live rule.
        V2: string
    }

let private sites: Site list =
    [ { Name = "ContentPack.signatureFingerprint"
        Under = fun r -> ContentPack.signatureFingerprint r.Profile sg
        V1 = "13d21da6"
        V2 = "8cf5daeb" }
      { Name = "ContentPack.pack"
        Under = fun r -> (ContentPack.pack r.Profile "curried" Set.empty baseEntry).BaseSignatureVersion
        V1 = "13d21da6"
        V2 = "8cf5daeb" }
      { Name = "AttestationDescriptor.encode"
        Under = fun r -> AttestationDescriptor.encode r.Config claim
        V1 =
          """{"stream":"s\n1","head":{"seq":2,"prevHash":"ab\tc"},"party":{"kind":"agent","model":"m\n","version":"1","id":"bot\t"},"algorithm":"alg\r","signedAt":1767225600,"keyId":"k\n","evidence":[["c\t1","pass\n"]]}"""
        V2 =
          """{"stream":"s\u000a1","head":{"seq":2,"prevHash":"ab\u0009c"},"party":{"kind":"agent","model":"m\u000a","version":"1","id":"bot\u0009"},"algorithm":"alg\u000d","signedAt":1767225600,"keyId":"k\u000a","evidence":[["c\u00091","pass\u000a"]]}""" }
      { Name = "AttestationDescriptor.seal"
        Under = fun r -> (AttestationDescriptor.seal r.Config (streamOf r) anchor claim).Seal
        V1 = "fcef1e1e"
        V2 = "40c0efc3" }
      { Name = "AttestationDescriptor.seal (over a stream on the OTHER config)"
        // The claim's spelling is its own argument: before D294 a claim was spelled under the live
        // escape whatever config its stream was on, so this is what every earlier release sealed
        // over a `v1` stream, and it must stay reachable there.
        Under =
          fun r ->
              let other = if r.Name = "v1" then v2 else v1
              (AttestationDescriptor.seal r.Config (streamOf other) anchor claim).Seal
        V1 = "fcef1e1e"
        V2 = "40c0efc3" }
      { Name = "Attestation.attestationSubject"
        Under = fun r -> Attestation.attestationSubject r.Config h party "abc"
        V1 = "09b29f66"
        V2 = "b1282e14" }
      { Name = "Attestation.attestHeadAs"
        Under =
          fun r ->
              // an empty chain's head is the genesis, so the subject is the party's alone
              match Attestation.attestHeadAs sink r.Config r.Config h party ([]: OpRecord<string> list) with
              | Some a -> a.Head
              | None -> "unsigned"
        V1 = h "" """attest|{"kind":"agent","model":"m\n","version":"1","id":"bot\t"}"""
        V2 = h "" """attest|{"kind":"agent","model":"m\u000a","version":"1","id":"bot\u0009"}""" }
      { Name = "Attestation.attestHeadAs (the head read under the OTHER config)"
        // The party's spelling is its own argument, apart from the config the head is read under:
        // before D294 the party was spelled under the live escape whatever the chain's config was.
        Under =
          fun r ->
              let other = if r.Name = "v1" then v2 else v1

              match Attestation.attestHeadAs sink other.Config r.Config h party ([]: OpRecord<string> list) with
              | Some a -> a.Head
              | None -> "unsigned"
        V1 = h "" """attest|{"kind":"agent","model":"m\n","version":"1","id":"bot\t"}"""
        V2 = h "" """attest|{"kind":"agent","model":"m\u000a","version":"1","id":"bot\u0009"}""" }
      { Name = "Dag.attestHead"
        Under =
          fun r ->
              let c = compacted v2

              match Dag.attestHead sink r.Config h party c.Dag c.Checkpoint.Node with
              | Ok(Some a) -> a.Head
              | other -> sprintf "%A" other
        V1 = h "c36baf14" """attest|{"kind":"agent","model":"m\n","version":"1","id":"bot\t"}"""
        V2 = h "c36baf14" """attest|{"kind":"agent","model":"m\u000a","version":"1","id":"bot\u0009"}""" }
      { Name = "Dag.firstBreakFrom"
        Under =
          fun r ->
              [ v2; v1 ]
              |> List.map (fun minted ->
                  let c = compacted minted

                  sprintf
                      "minted under %s: %s"
                      minted.Name
                      (verdictOf (Dag.firstBreakFrom (streamOf r) encState c.Checkpoint c.Dag)))
              |> String.concat "; "
        V1 = "minted under v2: ContentIdMismatch at c36baf14, expected 74c6efde; minted under v1: intact"
        V2 = "minted under v2: intact; minted under v1: ContentIdMismatch at ce75a228, expected 36db6822" }
      { Name = "CapabilityCodec.decodeArgsJson (a tree argument)"
        Under = fun r -> readArgs r |> List.find (fun (n, _) -> n = "body") |> snd
        V1 = """{"kind":"para","text":"line one\nline two\ttab\r","n":1.5,"b":1,"a":2}"""
        V2 = """{"kind":"para","text":"line one\u000aline two\u0009tab\u000d","n":1.5,"b":1,"a":2}""" }
      { Name = "Capability.invocationKey (over a tree argument read from JSON)"
        Under = fun r -> Capability.invocationKey argsCap (readArgs r)
        V1 = "fill#eac7c664"
        V2 = "fill#3181ed0b" }
      { Name = "CapabilityRegistry.dispatchCaptured"
        Under = fun r -> hashesOf (capabilityJournal r.Config)
        V1 = "0df08d6b,28f2d9be,174ce583,1ba51b19,b042f8d7"
        V2 = "439a3a21,430a8744,73c4de12,41defd00,dcf91bf7" }
      { Name = "KeyedCapture.settleEffectKeyed (a refusal's reason)"
        Under =
          fun r ->
              capabilityJournal r.Config
              |> List.find (fun c -> c.Phase = CapturePhase.Refused)
              |> _.Value
        V1 = "\"no\\nroute\\t\""
        V2 = "\"no\\u000aroute\\u0009\"" }
      { Name = "QueryRegistry.dispatchCaptured / dispatchPageCaptured / settleCaptured"
        Under = fun r -> hashesOf (queryJournal r.Config)
        V1 = "d9fd15e7,b84685e5,fe0add5a,f04589f4"
        V2 = "2c1e78c1,4b9e9f22,af217a4e,7506a8e3" }
      { Name = "Attributed.encodeEnvelope"
        Under = fun r -> Attributed.encodeEnvelope r.Config sw.Encode attributed
        V1 = """{"actor":"a\n","session":"s\t","turn":1,"at":"t\r","op":"op"}"""
        V2 = """{"actor":"a\u000a","session":"s\u0009","turn":1,"at":"t\u000d","op":"op"}""" }
      { Name = "Attributed.liftWitness (the lifted stream's chain hash)"
        Under = fun r -> attributedRecords r |> List.map (fun x -> x.Hash) |> String.concat ","
        V1 = "7401fee8"
        V2 = "847d67c7" } ]

/// Why a site fails its vector, or `[]`. Three checks: each column is the pinned bytes, and the two
/// pins differ, since a site whose columns agree shows nothing about which rule it read.
let private faultsOf (s: Site) : string list =
    [ if s.V1 = s.V2 then
          sprintf "%s: the two pins agree, so the vector cannot tell which rule the site read" s.Name
      for r, pinned in [ v1, s.V1; v2, s.V2 ] do
          let got = s.Under r

          if got <> pinned then
              sprintf "%s under %s: wrote %s, pinned %s" s.Name r.Name got pinned ]

/// The site as it was before D294: it follows the live rule, whatever rule it is handed.
let private followingLive (s: Site) : Site =
    { s with Under = fun _ -> s.Under live }

/// The site with its bytes moved under a name it kept: what it writes under the live rule's name is
/// what the other rule writes. The edit to an existing case's bytes that STABILITY.md forbids.
let private movedUnderItsName (s: Site) : Site =
    let other = if live.Name = v1.Name then v2 else v1

    { s with
        Under = fun r -> if r.Name = live.Name then s.Under other else s.Under r }

// ---------------------------------------------------------------------------
//  3. the census
// ---------------------------------------------------------------------------

/// The live names and their aliases: each writes under the spine's CURRENT byte rule and takes no
/// rule in its signature. `Json.render` is `Json.renderWith EncodingProfile.current`; `JsonString.quote`
/// and `escape` are the current escape, `Jsonl.quote` / `jstr` and `Json.escape` their aliases;
/// `Actor.encode` and `StreamConfig.canonical` are built on it, and `OpStream.canonical` on that.
let private liveName =
    Regex(
        @"\b(Json\.(?:render|encode|tryRender|tryEncode|escape|escapeInto)|JsonString\.(?:quote|escape|escapeInto)|Jsonl\.(?:quote|jstr)|jstr|Actor\.encode|StreamConfig\.canonical|OpStream\.canonical|EncodingProfile\.current)\b",
        RegexOptions.Compiled
    )

/// Why a definition under `src/` may name a live rule.
type private Standing =
    /// It IS a live name, or the alias of one: the definition a caller names when it chooses the
    /// current rule itself.
    | Defines
    /// It is a NAMED case's own body. `V2` is the current rule held to its bytes by its pinned column
    /// rather than by a second copy (DECISIONS.md D120); a later rule gives it a body of its own.
    | NamedCase
    /// It writes text nothing in Core hashes: a JSONL line, a refusal's sentence, a schema or a
    /// catalogue a reader takes in either spelling.
    | Unhashed
    /// The name is asked for and never applied (DECISIONS.md D294).
    | Inert

/// THE ROSTER: every definition under `src/`, the kit apart, that names a live rule, the name, and
/// why it may. A hashed path is on it nowhere. One row per definition and name; the reason is the
/// claim a reviewer checks when a row is added.
let private roster: (string * string * Standing * string) list =
    [ // ---- the definitions of the live names ----
      "Actor.encode", "JsonString.quote", Defines, "the live actor pre-image, by definition"
      "StreamConfig.canonical", "JsonString.quote", Defines, "the live config, by definition"
      "OpStream.canonical", "StreamConfig.canonical", Defines, "the live stream, by definition"
      "Jsonl.jstr", "JsonString.quote", Defines, "the line writers' alias of the live escape"
      "Jsonl.quote", "JsonString.quote", Defines, "the same alias, public"
      "Json.escape", "JsonString.escape", Defines, "Wire's alias of the live escape"
      "Json.escapeInto", "JsonString.escapeInto", Defines, "the same, into a builder"
      // ---- a named case's own body ----
      "Json.writeRendering",
      "JsonString.escapeInto",
      NamedCase,
      "StringEscape.AllControlsHex's body, pinned by EncodingProfileVectors' V2, CrossHost and Declared columns"
      "Json.escapeWith", "JsonString.escape", NamedCase, "EncodingProfile.V2's arm, pinned by the same vectors"
      // ---- writers of text nothing in Core hashes ----
      "Jsonl.linked", "jstr", Unhashed, "the prevHash and hash members of a JSONL line"
      "Jsonl.recordLine", "StreamConfig.canonical", Unhashed, "a JSONL record line; the reader takes either spelling"
      "Jsonl.tryWrite", "Actor.encode", Unhashed, "the member a checked line write inspects"
      "Jsonl.tryWrite", "jstr", Unhashed, "the same"
      "Jsonl.renderPath", "JsonString.quote", Unhashed, "a fault's path, for a reader"
      "EffectCapture.captureLine", "Jsonl.quote", Unhashed, "a capture's JSONL line"
      "EffectCapture.tryToJsonl", "Jsonl.jstr", Unhashed, "the members a checked line write inspects"
      "KeyedCapture.lineOf", "Jsonl.quote", Unhashed, "a keyed capture's JSONL line"
      "KeyedCapture.tryToJsonl", "Jsonl.jstr", Unhashed, "the members a checked line write inspects"
      "Snapshots.tryToJsonl", "Jsonl.jstr", Unhashed, "the members a checked line write inspects"
      "Dag.nodeLine", "Jsonl.quote", Unhashed, "a DAG node's JSONL line"
      "Dag.nodeLine", "Actor.encode", Unhashed, "the same line"
      "Dag.tryToJsonl", "Jsonl.quote", Unhashed, "the members a checked line write inspects"
      "Dag.tryToJsonl", "Actor.encode", Unhashed, "the same"
      "AiSurface.catalogueJson", "Json.render", Unhashed, "the catalogue a model reads"
      "JsonSchema.jsonSchema", "Json.render", Unhashed, "an emitted JSON Schema file"
      "Gen.contractArgumentSchemas", "Json.render", Unhashed, "an emitted contract schema file"
      "Corpus.fuzzRoundTrip", "Json.render", Unhashed, "a corpus law's own round trip"
      "Corpus.refusalLaws", "Json.render", Unhashed, "a corpus law's own mutation text"
      "JDoc.tryWrite", "Json.escapeInto", Unhashed, "a document's text, written back for a reader"
      "JDoc.tryWrite", "Json.escape", Unhashed, "a refusal's sentence"
      "JDoc.toJVal", "Json.escape", Unhashed, "a refusal's sentence"
      "Versioning.Capability.tryRender", "Json.escape", Unhashed, "a refusal's sentence"
      "Versioning.Capability.tryParse", "Json.escape", Unhashed, "a refusal's sentence"
      "DecodePath.render", "Json.escape", Unhashed, "a decode error's path, for a reader"
      // ---- asked for and never applied ----
      "Dag.verifyCheckpoint",
      "StreamConfig.canonical",
      Inert,
      "the record shape of an EMPTY tail: no record, so the config spells nothing" ]

/// Every use of a live name in code (comments apart) under `src/`, the kit apart: the enclosing
/// definition, the name, and where.
let private usesIn (files: (string * string[]) list) : (string * string * string) list =
    files
    |> List.filter (fun (f, _) -> not ((HashRosterTests.relOf f).StartsWith "src/Fuaran.Core.Conformance/"))
    |> List.collect (fun (f, lines) ->
        lines
        |> Array.mapi (fun i l -> i, l)
        |> Array.toList
        |> List.collect (fun (i, l) ->
            let code = l.Split("//")[0]

            [ for m in liveName.Matches code do
                  // `jstr` is the one unqualified name the scan reads, so the line that defines it
                  // matches at its own head: that match is the definition, not a use.
                  let defined =
                      m.Value = "jstr"
                      && Regex.IsMatch(code, @"^\s*let\s+(?:internal\s+|private\s+|inline\s+)*jstr\b")

                  if not defined then
                      let where = sprintf "%s:%d" (HashRosterTests.relOf f) (i + 1)

                      HashRosterTests.enclosingDefinition lines i
                      |> Option.defaultValue (sprintf "<no enclosing definition at %s>" where),
                      m.Value,
                      where ]))

/// The uses the roster does not carry, one line each.
let private unrostered (uses: (string * string * string) list) : string list =
    let listed = roster |> List.map (fun (d, n, _, _) -> d, n) |> Set.ofList

    uses
    |> List.filter (fun (d, n, _) -> not (Set.contains (d, n) listed))
    |> List.map (fun (d, n, where) -> sprintf "  %s names %s (%s)" d n where)
    |> List.distinct

// ---------------------------------------------------------------------------
//  the tests
// ---------------------------------------------------------------------------

[<Tests>]
let tests =
    testList
        "NamedRule"
        [ // ---- 1. the site vectors ----
          testCase "every hashed site writes its pinned bytes under each named rule, and the two differ"
          <| fun _ ->
              Expect.isGreaterThanOrEqual sites.Length 17 "the table holds every site D294 names"

              let faults = sites |> List.collect faultsOf

              Expect.isEmpty
                  faults
                  (sprintf
                      "a hashed path wrote other bytes than its vector pins. Under v2 that is a hash that MOVED; under v1 it is a site that did not read the rule it was handed:\n%s"
                      (String.concat "\n" faults))

          testCase "the live rule is v2, so the v2 column is what every site wrote before it took a rule"
          <| fun _ ->
              Expect.equal live.Name "v2" "EncodingProfile.current"

              // the day `current` moves this fails, and the fix is NOT to re-pin: `v2` keeps its column,
              // the new rule gets a column of its own, and `live` is found among three.
              for s in sites do
                  Expect.equal (s.Under live) s.V2 (s.Name + " under the live rule")

          // ---- 2. the planted go-reds ----
          testCase "go-red: a site that follows the live rule, whatever rule it is handed, is refused by name"
          <| fun _ ->
              for s in sites do
                  let faults = faultsOf (followingLive s)

                  Expect.isNonEmpty faults (s.Name + ": a twin that ignores its rule passed its vector")

                  Expect.isTrue
                      (faults |> List.forall (fun f -> f.StartsWith(s.Name + " under v1")))
                      (sprintf "%s: the refusal names the site and the rule it did not read, got %A" s.Name faults)

          testCase "go-red: a site whose bytes moved under a name it kept is refused by name"
          <| fun _ ->
              for s in sites do
                  let faults = faultsOf (movedUnderItsName s)

                  Expect.isTrue
                      (faults |> List.exists (fun f -> f.StartsWith(s.Name + " under " + live.Name)))
                      (sprintf "%s: a twin whose %s bytes moved passed its vector, got %A" s.Name live.Name faults)

          testCase "go-red: a vector whose two pins agree is refused, since it shows nothing"
          <| fun _ ->
              let s = sites.Head

              Expect.isTrue
                  (faultsOf { s with V1 = s.V2 }
                   |> List.exists (fun f -> f.Contains "the two pins agree"))
                  "a vector that cannot tell the rules apart was accepted"

          // ---- the routes ----
          testCase "a keyed capture journal rehashes between two configs, record for record, and comes back"
          <| fun _ ->
              for journalOf, what in [ capabilityJournal, "capability"; queryJournal, "query" ] do
                  let under2 = journalOf v2.Config
                  let under1 = journalOf v1.Config

                  Expect.isTrue
                      (KeyedCapture.verifyKeyedCaptures v2.Config h under2)
                      (what + ": verifies where written")

                  Expect.isFalse (KeyedCapture.verifyKeyedCaptures v1.Config h under2) (what + ": not under the other")

                  match KeyedCapture.rehashKeyedCaptures v2.Config v1.Config h under2 with
                  | Error b -> failtestf "%s: the rehash refused a journal that verifies: %A" what b
                  | Ok migrated ->
                      Expect.isTrue
                          (KeyedCapture.verifyKeyedCaptures v1.Config h migrated)
                          (what + ": the result verifies under the target")

                      Expect.equal
                          (migrated
                           |> List.map (fun c -> c.Key, c.Occurrence, c.Determinism, c.Phase, c.Value))
                          (under2
                           |> List.map (fun c -> c.Key, c.Occurrence, c.Determinism, c.Phase, c.Value))
                          (what + ": every field but the link is carried")

                      // The chain a journal WRITTEN under the target has, wherever the two hold the same
                      // values: every record up to the first refusal, whose reason each config spells
                      // its own way and a rehash carries as it was journalled.
                      let agree =
                          List.zip migrated under1 |> List.takeWhile (fun (m, w) -> m.Value = w.Value)

                      Expect.isGreaterThanOrEqual
                          agree.Length
                          3
                          (what + ": the fixture holds records before its refusal")

                      for m, w in agree do
                          Expect.equal
                              m.Hash
                              w.Hash
                              (sprintf "%s: record %d is the one written under the target" what m.Seq)

                      Expect.equal
                          (KeyedCapture.rehashKeyedCaptures v1.Config v2.Config h migrated)
                          (Ok under2)
                          (what + ": the rehash back is the source")

                  match KeyedCapture.rehashKeyedCaptures v1.Config v2.Config h under2 with
                  | Error b ->
                      Expect.equal b.Index 0 (what + ": the first record")
                      Expect.equal b.Reason ChainBreakReason.HashMismatch (what + ": named as a hash mismatch")
                  | Ok _ -> failtestf "%s: a journal named under the wrong config was re-blessed" what

          testCase "an attributed stream rehashes between two streams lifted under their own configs"
          <| fun _ ->
              let streamUnder (r: Rule) =
                  OpStream.ofConfig r.Config h (Attributed.liftWitness r.Config sw)

              let under2 = attributedRecords v2

              Expect.isFalse
                  (OpStream.verifyChain (streamUnder v1) under2)
                  "the envelope is spelled by its stream's config"

              match OpStream.rehash (streamUnder v2) (streamUnder v1) under2 with
              | Error b -> failtestf "refused: %A" b
              | Ok migrated ->
                  Expect.equal migrated (attributedRecords v1) "the stream as it is written under the target"
                  Expect.equal (OpStream.rehash (streamUnder v1) (streamUnder v2) migrated) (Ok under2) "and back"

          // ---- what no rehash carries ----
          testCase "a descriptor has no route: sealed over one stream's records, it is refused over another's"
          <| fun _ ->
              let recs =
                  [ "x"; "y" ]
                  |> List.fold (fun acc op -> OpStream.appendChainOnly (streamOf v2) party op acc) []

              let genesis = Anchor.genesis v2.Config

              let over (r: Rule) (records: OpRecord<string> list) =
                  { claim with
                      Head = ChainShape.tip (ChainShape.records r.Config sw.Encode) genesis records }

              let d = AttestationDescriptor.seal v2.Config (streamOf v2) genesis (over v2 recs)

              Expect.isNone
                  (AttestationDescriptor.firstFault v2.Config (streamOf v2) d recs)
                  "describes its segment where sealed"

              match AttestationDescriptor.firstFault v1.Config (streamOf v2) d recs with
              | Some(DescriptorFault.Broken(SnapshotBreak.SnapshotHash _)) -> ()
              | other -> failtestf "a claim read under another spelling was not refused at its seal: %A" other

              match OpStream.rehash (streamOf v2) (streamOf v1) recs with
              | Error b -> failtestf "refused: %A" b
              | Ok migrated ->
                  // over the re-minted records the old descriptor is refused under either spelling of its
                  // claim: its seal under the new one, its head under the one it was sealed with
                  match AttestationDescriptor.firstFault v1.Config (streamOf v1) d migrated with
                  | Some(DescriptorFault.Broken(SnapshotBreak.SnapshotHash _)) -> ()
                  | other -> failtestf "the old seal was not refused under the new spelling: %A" other

                  match AttestationDescriptor.firstFault v2.Config (streamOf v1) d migrated with
                  | Some(DescriptorFault.HeadMismatch _) -> ()
                  | other -> failtestf "the old head was not refused over the new records: %A" other

                  // the route there is: seal again, at the new head, and sign again
                  let again =
                      AttestationDescriptor.seal v1.Config (streamOf v1) genesis (over v1 migrated)

                  Expect.isNone
                      (AttestationDescriptor.firstFault v1.Config (streamOf v1) again migrated)
                      "sealed again, it describes"

                  Expect.notEqual again.Seal d.Seal "and it is another seal, so another signature"

          testCase "a seal or a signature an earlier release made over a chain on a legacy config still verifies"
          <| fun _ ->
              // Before D294 the claim and the party were spelled under the live escape (`v2`) whatever
              // config the chain was on. Such a record is reachable because the spelling is an argument
              // of its own: the chain's config beside it, `v2` for the spelling.
              let legacy = streamOf v1

              let recs =
                  [ "x"; "y" ]
                  |> List.fold (fun acc op -> OpStream.appendChainOnly legacy party op acc) []

              let genesis = Anchor.genesis v1.Config

              let asSealedBefore =
                  { claim with
                      Head = ChainShape.tip (ChainShape.records v1.Config sw.Encode) genesis recs }

              let d = AttestationDescriptor.seal v2.Config legacy genesis asSealedBefore

              Expect.equal
                  d.Seal
                  (h
                      ""
                      ("{\"attestation\":1,\"seq\":0,\"claim\":"
                       + AttestationDescriptor.encode v2.Config asSealedBefore
                       + "}"))
                  "the seal an earlier release computed: the claim under the live escape, the stream's hash"

              Expect.isNone
                  (AttestationDescriptor.firstFault v2.Config legacy d recs)
                  "it describes the legacy chain's segment"

              let att =
                  { (Attestation.ofDescriptor sink d |> Option.get) with
                      KeyId = asSealedBefore.KeyId }

              Expect.equal
                  (Attestation.verifyDescriptor sink v2.Config legacy att d recs)
                  (Ok())
                  "and its attestation verifies"

              Expect.isSome
                  (AttestationDescriptor.firstFault v1.Config legacy d recs)
                  "read off the stream's own config, the same descriptor would have been refused"

              let signed =
                  Attestation.attestHeadAs sink v1.Config v2.Config h party recs |> Option.get

              Expect.equal
                  signed.Head
                  (h (OpStream.head v1.Config recs) ("attest|" + StreamConfig.spellActor v2.Config party))
                  "the subject an earlier release signed: the legacy chain's head, the party under the live escape"

              Expect.isTrue (Attestation.verifyAttestationAs sink v1.Config v2.Config h party signed recs) "it verifies"

              Expect.isFalse
                  (Attestation.verifyAttestationAs sink v1.Config v1.Config h party signed recs)
                  "spelled by the chain's own config, the same signature would have been refused"

          testCase "a party's signature has no route: made under one config, it is refused under another"
          <| fun _ ->
              let recs = OpStream.appendChainOnly (streamOf v2) (Human "w") "x" []

              let att =
                  Attestation.attestHeadAs sink v2.Config v2.Config h party recs |> Option.get

              Expect.isTrue
                  (Attestation.verifyAttestationAs sink v2.Config v2.Config h party att recs)
                  "verifies where made"

              Expect.isFalse
                  (Attestation.verifyAttestationAs sink v2.Config v1.Config h party att recs)
                  "the same head under another spelling of the party is another subject"

              let c = compacted v1

              match Dag.attestHead sink v1.Config h party c.Dag c.Checkpoint.Node with
              | Ok(Some a) ->
                  Expect.isTrue
                      (Dag.verifyAttestation sink v1.Config h party a c.Dag c.Checkpoint.Node)
                      "the DAG's, where made"

                  Expect.isFalse
                      (Dag.verifyAttestation sink v2.Config h party a c.Dag c.Checkpoint.Node)
                      "and not elsewhere"
              | other -> failtestf "expected an attestation, got %A" other

          testCase "a pack's pin has no rehash and needs none: it loads under the profile it names, on either"
          <| fun _ ->
              let entry = baseEntry

              let reg =
                  FunctionRegistry.register entry FunctionRegistry.empty
                  |> Result.defaultWith (fun e -> failtestf "base register failed: %A" e)

              for r in [ v1; v2 ] do
                  let pin = ContentPack.pack r.Profile ("curried-" + r.Name) Set.empty entry

                  let manifest (pf: PackedFunction) =
                      { PackId = "p"
                        Domain = "d"
                        PackVersion = 1
                        Functions = [ pf ] }

                  Expect.equal pin.BaseSignatureProfile r.Profile "the pin names its profile"
                  Expect.isOk (ContentPack.load (manifest pin) reg) (r.Name + ": loads under the profile it names")

                  let other = if r.Name = "v1" then v2 else v1

                  match
                      ContentPack.load
                          (manifest
                              { pin with
                                  BaseSignatureProfile = other.Profile })
                          reg
                  with
                  | Error(SignatureVersionMismatch _) -> ()
                  | res -> failtestf "%s: a pin read under another profile was not refused: %A" r.Name res

          testCase "a compacted DAG verifies under the stream it was minted under, and only there"
          <| fun _ ->
              // The defect D294 closes, as a case of its own: before it, `verifyDagFrom` took no config
              // and recomputed every id under the live actor spelling, so a store minted under `v1`
              // verified whole (`verifyDag`) and failed compacted.
              for minted in [ v1; v2 ] do
                  let c = compacted minted
                  let other = if minted.Name = "v1" then v2 else v1

                  Expect.isTrue
                      (Dag.verifyDagFrom (streamOf minted) encState c.Checkpoint c.Dag)
                      (minted.Name + ": its own stream")

                  Expect.isFalse
                      (Dag.verifyDagFrom (streamOf other) encState c.Checkpoint c.Dag)
                      (minted.Name + ": another's")

          // ---- 3. the census ----
          testCase "no definition under src/ names a live rule unless the roster says why it may"
          <| fun _ ->
              let missing = unrostered (usesIn (HashRosterTests.sourceFiles ()))

              Expect.isEmpty
                  missing
                  (sprintf
                      "these definitions name the LIVE byte rule and are not on the roster (NamedRuleTests.fs). If the text is hashed, take the rule from the caller instead (a StreamConfig, an EncodingProfile or a Rendering) and add the site to the vectors above; only a writer of text nothing hashes joins the roster, with its reason:\n%s"
                      (String.concat "\n" missing))

          testCase "every roster row is found in the tree, so the roster cannot shelter a use that has gone"
          <| fun _ ->
              let found =
                  usesIn (HashRosterTests.sourceFiles ())
                  |> List.map (fun (d, n, _) -> d, n)
                  |> Set.ofList

              let stale =
                  roster
                  |> List.filter (fun (d, n, _, _) -> not (Set.contains (d, n) found))
                  |> List.map (fun (d, n, _, _) -> sprintf "  %s names %s" d n)

              Expect.isEmpty
                  stale
                  (sprintf
                      "the roster carries rows no definition under src/ matches any more:\n%s"
                      (String.concat "\n" stale))

              Expect.equal
                  (roster |> List.map (fun (d, n, _, _) -> d, n) |> List.distinct |> List.length)
                  roster.Length
                  "a roster names each definition and name once"

          testCase "no hashed site of the vectors is on the roster"
          <| fun _ ->
              // The verbs D294 moved off the live rule. One of them back on the roster would be the
              // census agreeing to what the vectors refuse.
              let moved =
                  [ "ContentPack.signatureFingerprint"
                    "ContentPack.pack"
                    "ContentPack.load"
                    "AttestationDescriptor.encode"
                    "AttestationDescriptor.preimage"
                    "AttestationDescriptor.seal"
                    "Attestation.attestationSubject"
                    "Dag.nodeHashAs"
                    "Dag.nodeId"
                    "Dag.firstBreak"
                    "Dag.firstBreakFrom"
                    "Dag.attestHead"
                    "Dag.verifyAttestation"
                    "KeyedRegistry.dispatchCaptured"
                    "Seam.dispatchCaptured"
                    "CapabilityRegistry.dispatchCaptured"
                    "QueryRegistry.settleCaptured"
                    "KeyedCapture.settlementOf"
                    "KeyedCapture.keyedPayload"
                    "EffectCapture.capturePayload"
                    "Function.argumentForm"
                    "Function.readArgument"
                    "Attributed.encodeEnvelope" ]
                  |> Set.ofList

              Expect.isEmpty
                  (roster |> List.filter (fun (d, _, _, _) -> Set.contains d moved))
                  "a hashed path is on the roster"

          testCase "go-red: a hashed site naming a live rule, in a new definition, is reported by name and line"
          <| fun _ ->
              // the shape `Dag.firstBreakFrom` had: a private twin fixing `Actor.encode`
              let planted =
                  [| "namespace Fuaran.Core"
                     ""
                     "module Dag ="
                     ""
                     "    let private nodeHash (hashFn: HashFn) (actor: Actor) (opJson: string) : string ="
                     "        // Actor.encode in a comment is not a use"
                     "        hashFn \"\" (Actor.encode actor + \"|\" + opJson)"
                     ""
                     "    let subject (hashFn: HashFn) (party: Actor) (head: string) : string ="
                     "        hashFn head (\"attest|\" + StreamConfig.spellActor StreamConfig.canonical party)"
                     ""
                     "    let named (cfg: StreamConfig) (party: Actor) : string = StreamConfig.spellActor cfg party" |]

              let file =
                  Path.Combine(Snapshots.repoFile "src", "Fuaran.Core.OpStream.Dag", "Planted.fs")

              Expect.equal
                  (unrostered (usesIn [ file, planted ]))
                  [ "  Dag.nodeHash names Actor.encode (src/Fuaran.Core.OpStream.Dag/Planted.fs:7)"
                    "  Dag.subject names StreamConfig.canonical (src/Fuaran.Core.OpStream.Dag/Planted.fs:10)" ]
                  "the two live uses, each by its definition, name and line; the comment and the caller-named site are not"

          testCase "go-red: a use inside the conformance kit is not read, and a definition of a live name is not a use"
          <| fun _ ->
              let kit =
                  Path.Combine(Snapshots.repoFile "src", "Fuaran.Core.Conformance", "Planted.fs")

              Expect.isEmpty
                  (usesIn [ kit, [| "module K ="; ""; "    let f (a: Actor) = Actor.encode a" |] ])
                  "the kit certifies the live names and may call them"

              let defining =
                  Path.Combine(Snapshots.repoFile "src", "Fuaran.Core.Wire", "Planted.fs")

              Expect.equal
                  (usesIn
                      [ defining,
                        [| "module Jsonl ="
                           ""
                           "    let internal jstr (s: string) : string = JsonString.quote s" |] ]
                   |> List.map (fun (d, n, _) -> d, n))
                  [ "Jsonl.jstr", "JsonString.quote" ]
                  "the line that defines `jstr` uses the live escape, once, and does not use itself" ]
