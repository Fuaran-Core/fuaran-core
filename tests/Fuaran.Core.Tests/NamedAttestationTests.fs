module Fuaran.Core.Tests.NamedAttestationTests

open Expecto
open Fuaran.Core

// ---------------------------------------------------------------------------
//  Phase 765 — an attestation names the encoding and the chain hash it was made under (DECISIONS.md
//  D326). Three things are held here: that every record made before the phase verifies through the verb
//  its reader calls today; that nothing is minted under `fnv1a-32`; and what the named readers accept and
//  refuse, for a chain, a party, a descriptor and a DAG node. `NamedAttestationVectorTests` reads the
//  published vectors.
// ---------------------------------------------------------------------------

let private w: StreamWitness<string, string list, string> =
    { Apply = fun op st -> Ok(op :: st)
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

/// The party every chain here opens and closes with: its line feed is what the two encodings spell apart.
let private party = Human "al\nice"

let private v1, v2 = EncodingProfile.V1, EncodingProfile.V2
let private sha, fnv = ChainHash.Sha256, ChainHash.Fnv1a32

let private streamOf (encoding: EncodingProfile) (hashFn: HashFn) =
    OpStream.ofConfig (StreamConfig.ofProfile encoding) hashFn w

let private ok (r: Result<'T, 'E>) : 'T =
    match r with
    | Ok x -> x
    | Error e -> failtestf "unexpected refusal: %A" e

/// Three records, `last` the third op.
let private chainOf (encoding: EncodingProfile) (hashFn: HashFn) (last: string) : OpRecord<string> list =
    ([], [ party, "one"; Human "bob", "two"; party, last ])
    ||> List.fold (fun records (actor, op) ->
        OpStream.append (streamOf encoding hashFn) actor op [] records |> ok |> snd)

/// Two nodes, and the second's id.
let private dagOf (encoding: EncodingProfile) (hashFn: HashFn) =
    let first = Dag.append (streamOf encoding hashFn) party "one" "" Dag.empty |> ok

    let second =
        Dag.append (streamOf encoding hashFn) (Human "bob") "two" first.Id first.Dag
        |> ok

    second.Dag, second.Id

/// The first node's id: the node whose actor the two encodings spell apart.
let private firstOf (dag: Dag.T<string>) : string =
    dag.Nodes |> Map.pick (fun id n -> if n.Parents = [] then Some id else None)

let private signedAs (head: string) : Attestation =
    { Head = head
      KeyId = "k"
      Signature = "signed:" + head }

/// A record made before the phase: no names.
let private unnamed (attestation: Attestation) : NamedAttestation =
    { Attestation = attestation
      Encoding = None
      ChainHash = None }

let private claimAt (anchor: Anchor) (encoding: EncodingProfile) (records: OpRecord<string> list) : AttestationClaim =
    { StreamId = "s"
      Head = ChainShape.tip (ChainShape.records (StreamConfig.ofProfile encoding) w.Encode) anchor records
      Party = party
      Algorithm = "alg"
      SignedAt = 7L
      KeyId = "k"
      Evidence = [ "c", "pass" ] }

let private genesis = Anchor.genesis StreamConfig.canonical

let private record (seq: int) (id: string) (op: string) (prev: string) (hash: string) =
    sprintf
        """{"seq":%d,"actor":{"kind":"human","id":"%s"},"op":"%s","prevHash":"%s","hash":"%s"}"""
        seq
        id
        op
        prev
        hash

/// What the release before the phase wrote, per encoding and hash: the chain's three hashes, then what it
/// signed for the party, the descriptor's seal, the DAG's node and what it signed for the party over it.
let private before =
    [ v1, OpStream.defaultHash, [ "958e3ed4"; "fe0bb043"; "57b674f6" ], "be5b20ed", "c50ebf5f", "22d8dcb1", "7dc93450"
      v2, OpStream.defaultHash, [ "f05952be"; "bde733f6"; "51b5b2a8" ], "cac90d3a", "afc49156", "3d02a728", "b5460439"
      v1,
      OpStream.sha256Hash,
      [ "0c5366aae0b51902ec4872897637221f42bdf6d2d43088900f56df676dd89ef0"
        "1cb37c47a67b96ea623101f8f9f5acf412ce80b0fd4140184c4756a8b76c2e6a"
        "2fdc42dd8d1c62a27b4e2ba037b28be9ff069fdae46424dceafb0929e6f4e805" ],
      "b54b2505b4533be659e47a305a723362733a6cf26966f593336a2520cc336b0d",
      "b6d0208c30cf2e972528295815d283d073d1136e6766e33c069736ea85dfb386",
      "d0bb11f9981528c999ce0bbace0ae0e94fbdc12ec2ae2ed4e9cbcbac24f9c866",
      "3e83907daae8e1770950b385b5df241462b023eef3f6d6012aae55a6c7212957"
      v2,
      OpStream.sha256Hash,
      [ "6cf6f133ea753a4867a247ab0dd609e5209c7e6d3cf77b99df2f5e616d314be5"
        "d905b9d24efb8c3d85cd17e8a186a535c6e0e6d117044b0f3d3b525e6c02d5df"
        "cd0f8e95dc303d7629e7348eefdad87826451fd036deb32591eb409ef7c7ee88" ],
      "ccde367a0e76d12b3cb4f88e4f56085689c132dc86e86cf59814178381e3169f",
      "00bcd53818904757753664f36beed655d0dfe4f1f06974359ae2813985138683",
      "037ed97d6b69f7fe2edb4f9c7f3e90a1b7220b9e2857078774c46bc456868446",
      "a4545dd4e7750c8f050856bf3640dbf3dc165192d43ff8c27ab983f8efda96dc" ]

[<Tests>]
let tests =
    testList
        "Phase 765 - the named attestation"
        [ testCase "every attestation written before verifies through the verb its reader calls today"
          <| fun _ ->
              for encoding, hashFn, hashes, forParty, seal, nodeId, forNode in before do
                  let s = streamOf encoding hashFn
                  let cfg = s.Config
                  let what = sprintf "%s, %s" (EncodingProfile.name encoding) hashes.Head

                  let records =
                      [ record 0 "al\\u000aice" "one" "" hashes[0]
                        record 1 "bob" "two" hashes[0] hashes[1]
                        record 2 "al\\u000aice" "three" hashes[1] hashes[2] ]
                      |> String.concat "\n"
                      |> Jsonl.readVerified s
                      |> ok

                  Expect.isTrue
                      (Attestation.verifyAttestation sink cfg (signedAs hashes[2]) records)
                      (what + ": the head")

                  Expect.isTrue
                      (Attestation.verifyAttestationAs sink cfg hashFn party (signedAs forParty) records)
                      (what + ": the party's")

                  let descriptor =
                      { Anchor = genesis
                        State = claimAt genesis encoding records
                        Mode = SnapshotMode.Strict
                        Seal = seal }

                  Expect.equal
                      (Attestation.verifyDescriptor sink s (signedAs seal) descriptor records)
                      (Ok())
                      (what + ": the descriptor's")

                  let dag, head = dagOf encoding hashFn
                  Expect.equal head nodeId (what + ": the node")

                  Expect.isTrue
                      (Dag.verifyAttestation sink hashFn party (signedAs forNode) dag head)
                      (what + ": the node's")

          testCase "the closed names, and the functions they name"
          <| fun _ ->
              Expect.equal (ChainHash.all |> List.map ChainHash.name) [ "fnv1a-32"; "sha256" ] "the spellings"

              for hash in ChainHash.all do
                  Expect.equal (ChainHash.tryParse (ChainHash.name hash)) (Some hash) "a name reads back"

              for other in [ ""; "SHA256"; "sha-256"; "Sha256"; "fnv1a"; "fnv1a-32 " ] do
                  Expect.isNone (ChainHash.tryParse other) other

              // Bytes the two functions have always given.
              Expect.equal (OpStream.defaultHash "" "payload") (Hash.fnv1a "|payload") "the default's join"
              Expect.equal (OpStream.sha256Hash "p" "q") (Hash.sha256Hex "p|q") "sha256's join"
              Expect.equal (ChainHash.hashFn fnv "p" "q") (OpStream.defaultHash "p" "q") "fnv1a-32 is the default"
              Expect.equal (ChainHash.hashFn sha "p" "q") (OpStream.sha256Hash "p" "q") "sha256 is sha256Hash"

          testCase "nothing is minted under fnv1a-32: not a head, not a party's, not a node's, not a seal"
          <| fun _ ->
              let refusal = AttestRefusal.LegacyChainHash "fnv1a-32"
              let records = chainOf v2 OpStream.defaultHash "three"
              let dag, node = dagOf v2 OpStream.defaultHash

              Expect.equal (Attestation.attestHead sink v2 fnv w.Encode records) (Error refusal) "attestHead"
              Expect.equal (Attestation.attestHeadAs sink v2 fnv w.Encode party records) (Error refusal) "attestHeadAs"

              Expect.equal
                  (Dag.attestHead sink v2 fnv w.Encode party dag node)
                  (Error(Dag.DagAttestFault.Refused refusal))
                  "Dag.attestHead"

              Expect.equal
                  (AttestationDescriptor.seal v2 fnv genesis (claimAt genesis v2 records))
                  (Error refusal)
                  "AttestationDescriptor.seal"

              // and a descriptor sealed under it before the phase is not signed now
              let d = AttestationDescriptor.seal v2 sha genesis (claimAt genesis v2 records) |> ok
              Expect.equal (Attestation.ofDescriptor sink v2 fnv d) (Error refusal) "ofDescriptor"

          testCase "what is signed recomputes under the names given, so a host's own HashFn has none"
          <| fun _ ->
              let hostsOwn: HashFn = fun prev payload -> Hash.sha256Hex (prev + payload)
              let refusal = AttestRefusal.NotUnderNames("v2", "sha256")

              for what, encoding, hashFn in
                  [ "a host's own hash", v2, hostsOwn
                    "the default hash", v2, OpStream.defaultHash
                    "the other encoding", v1, OpStream.sha256Hash ] do
                  let records = chainOf encoding hashFn "three"
                  Expect.equal (Attestation.attestHead sink v2 sha w.Encode records) (Error refusal) what
                  Expect.equal (Attestation.attestHeadAs sink v2 sha w.Encode party records) (Error refusal) what
                  let dag, _ = dagOf encoding hashFn
                  let first = firstOf dag

                  Expect.equal
                      (Dag.attestHead sink v2 sha w.Encode party dag first)
                      (Error(Dag.DagAttestFault.Refused refusal))
                      what

              let d =
                  AttestationDescriptor.seal
                      v1
                      sha
                      genesis
                      (claimAt genesis v1 (chainOf v1 OpStream.sha256Hash "three"))
                  |> ok

              Expect.equal (Attestation.ofDescriptor sink v2 sha d) (Error refusal) "a seal under the other encoding"

          testCase "a mint records its two names, and the sink that signs nothing issues nothing"
          <| fun _ ->
              for encoding in EncodingProfile.all do
                  let records = chainOf encoding OpStream.sha256Hash "three"
                  let cfg = StreamConfig.ofProfile encoding
                  let dag, node = dagOf encoding OpStream.sha256Hash

                  let named subject =
                      Some
                          { Attestation = signedAs subject
                            Encoding = Some(EncodingProfile.name encoding)
                            ChainHash = Some "sha256" }

                  let subjectOf = Attestation.attestationSubjectIn cfg OpStream.sha256Hash party

                  Expect.equal
                      (Attestation.attestHead sink encoding sha w.Encode records)
                      (Ok(named (OpStream.head cfg records)))
                      "the head"

                  Expect.equal
                      (Attestation.attestHeadAs sink encoding sha w.Encode party records)
                      (Ok(named (subjectOf (OpStream.head cfg records))))
                      "the party's subject, spelled as the encoding named spells it"

                  Expect.equal
                      (Dag.attestHead sink encoding sha w.Encode party dag node)
                      (Ok(named (subjectOf node)))
                      "the node's"

                  Expect.equal
                      (Attestation.attestHead Attestation.noAttestation encoding sha w.Encode records)
                      (Ok None)
                      "the no-op sink"

          testCase "a party's record is that party's, and only the legacy reader accepts one with no hash name"
          <| fun _ ->
              let records = chainOf v1 OpStream.sha256Hash "three"

              let named =
                  Attestation.attestHeadAs sink v1 sha w.Encode party records |> ok |> Option.get

              Expect.equal (Attestation.verifyNamedAs sink w.Encode party named records) (Ok()) "as minted"

              match Attestation.verifyNamedAs sink w.Encode (Human "bob") named records with
              | Error(NamedAttestationFault.NotThisSubject _) -> ()
              | other -> failtestf "another party: %A" other

              // the pinned v2 record under the default hash
              let _, _, hashes, forParty, _, _, _ = before[1]
              let old = chainOf v2 OpStream.defaultHash "three"
              Expect.equal (OpStream.head StreamConfig.canonical old) hashes[2] "the pinned chain"
              let made = unnamed (signedAs forParty)

              Expect.equal
                  (Attestation.verifyNamedAs sink w.Encode party made old)
                  (Error(NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "refused by name"

              Expect.equal
                  (Attestation.verifyNamedAsAcceptingLegacyHash sink w.Encode party made old)
                  (Ok())
                  "and read by the verb that says so"

          testCase "an absent encoding is v2 itself, and an absent hash fnv1a-32, whatever the current profile is"
          <| fun _ ->
              let made = unnamed (signedAs "head")
              Expect.equal (Attestation.namesOfAcceptingLegacyHash made) (Ok(v2, fnv)) "both absent"

              Expect.equal
                  (Attestation.namesOf made)
                  (Error(NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "and refused by the plain reader"

              Expect.equal
                  (Attestation.namesOf { made with ChainHash = Some "sha256" })
                  (Ok(v2, sha))
                  "the encoding alone absent"

          testCase "a named node is read by its names, and the refusals are the chain's"
          <| fun _ ->
              let dag, node = dagOf v1 OpStream.sha256Hash
              let first = firstOf dag
              let named = Dag.attestHead sink v1 sha w.Encode party dag first |> ok |> Option.get

              let verify n =
                  Dag.verifyNamed sink w.Encode party n dag first

              let refused f =
                  Error(Dag.DagNamedAttestationFault.Attestation f)

              Expect.equal (verify named) (Ok()) "as minted"

              Expect.equal
                  (verify { named with Encoding = Some "v2" })
                  (refused (NamedAttestationFault.NotUnderNames("v2", "sha256")))
                  "renamed v2"

              Expect.equal
                  (verify { named with Encoding = None })
                  (refused (NamedAttestationFault.NotUnderNames("v2", "sha256")))
                  "no encoding reads as v2"

              Expect.equal
                  (verify { named with Encoding = Some "v3" })
                  (refused (NamedAttestationFault.UnknownEncoding "v3"))
                  "an unknown encoding"

              Expect.equal
                  (verify { named with ChainHash = Some "blake3" })
                  (refused (NamedAttestationFault.UnknownChainHash "blake3"))
                  "an unknown hash"

              Expect.equal
                  (verify { named with ChainHash = None })
                  (refused (NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "no hash reads as fnv1a-32"

              Expect.equal
                  (Dag.verifyNamed sink w.Encode party named dag "zz")
                  (Error(Dag.DagNamedAttestationFault.UnknownNode "zz"))
                  "an unknown node"

              match Dag.verifyNamed sink w.Encode party named dag node with
              | Error(Dag.DagNamedAttestationFault.Attestation(NamedAttestationFault.NotThisSubject _)) -> ()
              | other -> failtestf "another node: %A" other

              Expect.equal
                  (verify
                      { named with
                          Attestation =
                              { named.Attestation with
                                  Signature = "unsigned" } })
                  (refused NamedAttestationFault.SignatureRefused)
                  "a bad signature"

              // a node attested before the phase, under the default hash: the encoding it reads as is v2
              let old, oldHead = dagOf v2 OpStream.defaultHash

              let made =
                  unnamed (signedAs (Attestation.attestationSubject OpStream.defaultHash party oldHead))

              Expect.equal
                  (Dag.verifyNamed sink w.Encode party made old oldHead)
                  (refused (NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "refused by name"

              Expect.equal
                  (Dag.verifyNamedAcceptingLegacyHash sink w.Encode party made old oldHead)
                  (Ok())
                  "and read by the verb that says so"

          testCase "a named descriptor is read by its names, and the refusals are the descriptor's"
          <| fun _ ->
              let records = chainOf v1 OpStream.sha256Hash "three"
              let d = AttestationDescriptor.seal v1 sha genesis (claimAt genesis v1 records) |> ok
              let named = Attestation.ofDescriptor sink v1 sha d |> ok |> Option.get

              let verify n =
                  Attestation.verifyNamedDescriptor sink w.Encode n d records

              Expect.equal (verify named) (Ok()) "as minted"

              match verify { named with Encoding = Some "v2" } with
              | Error(NamedAttestationFault.Descriptor(AttestationFault.Descriptor(DescriptorFault.Broken _))) -> ()
              | other -> failtestf "renamed v2: %A" other

              Expect.equal
                  (verify { named with Encoding = Some "v3" })
                  (Error(NamedAttestationFault.UnknownEncoding "v3"))
                  "an unknown encoding"

              Expect.equal
                  (verify { named with ChainHash = None })
                  (Error(NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "no hash reads as fnv1a-32"

              // one sealed and signed before the phase, under the default hash
              let _, _, hashes, _, seal, _, _ = before[1]
              let old = chainOf v2 OpStream.defaultHash "three"
              Expect.equal (OpStream.head StreamConfig.canonical old) hashes[2] "the pinned chain"

              let oldSeal =
                  { Anchor = genesis
                    State = claimAt genesis v2 old
                    Mode = SnapshotMode.Strict
                    Seal = seal }

              let made = unnamed (signedAs seal)

              Expect.equal
                  (Attestation.verifyNamedDescriptor sink w.Encode made oldSeal old)
                  (Error(NamedAttestationFault.LegacyChainHash "fnv1a-32"))
                  "refused by name"

              Expect.equal
                  (Attestation.verifyNamedDescriptorAcceptingLegacyHash sink w.Encode made oldSeal old)
                  (Ok())
                  "and read by the verb that says so"

          testCase "a legacy record relabelled sha256 is refused, though its signature is good"
          <| fun _ ->
              let records = chainOf v2 OpStream.defaultHash "three"
              let made = unnamed (signedAs (OpStream.head StreamConfig.canonical records))

              Expect.equal
                  (Attestation.verifyNamedAcceptingLegacyHash sink w.Encode made records)
                  (Ok())
                  "the record is good under its own hash"

              Expect.equal
                  (Attestation.verifyNamed sink w.Encode { made with ChainHash = Some "sha256" } records)
                  (Error(NamedAttestationFault.NotUnderNames("v2", "sha256")))
                  "the names are recomputed, not believed"

          testCase "a reader from before the phase ignores the names: a v1 party's subject is one it refuses"
          <| fun _ ->
              // The older reader is `verifyAttestation` / `verifyAttestationAs`, whose behaviour did not move.
              let records = chainOf v1 OpStream.sha256Hash "three"
              let cfg = StreamConfig.legacyEscape

              let head =
                  (Attestation.attestHead sink v1 sha w.Encode records |> ok |> Option.get).Attestation

              Expect.isTrue (Attestation.verifyAttestation sink cfg head records) "a bare head reads as it did"

              let older who =
                  let made =
                      Attestation.attestHeadAs sink v1 sha w.Encode who records |> ok |> Option.get

                  Attestation.verifyAttestationAs sink cfg OpStream.sha256Hash who made.Attestation records

              Expect.isFalse (older party) "a party holding a line feed is recomputed as v2 and refused"
              Expect.isTrue (older (Human "alice")) "one the encodings spell alike is accepted" ]
