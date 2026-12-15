module Fuaran.Core.Tests.IdlCanonicalFormEmissionTests

// ============================================================================
//  Phase 723 (DECISIONS.md D190, D288) — the TypeScript codec applies a member's
//  aliases, an enum case's aliases and every presence condition. A vocabulary
//  declaring none of them must see nothing: each fixture vocabulary of the
//  suite's library that declares none emits, from the TypeScript module entry,
//  its derived entry with the collecting decoders, and with the vocabulary
//  constants, the bytes it emitted before the phase (`dc5aa1b0`, measured on a
//  build of that commit), held here as SHA-256. Since the F* model carries them
//  too (D290), each also emits the F* model and proof script it emitted before
//  that change (`2efa084a`, measured on a build of that commit). Phase 745 (D305)
//  moved what every vocabulary reaching a presence-keyed union's synthesised
//  member emits, so the four layout fixtures holding one are pinned at that
//  phase's emission; the flat twins hold none and keep their pins. The mini
//  fixture was re-pinned at the 0.49.0 corpus pin, where it gained the node's
//  `style` member, on builds of the same two commits.
// ============================================================================

open Expecto
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

let private sha256 (s: string) : string =
    System.Text.Encoding.UTF8.GetBytes s
    |> System.Security.Cryptography.SHA256.HashData
    |> System.Convert.ToHexString
    |> fun h -> h.ToLowerInvariant()

/// Each fixture vocabulary's three emissions before Phase 723: the module, the module with the
/// collecting decoders, and the module with the vocabulary constants.
let private before: (string * (string * string * string)) list =
    [ "mini",
      ("0a459c666a3f244a81dd6546d1e1597e77bafb4695d3c5a412c080014a0118d7",
       "34beb1254827088a5409692e594ce101b0be73b1ae14001d0875095d54c5e377",
       "bf146ce1d604336ad28a4812ff9a8466fd77680d2912078d10f1bb0e50ee500f")
      "document",
      ("236a673348048c700c444a998582d01f6c1362ee8c3946b3445558f279df5fe2",
       "1c5f6764e346dee36ad1b9499055d1e3da38de3ef2f0e388cd454a4656328c29",
       "b4746942ddaf386d4218fe816564f0f486b678a25bce603c585564a6fd6668da")
      "score",
      ("ea0a60ee6a8c7f4a8a485573be71d981fe1500ad627bc91afdc750c2901c46d2",
       "eb40507897578a77688849bdc3727d6f2ed03119063d604c8b059c0bc0b81563",
       "14a6f29ad549814e931f013db3f7dc4eb751f248e9dfd010e55e8b8f7e2f9092")
      "reference",
      ("2e3f1315141b8e551f6d25a68587269f71a4ba7bbb47deb920f46c096d03d770",
       "1e4c5649814ee5d0ed25068980aa34915f7ab54c36f74439223f81bd4729004c",
       "ead8863e59fe7ce205881bbd9d6097d106f85b7b14c6cfd97103073473b9f190")
      "reference, value coverage",
      ("323ac416b9f7d2f7787badf87c042454f07f6dd2c061912ce406d98c4afcb512",
       "9a32a65f62ae67e54970c7efdf6335c1030b7f1ed2a3c930edf8a6ba6b912420",
       "501848ae5cc2f5e21507cedc81b8a9ef89afe0d45ef18ad1b2e86b8814c05c75")
      "reference, unsorted coverage",
      ("323ac416b9f7d2f7787badf87c042454f07f6dd2c061912ce406d98c4afcb512",
       "9a32a65f62ae67e54970c7efdf6335c1030b7f1ed2a3c930edf8a6ba6b912420",
       "501848ae5cc2f5e21507cedc81b8a9ef89afe0d45ef18ad1b2e86b8814c05c75")
      "contracts",
      ("a33d7e0a07de165d69663da0cf24f955ea14910615ac81dfe3e208c6347933f6",
       "2158a50f4c8896c404f3f711a811b2a47d26e5473e5da5389b81886747f3800e",
       "dbf11542d504f08a792cd056dfb0db02757f9ee703b5af7e6a30557d661b05d9")
      "derive",
      ("647523a32c35f07d3ac87fe5a3899964ae05290e9f924c2bc8e90aa62d859bbd",
       "ab8e71e26f2b4577205d0f907890dc7ef1c3fe82c2a21fc97750ad779149c1c1",
       "083b86d524cab25677b772b6c8d52902968e49dd184f3466bc18076e77059fc2")
      "identity",
      ("51bf6ccc6ace36f522fe1e6969298e167011b93f1c5e83e71f6134c311fa070f",
       "d3f5914afcec927b8164d4745569e38d524998b790400204b2c1174396eb0ee5",
       "38d57ce981388623423fc98a0996fa5189bb2a90da301b49338b7c5b1cbcfd35")
      "layout",
      ("c2dd35ea01674f2c3eef43a2d9818e46fe9473315315f67cff12b10080309f74",
       "6cdbbda20a72ffe0b02913de7f752918a082fe8cf4e521ca7af86c992087a0b8",
       "664c58216f2aafeac2db7a8415e78ebeddca71f45509e2e014f9a5342513f644")
      "layout, flat twin",
      ("5feb26f1b16736e13ed66a7c6d2cde60214c3598d10c0a6a32061a44020eb821",
       "ee444ad114a080b6fa4e67850478be42d2647324103453eb3682e4fd21127fe6",
       "a463e46645b02eb52fbde36d85c1297085786cdf3091b8f3d2e0a69ecba8380d")
      "layout, declared order",
      ("07d2f6274c0bf0f022c9e401db9d0b6a3e454e03a5be87a584220fe6a03a656c",
       "9f2b689a6bb7a57404ad88869fada788fa5075c2f7204ba57b4b3ec01a720fd5",
       "528854ab11fe3969df0f158a326f2c0f59f5873b437e57096b7582fb8cc18be7")
      "layout, flat twin in declared order",
      ("b54e0a7163ce2b77fedaf4923ab0ca12b5e7cad899d22ed5143845a7cba0db08",
       "70dad910fdba5bed9429fcd42664d9394a6c2b57ed9278d0bf091eb7fb640a89",
       "4433437dab499ee20ded09aa586152dcce4a10ea10db4338a6540eaf9c6a512b")
      "layout holders",
      ("ec6f193cf7a5de2ff1b16753402d2712915eed51648684ab93ce68a971cf97b9",
       "8adbcb131f7322a2fd3cfc0d5fa4f90c3c8a68596cf29db032ef3ef11dbc27ba",
       "ea7e516cf77edac62f45fc79bd478a519cd617326ab60b8bc4807b25d213bdd1")
      "layout derived",
      ("e176b9a2942ee56596fb3ba690ea60e8e7fb578db2ce599e6de98c3bb9434211",
       "2a956ee567632ffbbf902f3a9740436baed46a96ea1232ddcb476ba18120ff69",
       "1ad135400443d1a1d783247033ec2d41f1994f6f814d70df05de8914eef0afd7")
      "omit when empty, plain",
      ("aac71ec44d6d24e35df113027f64774b0d9f81759611598e53d7f28f7ce0ed74",
       "b6f58a81c3d0928669a3330749ff62e54ca946e7b3cce2fbe2fe1ebf72f24d5d",
       "cf17b26d8f654890eeecf1220a5c2a2c58b44df55ae4db29467ea4910c26dcaa")
      "refusal corners",
      ("938af31e05aafd338a322da4795b6190028bb3c6ad0943e4eff36dabc672eedb",
       "bb9c9e7be68651ca894b6787b461425840ebd6150d7a05b5a57f3437fcc5b99e",
       "f4e8934a4bc58e53d75de0ec35422ec03679f7a58b4c62c8bda9d4a6540d0e17")
      "spec decoders",
      ("e1613bb6607316cc0472f37bfcffac611455122994d91eff7271b12127ce4647",
       "d4e4c8e4a0cac95ccfb2191bd602682cd51dd7c47a58a41e4b4b87c368443bcb",
       "c8ba39a7ccf20a3e42e3ea697a035fd31bd5312ed65bed4039b777a2b8c51607")
      "wider defaults",
      ("a42f1ca26aa08dd6ddd192da5cfd18c4f40bc231349ebf6a74dfdc69ab16c34b",
       "7fd900e0b5c1c23805561ef592ecac07bacd9e8c348d5cff7e6c2fbeb2eb68d6",
       "26b024050796e1333a08688c26aaa619eb72e1e3a6113d3d173767affdfe6c1b")
      "classify base",
      ("48d6128ea230394985bb9d63fa72d20cee246cb2a984bac3a01de122b8da838b",
       "289c159d0b62c629b1962065a4e33b20283f183983362be744b10a74043930dd",
       "a1f1641023000cc1ed773cf2c847bc1b18f9903361400f532b2f8482261a010b")
      "parameterised records",
      ("33698f013b35b52af142d0be6569f68b2a6a03c82a7655e1c1cf9f5f177d2c3f",
       "962a666d3979ba8c9859ab149313a9feaf7f994829847f222cb710ff8fa84589",
       "ef9cca7bb07ae7c2269283aa39686cbce59c29018cac75150214c518bf023e4d") ]

/// Each fixture vocabulary's F* model and proof script before the F* model carried the declarations
/// (D290), over the kinds it models (every kind, when it models none); `refused <sha>` is the SHA-256 of
/// the refusal's description.
let private fstarBefore: (string * (string * string)) list =
    [ "mini",
      ("3db14e1138a8ad98f605d486b28236ba6c0d514365db4070cd93ce59c099a752",
       "585dc12c0dde0e4aeb6bc9ec4f92972e12659f9c66a617a038c2ae72c9f51ee5")
      "document",
      ("7814ae8190e4d7e2fe9a7e2da8cb9ddabf1b888e4e4f9a5acbea9e61e2517cf0",
       "afa513d1b0b5429a3972e4bf28c386914d2ef08f55464f1094684de9eba0bf66")
      "score",
      ("565ed8800ed244fb3e3e78834c5138ba40abfbf53f175565efbaa132c8a29689",
       "4b7de08247039057c3877021753b708b67261332af5ea2d973bdea5ad1f98dc3")
      "reference",
      ("7e301c1ce5067b914fe5135e7438c329873f6f7c659f738943899a3d40e260d9",
       "1209f080efdcb75cba82a3227d3f0e0ece16ccc8f7c94ecb65f9b00dc3b9f057")
      "reference, value coverage",
      ("5023f9bb2c36ba1da4ab581a93cccdc06a4c52640d651a195361989a8dfddaeb",
       "8bdc5cf7cbeef42acd98a51734bf37caabb3acd81b3038b14582784dbd54c73f")
      "reference, unsorted coverage",
      ("5023f9bb2c36ba1da4ab581a93cccdc06a4c52640d651a195361989a8dfddaeb",
       "8bdc5cf7cbeef42acd98a51734bf37caabb3acd81b3038b14582784dbd54c73f")
      "contracts",
      ("d797d90f46b878cf6388cbbe7922de7aa3b516a20fb4b9a5453a6b6eac86e5fe",
       "86aacd244d935e4cd2c415bb912d37b82a45982bfde446e7fce7261866587004")
      "derive",
      ("f7a171fdf6516557de80a195a4ef1395fef5f119ef9c4eb336ea0a6b355e9351",
       "94d2d2bea0dbf448e726bd049e04b67fea4c9aeffc0515819f56ccb1ca6be525")
      "identity",
      ("7ac6406f25fe13e23fcef824ba230c4c79b7458ed61912de15394e20429e0a27",
       "refused 9e9b542c9390f3fa98811aa17d075f7ad933f4599d94637b2a3ecc399307e6f2")
      "layout",
      ("8c29ca3d3b709a88bc292a7fcbbd9ac928b54eb1c1ea442b37b1766b8f065dcb",
       "400ff0a226997f5920344b34a187067d62faf0d057d2c051b66084bb114d35e7")
      "layout, flat twin",
      ("49d0040126504597ea2eaea7605491899018cb0b9c80c27aa7291c0d1c0b549c",
       "1369fc985c3422934e4b6fe845655cdefed5338eb20021b72cc8759d0138b87c")
      "layout, declared order",
      ("e955fb134dbb2e81cffab6505f64d4c159f4314ca4debeec5594fc5b55b2497a",
       "6dedde317e70a4ce399ce572e243cfdfb054ced6a07288d2d588d5e40ffe5899")
      "layout, flat twin in declared order",
      ("be0159106e158e206236fcb15f8cb22dac6af4539c4a23e134a89c66f9150666",
       "b64adc9b7d462693062a3e8a4ed1a9f20ce689658e99bcdfb0f196dc0598da8b")
      "layout holders",
      ("6221c920930ad209bd8c680dcf45645e17bc92366ca8e52481f0e992b0b9f240",
       "fed9bea80d2f5c93813a9a6b87b3aaf6f3f119b964ccdb7add74eb798299664a")
      "layout derived",
      ("ad95656667c324106dae959389f04727b972641f3372b253b89c0b1f5f2df755",
       "04d84b89cdaf6386610f694d2adb9e18731dfec8f5c264c650338aaa114179a3")
      "omit when empty, plain",
      ("20810ba9217431de53375b3cde3e1d1c537e87e5187cf18ec50550c322a6e807",
       "57704e3e97fb0a309261b21b5b4d4e27ec43c9d4630b17a88d7345ac0425673e")
      "refusal corners",
      ("f59b724cff9e5fc3e2d6db9f3224dc767f4e03e461cca0f4d84bbba59b9612da",
       "ad0d2b859e40e1e65095a46d635b0b4ba911dc64768e1b9ba31f50e1735e8ec8")
      "spec decoders",
      ("7bede3af4f41d5407e866c7582a0ef488017e8a4ffd854a19aa3e15be7d19db6",
       "cb4888c9d93ad30eae827fe63525014724e4a39addc715334189bc6e1eea06d0")
      "wider defaults",
      ("ea84b45047260480e74e59fbae08ac9147b62a2fb48c107557a0d8982c40042a",
       "21cc6be03c4e4430b6803df3badc6636ea40f869b4ab33f36ba12f56eb4b5604")
      "classify base",
      ("efec85729f738c6cab00693707957fc05ebae4d73282a581393dbebbf3a14d14",
       "6ebb7f2ab3a79d40bbea0c0ff5a173c06b2ce13655b758297316fc474cf97302")
      "parameterised records",
      ("268791bc6a59febbfaae339b58745a3cea0e9276832e755a24f091da0989700d",
       "8430915d72fed9c351da1821729cc782b50654908294613e45cbc10b2538edee") ]

/// Whether a vocabulary declares an alias, an enum case's alias or a presence condition.
let private declares (idl: Idl) : bool =
    let fields =
        (idl.Kinds |> List.collect _.Fields)
        @ (idl.Ops |> List.collect _.Fields)
        @ (idl.Records |> List.collect _.Fields)
        @ (idl.Unions |> List.collect (fun u -> u.Cases |> List.collect _.Fields))
        @ idl.NodeFields

    (fields
     |> List.exists (fun f -> not (List.isEmpty f.Aliases) || f.Presence.IsSome))
    || (idl.Enums
        |> List.exists (fun e -> e.Aliases |> List.exists (fun (_, a) -> not (List.isEmpty a))))

let private emitted (r: Result<string, CodegenError>) : string =
    match r with
    | Ok s -> sha256 s
    | Error e -> failtestf "refused: %s" (CodegenError.describe e)

/// An F* emission as its pin reads it: the module's SHA-256, or `refused` and the refusal's.
let private shown (r: Result<string, CodegenError>) : string =
    match r with
    | Ok s -> sha256 s
    | Error e -> "refused " + sha256 (CodegenError.describe e)

[<Tests>]
let tests =
    testList
        "Phase 723 — a vocabulary declaring no canonical-form declaration emits the TypeScript and the F* it emitted"
        [ testCase "every fixture vocabulary declaring none is pinned, and every pinned one declares none"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures

              let bare = library |> List.filter (snd >> declares >> not) |> List.map fst

              Expect.equal (List.sort bare) (before |> List.map fst |> List.sort) "one pin per bare fixture"

              Expect.isTrue
                  (library |> List.exists (snd >> declares))
                  "the library holds a declaring fixture, which is not pinned"

          testCase "each emits the bytes it emitted before the phase"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures
                  |> Map.ofList

              for name, (moduleSha, specSha, constantsSha) in before do
                  let idl = library[name]
                  let tags = idl.Kinds |> List.map _.Tag

                  Expect.equal (emitted (Gen.typescriptModule (checkedOf idl) tags)) moduleSha (name + ": the module")

                  Expect.equal
                      (emitted (Gen.typescriptModuleDerived [ Derivation.SpecDecoders ] (checkedOf idl) tags))
                      specSha
                      (name + ": the module with the collecting decoders")

                  Expect.equal
                      (emitted (Gen.typescriptModuleDerived [ Derivation.VocabularyConstants ] (checkedOf idl) tags))
                      constantsSha
                      (name + ": the module with the vocabulary constants")

          testCase "each emits the F* model and proof script it emitted before the F* model carried them"
          <| fun _ ->
              let library =
                  ("parameterised records", ParameterisedRecordsIdl.idl)
                  :: IdlRecordParamsTests.fixtures
                  |> Map.ofList

              Expect.equal
                  (fstarBefore |> List.map fst |> List.sort)
                  (before |> List.map fst |> List.sort)
                  "the same fixtures are pinned"

              for name, (modelSha, proofsSha) in fstarBefore do
                  let idl = library[name]

                  let tags =
                      match
                          FStarTarget.partition (checkedOf idl)
                          |> List.filter _.Refusal.IsNone
                          |> List.map _.Tag
                      with
                      | [] -> idl.Kinds |> List.map _.Tag
                      | modelled -> modelled

                  Expect.equal
                      (shown (FStarTarget.vocabularyModule "Probe" (checkedOf idl) tags))
                      modelSha
                      (name + ": the F* model")

                  Expect.equal
                      (shown (FStarTarget.proofsModule "ProbeProofs" "Probe" (checkedOf idl) tags))
                      proofsSha
                      (name + ": the F* proof script") ]
