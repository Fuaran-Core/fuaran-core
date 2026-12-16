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
//  `style` member, on builds of the same two commits. The TypeScript reader's
//  refusal of text beginning with `n` (Phase 733, D315.3) moves every module's
//  reader, so the TypeScript pins are re-measured with that one template change
//  applied: on builds of `dc5aa1b0`, and of `d0b0290c` for the four layout
//  fixtures pinned at Phase 745, the mini fixture with its 0.49.0 source. Each
//  build first reproduced, unchanged, the pins measured on it, and each value
//  measured with the change equals today's emission.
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
      ("555ff0ed9410f1701a1c9e98ec9e8abb28b1c1ca548e181ec1ac3de613d9e2e6",
       "22c41e6ad16c948e75425904b62cb4d5553aeaa447ed80fd125df1682d826238",
       "887dbdc0cee48e7747533c224f5287d5ef086f18f6fc7fc1e5345594939ccdb8")
      "document",
      ("09ae608dd747aeaa12fb5542302880bd418e8a3a5f7eaffe4e7321f9f9ddd5f5",
       "bd59606d2443ad5d776ac9af3878b0a1ed342d52e6f9db0a0a0d4c9f4a13cea5",
       "6513521453bc74e14ad98b4d2dd74e1d9a37ed2a0666b95ef41484f6ee0a3fcf")
      "score",
      ("cf90d64e1b8c667908ce645d8708dd97e2c7dbe93edcad76c963c69c765ce230",
       "a211284460db74c763deaa73f50a1056441eea7db64bd5b5ebc8bf3ac571f875",
       "32574a01aa20be0ff7b2bae86415569c78a1bd6f223e13132c7efb0402cb01ad")
      "reference",
      ("7afb078eec17a9c188e995f1a42787b4a256aa7794a089f3ba7084870d36fb2a",
       "d417bdf42bd7dcfc83bf0a1569a16cec5cb228a5d680b53866f3725054aaffc5",
       "1835fe12560aa34b62be9c6a1536ec8709e2fdf9ec24362467f1893771ac5791")
      "reference, value coverage",
      ("2374420e1bcbb1462484ea199ce48f9b651abb5c6cd0a4722c5418e4b02b7b35",
       "7ec41f973ebbc2f383be43bf49758d81db20b048c6d9e0c14bbfa2b91d3208ef",
       "bd51cf5d87f1df02c9d4fefbf67ca0f253dd4dfd4b16db69fd6b6d9550f57587")
      "reference, unsorted coverage",
      ("2374420e1bcbb1462484ea199ce48f9b651abb5c6cd0a4722c5418e4b02b7b35",
       "7ec41f973ebbc2f383be43bf49758d81db20b048c6d9e0c14bbfa2b91d3208ef",
       "bd51cf5d87f1df02c9d4fefbf67ca0f253dd4dfd4b16db69fd6b6d9550f57587")
      "contracts",
      ("cd76bf48c09f985f9b0a4ddd56f6c2ebe19008e2674350401c578b893c4fa9be",
       "b10e1793cbb685d62b4b66314a3537828c58102f23850db1e11210d15be1b01c",
       "b08364fc4ecc91cca32666aab3c77997bc3277830691b126d5f62c79df0866d1")
      "derive",
      ("a2a6673abd3656af7cf20d96137bb965c05f6ca077dd781748a3e9ce447b0450",
       "25a05f406a4ade0d5e37a15d93d546a3e982a4527537265645be394089474448",
       "78764bb5769c915a0914feb753aa226f9d2525432d195b687ec4d54f6cade784")
      "identity",
      ("d6974b90a76fec54c9f48a5a19265db1cfa454e07c3318f211e7cfdf03a3a39f",
       "9d4347962794c6ea4f9897094e3590f3e5de59ab73d416ca8047c496a6d9928a",
       "98c0f0b75e2a3216763a1fff3b71ad799110e4a5091e6eb5e1def9f745dc19ca")
      "layout",
      ("6504e2c979d8faea4a6951fbf346a682316db726f6fb88cb3f59a0e284e6a7e4",
       "07c754e6872781636184d43e0aa174352872f9e6416974c67c3e9362177f8977",
       "eeaee11be38b23767059e8adddd3302a0a6016f5a3a80079edfd304bf0647a91")
      "layout, flat twin",
      ("c86326de9027c3f0978f8619d679a4326cf171f877d3963178e8ea61341e869b",
       "e5255a33e5f26067ad96848892a0d9e9dd755900d4654a54b4a680e224da3ce1",
       "c1185b29951d111140e3e3a282da6d0dfefc2475d57321a297cf579ade547db1")
      "layout, declared order",
      ("db04ca9af065d0864915647730a00d0b3e2637ea068c3e3e14533b2d69a109a4",
       "46bd19d5bc02750c6db84a49e24d025b75c1b383240476f3f8f17bfc4757dd77",
       "4d66bd3e03f1fe8558faaf40322d1f86a26635cdb7c8ff189253faa26e1274a6")
      "layout, flat twin in declared order",
      ("12586639a70bbdcfd83bb903c947ec1299673c988414cd6d3feb45321e14e713",
       "884fa563e2f6827a5f1b9a24ff708e2fcb411e8a6f0c1e2ba92eec527f372e1f",
       "9eda1f9bd9acb9f0bbde635e3386be1fb8098a5b1eeace0089559a253f8ed3bf")
      "layout holders",
      ("7e6263c03e409df27432558d17275f612ef11ec07c66e4fd5eac489335ce3345",
       "46bcdac4b5d9ee2a1bbbb763385fe38ecc3adcdd651afe1e65981d4626959ac7",
       "83af72b07cbf14d186ea991c1d4f0956918261152a9552f8edb219c2cf16306b")
      "layout derived",
      ("caea4589f151e8ccb9e9137dcf9fd5179a67a7ff35169f87c2b3313c8f3b1a59",
       "c46d87c09670455c89a43f91619281c7df584910f9491b84dd58ae124825cd31",
       "6872281a0cb9aa6d5781a43c0083a075c4e3c7e9ca3ed330030d7437b0691c09")
      "omit when empty, plain",
      ("82227097ef5b7adda537f3e7b87fbf2895ed75f6cfc14573f3ee402d760a717d",
       "1a521201140cfeade225407d50e27590776743e4a6a9426391a10e97f544eecb",
       "92fcf9811c777ba01e214468ad6f9e769b8760668788fbbd92882a5570d069c5")
      "refusal corners",
      ("3b79a71da4354d42023ba3513404358fd1ce83e68c96fc5550832b042e911619",
       "c2cfcb36e5663fa553618fa910626edc99c52e7c30670d2c9115cec6da4d434a",
       "56ffc2974bd4864d78dc990bf324bae4f5b3fe0c49cee7820d50e60de983a27a")
      "spec decoders",
      ("16245237fadc6c0eb29fbf17af21d69489f36a44f1c74ee8440ada3cdeb4579c",
       "98c4c964b73e33583cb8f542e5fe7a5ba060a2a86dd3445ebd21c6c45c9b83e5",
       "6017043ef3bcf3e10bb8c0018887fc766ed0fbe6c6a92f48126e0fedb837eb6e")
      "wider defaults",
      ("0c9303d11c9591bb0ee00e4e187cb457aabec300cbb1750344b7d1b1537e4af9",
       "244a5266559077043f9c43b1538288d50a98e2a437e1dd310d769bfcb12d3512",
       "a02a41672949067149f3b22d568340bfe078812d0d04470091a3c7c20a9a4f4b")
      "classify base",
      ("4c3addde85f625e3aab538a7ae6f0b547f24dd043ed08192186d220a049bf343",
       "2fa74c77939fcc825a48931d5b7c21503cb4a89c2f3a3a6611f12b8c021d3c65",
       "10bcac22a3aacfd35a9e3e728bd4d82bd9c96d29c702ac9bbc43dc5c5ac3b256")
      "parameterised records",
      ("c1ac4b223f381c9ca204808543edbce87fd652a9896490039fa885ce4b10d360",
       "149df7f9126c899ebdaf0f7841069b24aabfe6b611aaf49ac3ff8a6cea87fcb2",
       "df4f582d6cc3b6eedaecdb19ce75440a971b5a1d5ecf44743c9d74da26ca53d3") ]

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
