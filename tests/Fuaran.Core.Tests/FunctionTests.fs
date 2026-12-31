module Fuaran.Core.Tests.FunctionTests

open Expecto
open Fuaran.Core
open Fuaran.Core.Tests.Reference

let private valueOf id (n: RNode) =
    Tree.tryFind nodew idw id n |> Option.map _.Value

let private holeAt id (n: RNode) =
    Tree.tryFind nodew idw id n |> Option.bind _.Hole

// ---- Phase 57 content-pack fixtures: a 2-hole base function in a registry ----

let private packIntHole addr : SigEntry =
    { Addr = addr
      Name = addr
      Kind = ValueHole(IntRange(0, 100))
      Required = true }

let private packBaseSig: Signature =
    { Name = "doc-fn"
      Holes = [ packIntHole "h0"; packIntHole "h1" ]
      Effect = Effect.pureDeterministic }

let private packBaseEntry () : FunctionEntry =
    FunctionRegistry.entry (Capability.create "doc-fn" packBaseSig BuildTime (Returns.Value(SlotTree(Some "doc"))))

let private packBaseReg () : FunctionRegistry<unit> =
    FunctionRegistry.empty
    |> FunctionRegistry.register (packBaseEntry ())
    |> function
        | Ok r -> r
        | Error e -> failwithf "base register failed: %A" e

[<Tests>]
let tests =
    testList
        "Function"
        [ testCase "signature enumerates the declared holes"
          <| fun _ ->
              let sg = Function.signature artw "tpl" (template ())
              Expect.equal (sg.Holes |> List.map _.Name) [ "title"; "count"; "body" ] "names"
              Expect.equal (sg.Holes |> List.map (_.Kind >> HoleKind.tag)) [ "value"; "value"; "slot" ] "kinds"
              Expect.equal (sg.Holes |> List.map _.Addr) [ "tpl/t"; "tpl/c"; "tpl/s" ] "absolute addresses"

          testCase "apply binds every hole by absolute address"
          <| fun _ ->
              let args =
                  Map.ofList
                      [ "tpl/t", ValueArg "Hello"
                        "tpl/c", ValueArg "5"
                        "tpl/s", SlotArg(RNode.leaf "p" "para" "hi") ]

              match Function.apply artw args (template ()) with
              | Ok r ->
                  Expect.equal (valueOf "t" r) (Some "Hello") "title bound"
                  Expect.equal (valueOf "c" r) (Some "5") "count bound"
                  Expect.isNone (holeAt "t" r) "title hole cleared"
                  Expect.equal (holeAt "s" r) None "slot hole cleared"
              | Error e -> failtestf "unexpected %A" e

          testCase "apply rejects a value outside its space"
          <| fun _ ->
              let args =
                  Map.ofList
                      [ "tpl/t", ValueArg "Hi"
                        "tpl/c", ValueArg "99"
                        "tpl/s", SlotArg(RNode.leaf "p" "para" "hi") ]

              match Function.apply artw args (template ()) with
              | Error(ValueOutOfSpace("tpl/c", IntRange(0, 10), "99")) -> ()
              | other -> failtestf "expected ValueOutOfSpace, got %A" other

          testCase "apply (strict) requires every hole to be bound"
          <| fun _ ->
              let args = Map.ofList [ "tpl/t", ValueArg "Hi" ]

              match Function.apply artw args (template ()) with
              | Error(RequiredHolesUnbound addrs) ->
                  Expect.containsAll addrs [ "tpl/c"; "tpl/s" ] "names the unbound holes"
              | other -> failtestf "expected RequiredHolesUnbound, got %A" other

          testCase "apply rejects an arg that addresses no declared hole"
          <| fun _ ->
              let args = Map.ofList [ "tpl/nope", ValueArg "x" ]

              match Function.apply artw args (template ()) with
              | Error(UnknownHoleAddr("tpl/nope", declared)) -> Expect.contains declared "tpl/t" "enumerates declared"
              | other -> failtestf "expected UnknownHoleAddr, got %A" other

          testCase "curry partially applies, leaving the rest open"
          <| fun _ ->
              let args = Map.ofList [ "tpl/t", ValueArg "Hi" ]

              match Function.curry artw args (template ()) with
              | Ok r ->
                  Expect.equal (valueOf "t" r) (Some "Hi") "title bound"
                  Expect.isNone (holeAt "t" r) "title hole cleared"
                  Expect.isSome (holeAt "c" r) "count still open"
                  Expect.isSome (holeAt "s" r) "body still open"
              | Error e -> failtestf "unexpected %A" e

          // Phase 24 — a curried artifact introspects only its still-open holes.
          testCase "signature over a curried tree omits the bound hole (Bind clears it)"
          <| fun _ ->
              match Function.curry artw (Map.ofList [ "tpl/t", ValueArg "Hi" ]) (template ()) with
              | Ok curried ->
                  let sg = Function.signature artw "tpl" curried
                  Expect.equal (sg.Holes |> List.map _.Addr) [ "tpl/c"; "tpl/s" ] "tpl/t dropped"
              | Error e -> failtestf "unexpected %A" e

          testCase "signatureExcluding narrows the projection explicitly"
          <| fun _ ->
              let full = Function.signature artw "tpl" (template ())
              let narrowed = Function.signatureExcluding (Set.ofList [ "tpl/t" ]) full
              Expect.equal (narrowed.Holes |> List.map _.Addr) [ "tpl/c"; "tpl/s" ] "tpl/t excluded"

              // the JSON Schema lists only the still-open holes in both properties and required, by
              // name (Phase 712)
              let json = Json.render (Function.toJsonSchema narrowed)
              Expect.isFalse (json.Contains "\"title\":{") "the bound hole is absent from the schema"
              Expect.isFalse (json.Contains "tpl/") "no address keys the schema"
              Expect.stringContains json "\"count\":{" "open value hole present"
              Expect.stringContains json "\"body\":{" "open slot present"
              Expect.stringContains json "\"required\":[\"count\",\"body\"]" "and both required"

          testCase "curry-then-apply equals full apply (narrowing is execution-consistent)"
          <| fun _ ->
              let full =
                  Map.ofList
                      [ "tpl/t", ValueArg "Hello"
                        "tpl/c", ValueArg "5"
                        "tpl/s", SlotArg(RNode.leaf "p" "para" "hi") ]

              let viaApply = Function.apply artw full (template ())

              let viaCurry =
                  Function.curry artw (Map.ofList [ "tpl/t", ValueArg "Hello" ]) (template ())
                  |> Result.bind (fun curried ->
                      Function.apply
                          artw
                          (Map.ofList [ "tpl/c", ValueArg "5"; "tpl/s", SlotArg(RNode.leaf "p" "para" "hi") ])
                          curried)

              Expect.equal viaCurry viaApply "curry then apply the rest = apply all at once"

          testCase "compose wires an inner tree into a slot and joins effects"
          <| fun _ ->
              let inner =
                  { RNode.leaf "p" "para" "composed" with
                      Eff =
                          { Host = Pure
                            Determinism = Effect.clock } }

              let outer = template ()

              match Function.compose artw "tpl/s" inner outer with
              | Ok r ->
                  let bodyChildren =
                      Tree.tryFind nodew idw "s" r
                      |> Option.map (fun s -> s.Children |> List.map _.Id)

                  Expect.equal bodyChildren (Some [ "p" ]) "inner wired into the slot"
              | Error e -> failtestf "unexpected %A" e

              // effect join law: pure ∘ clock = clock (componentwise widest)
              let joined = Function.composedEffect artw inner outer
              Expect.equal joined.Determinism Effect.clock "determinism joined to clock"
              Expect.equal joined.Host Pure "host stays pure"

          testCase "compose rejects a slot kind mismatch"
          <| fun _ ->
              match Function.compose artw "tpl/s" (RNode.leaf "tb" "table" "") (template ()) with
              | Error(SlotKindMismatch("tpl/s", "para", "table")) -> ()
              | other -> failtestf "expected SlotKindMismatch, got %A" other

          testCase "hygiene — two same-named holes bind independently by address"
          <| fun _ ->
              let args =
                  Map.ofList [ "root/g1/gx1", ValueArg "first"; "root/g2/gx2", ValueArg "second" ]

              match Function.apply artw args (twoSameName ()) with
              | Ok r ->
                  Expect.equal (valueOf "gx1" r) (Some "first") "first hole"
                  Expect.equal (valueOf "gx2" r) (Some "second") "second hole — no capture"
              | Error e -> failtestf "unexpected %A" e

          // D281: a hole's QUALIFIED name (the slots it was composed through, then its own name) is
          // unique in an admitted declaration. Two holes named `x` directly under one slot path are
          // refused; the same fragment composed into two slots is admitted, its two holes named
          // `slotA.x` and `slotB.x`, and `apply` still binds them by address (the case above).
          testCase
              "hygiene — two direct holes with one name are refused DuplicateHoleName; one fragment composed into two slots is admitted under qualified names (D281)"
          <| fun _ ->
              let art = twoSameName ()
              let sg = Function.signature artw "two" art
              Expect.equal (sg.Holes |> List.map _.Name) [ "x"; "x" ] "two holes share one qualified name"
              Expect.equal (sg.Holes |> List.map _.Addr |> List.distinct |> List.length) 2 "at two addresses"

              Expect.equal
                  (Function.validate artw art)
                  (Error(DuplicateHoleName "x"))
                  "the artifact gate refuses the repeated name, at its second occurrence"

              let frag (id: string) =
                  RNode.node id "frag" [ RNode.hole (id + "x") "field" "x" (ValueHole AnyString) ]

              let outer =
                  RNode.node
                      "root"
                      "doc"
                      [ RNode.hole "sa" "region" "slotA" (SlotHole(Some "frag"))
                        RNode.hole "sb" "region" "slotB" (SlotHole(Some "frag")) ]

              match
                  Function.compose artw "root/sa" (frag "fa") outer
                  |> Result.bind (Function.compose artw "root/sb" (frag "fb"))
              with
              | Error e -> failtestf "composing one fragment into two slots was refused: %A" e
              | Ok composed ->
                  let csg = Function.signature artw "two" composed

                  Expect.equal
                      (csg.Holes |> List.map (fun h -> h.Name, h.Addr))
                      [ "slotA.x", "root/sa/fa/fax"; "slotB.x", "root/sb/fb/fbx" ]
                      "each copy is named by the slot it was composed through"

                  Expect.equal (Function.validate artw composed) (Ok()) "the artifact gate admits the composition"
                  let cap = Capability.create "two" csg Server (Returns.Value AnyString)

                  Expect.isOk
                      (CapabilityRegistry.register cap CapabilityRegistry.empty<unit>)
                      "the capability gate admits it, and its invocation is keyed by qualified name"

          testCase "totality — a bounded repeat is total, an unbounded one is not"
          <| fun _ ->
              let bounded =
                  RNode.node "root" "doc" [ RNode.hole "r" "region" "rep" (RepeatHole(IntRange(0, 5))) ]

              let unbounded =
                  RNode.node "root" "doc" [ RNode.hole "r" "region" "rep" (RepeatHole AnyString) ]

              Expect.isTrue (Function.isTotal (Function.signature artw "b" bounded)) "bounded repeat is total"
              Expect.isFalse (Function.isTotal (Function.signature artw "u" unbounded)) "unbounded repeat is not total"

              match Function.apply artw Map.empty unbounded with
              | Error(NonTotal "root/r") -> ()
              | other -> failtestf "expected NonTotal, got %A" other

          testCase "effect join is the componentwise widest"
          <| fun _ ->
              let clock =
                  { Host = Pure
                    Determinism = Effect.clock }

              let writes =
                  { Host = WritesHost
                    Determinism = Effect.deterministic }

              let j = Effect.join clock writes
              Expect.equal j.Host WritesHost "host widened"
              Expect.equal j.Determinism Effect.clock "determinism widened"
              Expect.isTrue (Effect.covers j clock) "join covers each input"
              Expect.isFalse (Effect.covers Effect.pureDeterministic clock) "pure does not cover clock"

          // ---- Phase 319: the determinism axis is a SET of factors, joined by union ----

          testCase "determinism is a set: join keeps every factor, and a declaration covers only the factors it names"
          <| fun _ ->
              let only d = { Host = Pure; Determinism = d }

              let clockRandom = Effect.join (only Effect.clock) (only Effect.random)

              Expect.equal
                  clockRandom.Determinism
                  (Set.ofList [ ClockFactor; RandomFactor ])
                  "join of clock and random names BOTH — the chain this replaced kept only the maximum"

              Expect.isTrue (Effect.covers clockRandom (only Effect.clock)) "the union covers the clock read"
              Expect.isTrue (Effect.covers clockRandom (only Effect.random)) "and the random read"

              Expect.isFalse
                  (Effect.covers (only Effect.network) (only Effect.clock))
                  "a network-only declaration does NOT cover a clock read — it once did, as the maximum"

              Expect.isFalse
                  (Effect.covers (only Effect.random) (only clockRandom.Determinism))
                  "a random-only declaration does not cover a body that also reads the clock"

              Expect.equal
                  (Effect.join Effect.pureDeterministic (only Effect.network))
                  (only Effect.network)
                  "deterministic (the empty set) is the identity of the join"

          testCase
              "the canonical determinism label names the members in fixed order and is inverted only on canonical labels"
          <| fun _ ->
              let labels =
                  [ Effect.deterministic, "deterministic"
                    Effect.clock, "clock"
                    Effect.random, "random"
                    Effect.network, "network"
                    Set.ofList [ ClockFactor; RandomFactor ], "clock+random"
                    Set.ofList [ ClockFactor; NetworkFactor ], "clock+network"
                    Set.ofList [ RandomFactor; NetworkFactor ], "random+network"
                    Set.ofList [ ClockFactor; RandomFactor; NetworkFactor ], "clock+random+network" ]

              for set, label in labels do
                  Expect.equal (Effect.determinismTag set) label (sprintf "%A renders canonically" set)
                  Expect.equal (Effect.tryDeterminismOfTag label) (Some set) (sprintf "%s names its set" label)

              // a set has ONE spelling: every reordering, repetition and guess is refused
              for bad in
                  [ "random+clock"
                    "network+random+clock"
                    "clock+clock"
                    "deterministic+clock"
                    "clock+deterministic"
                    ""
                    "+"
                    "clock+"
                    "Clock"
                    "clock,random"
                    "wall" ] do
                  Expect.isNone (Effect.tryDeterminismOfTag bad) (sprintf "%A is not a canonical label" bad)

          testCase "the capability codec round-trips a multi-factor determinism and refuses a non-canonical label"
          <| fun _ ->
              let sg: Signature =
                  { Name = "f"
                    Holes = []
                    Effect =
                      { Host = ReadsHost
                        Determinism = Set.ofList [ ClockFactor; RandomFactor ] } }

              let cap = Capability.create "f" sg Server (Returns.Value AnyString)
              let wire = CapabilityCodec.encode cap
              Expect.stringContains wire "\"determinism\":\"clock+random\"" "the set is written as its canonical label"

              match CapabilityCodec.decode wire with
              | Ok c2 -> Expect.equal c2 cap "a multi-factor capability round-trips"
              | Error m -> failtestf "decode failed: %s" m

              let reordered = wire.Replace("clock+random", "random+clock")
              Expect.notEqual reordered wire "the label was reordered"

              match CapabilityCodec.decode reordered with
              | Error _ -> ()
              | Ok _ -> failtest "a reordered label is not canonical and must be refused"

          // ---- Phase 30: invocable Capability + registry ----

          testCase "Capability.create derives Determinism from the signature effect"
          <| fun _ ->
              let sg: Signature =
                  { Name = "infer"
                    Holes =
                      [ { Addr = "p"
                          Name = "p"
                          Kind = ValueHole(IntRange(0, 10))
                          Required = true } ]
                    Effect =
                      { Host = ReadsHost
                        Determinism = Effect.network } }

              let cap = Capability.create "score" sg Server (Returns.Value AnyString)
              Expect.equal cap.Determinism Effect.network "determinism mirrors the signature effect"
              Expect.equal (Capability.determinismTag cap) "network" "tag matches the Phase 27 label"

          testCase "validateArgs accepts in-space and names every refusal"
          <| fun _ ->
              let sg: Signature =
                  { Name = "f"
                    Holes =
                      [ { Addr = "n"
                          Name = "n"
                          Kind = ValueHole(IntRange(1, 5))
                          Required = true }
                        { Addr = "slot"
                          Name = "s"
                          Kind = SlotHole(Some "para")
                          Required = false } ]
                    Effect = Effect.pureDeterministic }

              let cap = Capability.create "f" sg ClientDeclarative (Returns.Value AnyString)
              Expect.equal (Capability.validateArgs cap [ "n", "3" ]) (Ok()) "in-space accepted"

              match Capability.validateArgs cap [ "n", "9" ] with
              | Error(ArgOutOfSpace("n", _, "9")) -> ()
              | other -> failtestf "expected ArgOutOfSpace, got %A" other

              match Capability.validateArgs cap [ "zzz", "3" ] with
              | Error(UnknownArg("zzz", _)) -> ()
              | other -> failtestf "expected UnknownArg, got %A" other

              match Capability.validateArgs cap [ "s", "x" ] with
              | Error(UninvocableArg "s") -> ()
              | other -> failtestf "expected UninvocableArg, got %A" other

              match Capability.validateArgs cap [] with
              | Error(RequiredArgsUnbound [ "n" ]) -> ()
              | other -> failtestf "expected RequiredArgsUnbound, got %A" other

          // Phase 229 — a tree-typed slot has a value space (`SlotTree`), so a capability over a
          // slotted artifact is invocable at the scalar seam. The signature is DERIVED from the
          // reference template (title, count, and a slot constrained to "para"), never hand-built.
          testCase "a capability over a slotted artifact registers, enumerates and dispatches (Phase 229)"
          <| fun _ ->
              let sg = Function.signature artw "tpl" (template ())

              let slot = sg.Holes |> List.find (fun h -> h.Addr = "tpl/s")
              Expect.equal slot.Space (Some(SlotTree(Some "para"))) "the slot is entered with its tree space"
              Expect.isTrue slot.Required "and stays required"

              let cap = Capability.create "tpl-cap" sg Server (Returns.Value AnyString)

              let reg =
                  match CapabilityRegistry.register cap CapabilityRegistry.empty with
                  | Ok r -> r
                  | Error e -> failtestf "a slotted capability did not register: %A" e

              Expect.equal (CapabilityRegistry.enumerate reg |> List.map _.Id) [ "tpl-cap" ] "enumerated"

              let para = """{"kind":"para","text":"hi"}"""

              let args s =
                  [ "title", "Hello"; "count", "5"; "body", s ]

              Expect.equal
                  (CapabilityRegistry.dispatch reg () None "tpl-cap" (args para) (fun _ () -> Ready "ran"))
                  (Ok(Ready "ran"))
                  "a conforming slot argument dispatches"

              let ran = ref false

              match
                  CapabilityRegistry.dispatch reg () None "tpl-cap" (args """{"kind":"heading"}""") (fun _ () ->
                      ran.Value <- true
                      Ready "ran")
              with
              | Error(ArgOutOfSpace("body", SlotTree(Some "para"), """{"kind":"heading"}""")) ->
                  Expect.isFalse ran.Value "refused before the body"
              | other -> failtestf "expected ArgOutOfSpace naming the slot's constraint, got %A" other

              for notATree in [ "hi"; "42"; "[1,2]"; """{"text":"no kind"}"""; """{"kind":7}"""; "{" ] do
                  match Capability.validateArgs cap (args notATree) with
                  | Error(UninvocableArg "body") -> ()
                  | other -> failtestf "a slot bound to %s: expected UninvocableArg, got %A" notATree other

              // an unconstrained slot takes a tree of any kind, and still no scalar
              Expect.isTrue (Space.validate (SlotTree None) """{"kind":"anything"}""") "any kind"
              Expect.isFalse (Space.validate (SlotTree None) "anything") "no scalar"
              Expect.equal (Space.slotKindOf """{"kind":"para"}""") (Some "para") "the reader"

          // Phase 229's wire promise: the slot's space is DERIVED from its constraint, so the tool
          // schema, the capability codec and the pack fingerprint of a slotted signature are the
          // bytes they were before 229 — pinned against the literal pre-229 schema — and a pre-229
          // document decodes to the post-229 signature. Since Phase 409 the space is read from the
          // kind (`SigEntry.Space`), so no entry can carry a slot space its constraint disagrees with.
          testCase "a slotted signature's wire bytes and fingerprint are unchanged by Phase 229"
          <| fun _ ->
              let derived = Function.signature artw "tpl" (template ())
              let slot = derived.Holes |> List.find (fun h -> h.Addr = "tpl/s")
              Expect.equal slot.Space (Some(SlotTree(Some "para"))) "the slot's space is its constraint's tree"
              let schema = Json.render (Function.toSchema derived)

              Expect.equal
                  schema
                  """{"kind":"signature","name":"tpl","effect":{"host":"pure","determinism":"deterministic"},"holes":[{"addr":"tpl/t","name":"title","kind":"value","required":true,"space":{"kind":"stringLen","minLength":1,"maxLength":20}},{"addr":"tpl/c","name":"count","kind":"value","required":true,"space":{"kind":"intRange","min":0,"max":10}},{"addr":"tpl/s","name":"body","kind":"slot","required":true,"slotKind":"para"}],"required":["title","count","body"]}"""
                  "the literal pre-229 tool schema"

              let enc sg =
                  CapabilityCodec.encode (Capability.create "tpl-cap" sg Server (Returns.Value AnyString))

              Expect.isFalse ((enc derived).Contains "slotTree") "the derived space is not written"

              match CapabilityCodec.decode (enc derived) with
              | Ok c -> Expect.equal c.Signature derived "a pre-229 document decodes to the post-229 signature"
              | Error e -> failtestf "decode failed: %s" e

              // Phase 409: a `space` member on a slot entry is not part of the slot, whose space is its
              // constraint's tree, so a document that writes one reads as the slot its `slotKind` says.
              let withSpace =
                  (enc derived)
                      .Replace(
                          "\"slotKind\":\"para\"",
                          "\"slotKind\":\"para\",\"space\":{\"$type\":\"slotTree\",\"slotKind\":\"other\"}"
                      )

              Expect.notEqual withSpace (enc derived) "the probe document carries the member"

              match CapabilityCodec.decode withSpace with
              | Ok c -> Expect.equal c.Signature derived "a slot's written space is not read as its space"
              | Error e -> failtestf "decode failed: %s" e

          testCase "invocationKey is arg-order-independent but arg-value-sensitive"
          <| fun _ ->
              let sg: Signature =
                  { Name = "k"
                    Holes = []
                    Effect = Effect.pureDeterministic }

              let cap = Capability.create "k" sg Server (Returns.Value AnyString)
              let k1 = Capability.invocationKey cap [ "a", "1"; "b", "2" ]
              let k2 = Capability.invocationKey cap [ "b", "2"; "a", "1" ]
              let k3 = Capability.invocationKey cap [ "a", "1"; "b", "3" ]
              Expect.equal k1 k2 "arg order does not change the key"
              Expect.notEqual k1 k3 "a different arg value changes the key"

          testCase "registry: register is additive, dispatch is default-deny, enumerate is stable"
          <| fun _ ->
              let mk id =
                  Capability.create
                      id
                      { Name = id
                        Holes = []
                        Effect = Effect.pureDeterministic }
                      Server
                      (Returns.Value AnyString)

              let reg =
                  CapabilityRegistry.empty
                  |> CapabilityRegistry.register (mk "zebra")
                  |> Result.bind (CapabilityRegistry.register (mk "apple"))
                  |> function
                      | Ok r -> r
                      | Error e -> failtestf "register failed: %A" e

              Expect.equal
                  (CapabilityRegistry.enumerate reg |> List.map _.Id)
                  [ "apple"; "zebra" ]
                  "enumerate id-sorted"

              match CapabilityRegistry.register (mk "apple") reg with
              | Error(DuplicateCapability "apple") -> ()
              | other -> failtestf "expected DuplicateCapability, got %A" other

              match CapabilityRegistry.dispatch reg () None "ghost" [] (fun _ () -> Ready 1) with
              | Error(NoSuchCapability("ghost", _)) -> ()
              | other -> failtestf "expected NoSuchCapability, got %A" other

              Expect.equal
                  (CapabilityRegistry.dispatch reg () None "apple" [] (fun _ () -> Ready 42))
                  (Ok(Ready 42))
                  "registered id dispatches, settled"

              // Phase 210 — the envelope's other two cases on the seam: a pending body stays
              // pending inside an `Ok`, and a failing one is the typed `BodyFailed`, never
              // `Ok(Failed _)`.
              Expect.equal
                  (CapabilityRegistry.dispatch reg () None "apple" [] (fun _ () -> Pending))
                  (Ok Pending: Result<Deferred<int>, InvokeError>)
                  "a pending body stays pending"

              Expect.equal
                  (CapabilityRegistry.dispatch reg () None "apple" [] (fun _ () -> Failed "boom"))
                  (Error(BodyFailed "boom"): Result<Deferred<int>, InvokeError>)
                  "a failing body is the typed BodyFailed"

          testCase "a capability declaration + invocation round-trips through the codec"
          <| fun _ ->
              let sg: Signature =
                  { Name = "predict"
                    Holes =
                      [ { Addr = "x"
                          Name = "x"
                          Kind = ValueHole(FloatRange(0.0, 1.0))
                          Required = true } ]
                    Effect =
                      { Host = ReadsHost
                        Determinism = Effect.random } }

              let cap =
                  Capability.create "predict" sg (ClientIsland Pyodide) (Returns.Value AnyString)

              match CapabilityCodec.decode (CapabilityCodec.encode cap) with
              | Ok c2 -> Expect.equal c2 cap "capability declaration round-trips"
              | Error m -> failtestf "decode failed: %s" m

              match CapabilityCodec.decodeInvocation (CapabilityCodec.encodeInvocation "predict" [ "x", "0.5" ]) with
              | Ok("predict", [ "x", "0.5" ]) -> ()
              | other -> failtestf "invocation round-trip: %A" other

          // ---- Phase 44: capability determinism field cross-check ----

          testCase "decode rejects a capability whose determinism tag disagrees with its signature effect"
          <| fun _ ->
              let sg: Signature =
                  { Name = "f"
                    Holes = []
                    Effect =
                      { Host = ReadsHost
                        Determinism = Effect.random } }

              let cap = Capability.create "f" sg Server (Returns.Value AnyString)
              let wire = CapabilityCodec.encode cap
              // the honest wire carries a top-level "determinism":"random" (the capability object leads
              // with $type:capability); tamper only that one, leaving the nested signature effect intact
              Expect.stringContains wire "\"determinism\":\"random\"" "encode writes the signature-derived tag"

              let tampered =
                  wire.Replace(
                      "\"$type\":\"capability\",\"determinism\":\"random\"",
                      "\"$type\":\"capability\",\"determinism\":\"deterministic\""
                  )

              Expect.notEqual tampered wire "the top-level determinism tag was tampered"

              match CapabilityCodec.decode tampered with
              | Error msg -> Expect.stringContains msg "determinism disagrees" "named cross-check error"
              | Ok _ -> failtest "expected the disagreeing determinism tag to be rejected"

              // the honest payload still round-trips
              match CapabilityCodec.decode wire with
              | Ok c2 -> Expect.equal c2 cap "an agreeing payload decodes unchanged"
              | Error m -> failtestf "honest decode failed: %s" m ]

// ---- Phase 318: action holes — typed dispatch as host-side hole-binding ----

/// The handler-effect ceiling the button's `onClick` declares: it writes the host, deterministically.
let private writesHost =
    { Host = WritesHost
      Determinism = Effect.deterministic }

/// A button artifact: a data `label` hole (filled by the AI) + an `onClick` action hole (a dispatch
/// slot a human binds a handler to). The tree stays pure — the action hole carries no handler and no
/// `'Msg`, only the declared effect ceiling of the handler that will fill it.
let private buttonTpl () =
    RNode.node
        "btn"
        "button"
        [ RNode.hole "lbl" "field" "label" (ValueHole(StringLen(1, 20)))
          RNode.hole "click" "event" "onClick" (ActionHole writesHost) ]

[<Tests>]
let actionHoleTests =
    testList
        "Function.actionHoles"
        [ testCase "signature surfaces an action hole with its effect ceiling, non-required on the data axis"
          <| fun _ ->
              let sg = Function.signature artw "btn" (buttonTpl ())

              let action =
                  sg.Holes
                  |> List.find (fun h ->
                      match h.Kind with
                      | ActionHole _ -> true
                      | _ -> false)

              Expect.equal action.Addr "btn/click" "absolute address"
              Expect.equal action.Name "onClick" "name"
              Expect.equal action.Kind (ActionHole writesHost) "effect ceiling surfaced"
              Expect.isFalse action.Required "an action hole is non-required on the data-binding axis"

          testCase "apply binds the data hole and ignores the action hole — the artifact stays apply-able"
          <| fun _ ->
              // strict apply must NOT demand a value/slot arg for the dispatch slot.
              match Function.apply artw (Map.ofList [ "btn/lbl", ValueArg "Go" ]) (buttonTpl ()) with
              | Ok r ->
                  Expect.equal (valueOf "lbl" r) (Some "Go") "label bound"
                  Expect.isSome (holeAt "click" r) "action hole untouched by data binding"
              | Error e -> failtestf "unexpected %A" e

          testCase "toSchema includes the action hole with its actionEffect"
          <| fun _ ->
              let json =
                  Json.render (Function.toSchema (Function.signature artw "btn" (buttonTpl ())))

              Expect.stringContains json "\"kind\":\"action\"" "action kind projected"

              Expect.stringContains
                  json
                  "\"actionEffect\":{\"host\":\"writesHost\",\"determinism\":\"deterministic\"}"
                  "effect ceiling projected"

          testCase "toJsonSchema lists actions under x-actions, NOT in properties/required"
          <| fun _ ->
              let json =
                  Json.render (Function.toJsonSchema (Function.signature artw "btn" (buttonTpl ())))
              // the data hole is the only argument the AI fills
              Expect.stringContains
                  json
                  "\"properties\":{\"label\":{\"type\":\"string\",\"minLength\":1,\"maxLength\":20}}"
                  "only the data hole is a property"

              Expect.stringContains json "\"required\":[\"label\"]" "action excluded from required"
              // the dispatch slot travels as the host's hole-binding surface
              Expect.stringContains
                  json
                  "\"x-actions\":[{\"addr\":\"btn/click\",\"name\":\"onClick\",\"effect\":{\"host\":\"writesHost\",\"determinism\":\"deterministic\"}}]"
                  "action surfaced under x-actions"

          testCase "a data-only signature emits no x-actions (byte-identical to before)"
          <| fun _ ->
              let json =
                  Json.render (Function.toJsonSchema (Function.signature artw "tpl" (template ())))

              Expect.isFalse (json.Contains "x-actions") "no x-actions key when no action holes"

          testCase "bindHandlers binds a typed handler table validated against the signature"
          <| fun _ ->
              let handlers =
                  Map.ofList
                      [ "btn/click",
                        { Handler = (fun () -> "clicked")
                          Effect = writesHost } ]

              match Function.bindHandlers artw handlers (buttonTpl ()) with
              | Ok table ->
                  Expect.equal
                      (table.Handlers |> Map.toList |> List.map fst)
                      [ "btn/click" ]
                      "bound by absolute address"
              | Error e -> failtestf "unexpected %A" e

          testCase "bindHandlers rejects an unbound action hole (default-deny — a dead dispatch slot)"
          <| fun _ ->
              match
                  Function.bindHandlers artw (Map.empty: Map<string, HandlerBinding<unit -> string>>) (buttonTpl ())
              with
              | Error(RequiredActionsUnbound [ "btn/click" ]) -> ()
              | other -> failtestf "expected RequiredActionsUnbound, got %A" other

          testCase "bindHandlers rejects a handler whose effect exceeds the declared ceiling"
          <| fun _ ->
              let handlers =
                  Map.ofList
                      [ "btn/click",
                        { Handler = (fun () -> "x")
                          Effect =
                            { Host = WritesHost
                              Determinism = Effect.network } } ]

              match Function.bindHandlers artw handlers (buttonTpl ()) with
              | Error(HandlerEffectExceedsCeiling("btn/click", ceiling, handler)) ->
                  Expect.equal ceiling writesHost "names the declared ceiling"
                  Expect.equal handler.Determinism Effect.network "names the over-wide handler effect"
              | other -> failtestf "expected HandlerEffectExceedsCeiling, got %A" other

          testCase "bindHandlers rejects a handler on a non-action hole, and on an unknown address"
          <| fun _ ->
              let onDataHole =
                  Map.ofList
                      [ "btn/click",
                        { Handler = (fun () -> "x")
                          Effect = writesHost }
                        "btn/lbl",
                        { Handler = (fun () -> "y")
                          Effect = Effect.pureDeterministic } ]

              match Function.bindHandlers artw onDataHole (buttonTpl ()) with
              | Error(NotAnActionHole "btn/lbl") -> ()
              | other -> failtestf "expected NotAnActionHole, got %A" other

              let unknown =
                  Map.ofList
                      [ "btn/click",
                        { Handler = (fun () -> "x")
                          Effect = writesHost }
                        "btn/zzz",
                        { Handler = (fun () -> "y")
                          Effect = writesHost } ]

              match Function.bindHandlers artw unknown (buttonTpl ()) with
              | Error(UnknownActionAddr("btn/zzz", declaredActions)) ->
                  Expect.equal declaredActions [ "btn/click" ] "enumerates the declared action holes"
              | other -> failtestf "expected UnknownActionAddr, got %A" other

          testCase "an action-bearing signature round-trips through the capability codec"
          <| fun _ ->
              let sg = Function.signature artw "btn" (buttonTpl ())
              let cap = Capability.create "btn" sg Server (Returns.Value AnyString)

              match CapabilityCodec.decode (CapabilityCodec.encode cap) with
              | Ok c2 -> Expect.equal c2 cap "action-bearing capability declaration round-trips"
              | Error m -> failtestf "decode failed: %s" m ]

// ---- Phase 47: higher-order cross-domain composition (composeAcross) ----

[<Tests>]
let composeAcrossTests =
    // The reference is a single domain, so cross-witness composition is exercised at 'A = 'B = RNode
    // with `embed = id`; this still drives the full generic `composeAcross` path (two-witness threading,
    // the embed parameter, the cross-boundary totality guard, and the effect-join surface).
    testList
        "Function.composeAcross"
        [ testCase "wires a 'B-function into an 'A-function's slot across witnesses"
          <| fun _ ->
              let inner = RNode.leaf "p" "para" "composed"

              match Function.composeAcross artw artw id "tpl/s" inner (template ()) with
              | Ok r ->
                  let bodyChildren =
                      Tree.tryFind nodew idw "s" r
                      |> Option.map (fun s -> s.Children |> List.map _.Id)

                  Expect.equal bodyChildren (Some [ "p" ]) "inner wired into the slot across the boundary"
              | Error e -> failtestf "unexpected %A" e

          testCase "carries the effect-signature join across the boundary (Fork 3)"
          <| fun _ ->
              let inner =
                  { RNode.leaf "p" "para" "x" with
                      Eff =
                          { Host = ReadsHost
                            Determinism = Effect.clock } }

              let joined = Function.composedEffectAcross artw artw inner (template ())
              Expect.equal joined.Host ReadsHost "host widened to the inner's"
              Expect.equal joined.Determinism Effect.clock "determinism widened to the inner's"
              Expect.isTrue (Effect.covers joined (artw.Effect(template ()))) "join covers the outer"
              Expect.isTrue (Effect.covers joined (artw.Effect inner)) "join covers the inner"

          testCase "rejects a slot kind mismatch (the embedded inner's kind is checked)"
          <| fun _ ->
              match Function.composeAcross artw artw id "tpl/s" (RNode.leaf "tb" "table" "") (template ()) with
              | Error(SlotKindMismatch("tpl/s", "para", "table")) -> ()
              | other -> failtestf "expected SlotKindMismatch, got %A" other

          testCase "rejects an unknown slot address, and a non-slot address"
          <| fun _ ->
              match Function.composeAcross artw artw id "tpl/nope" (RNode.leaf "p" "para" "x") (template ()) with
              | Error(UnknownHoleAddr("tpl/nope", declared)) ->
                  Expect.contains declared "tpl/s" "enumerates declared holes"
              | other -> failtestf "expected UnknownHoleAddr, got %A" other

              // tpl/t is a value hole, not a slot
              match Function.composeAcross artw artw id "tpl/t" (RNode.leaf "p" "para" "x") (template ()) with
              | Error(NotASlot "tpl/t") -> ()
              | other -> failtestf "expected NotASlot, got %A" other

          testCase "totality — rejected (never run) when the OUTER carries an unbounded repeat (Fork 1)"
          <| fun _ ->
              let outer =
                  RNode.node
                      "root"
                      "doc"
                      [ RNode.hole "r" "region" "rep" (RepeatHole AnyString)
                        RNode.hole "s" "region" "body" (SlotHole(Some "para")) ]

              match Function.composeAcross artw artw id "root/s" (RNode.leaf "p" "para" "x") outer with
              | Error(NonTotal "root/r") -> ()
              | other -> failtestf "expected NonTotal, got %A" other

          testCase "totality — rejected (never run) when the INNER carries an unbounded repeat (Fork 1)"
          <| fun _ ->
              let inner =
                  RNode.node "ir" "para" [ RNode.hole "irr" "region" "rep" (RepeatHole AnyString) ]

              match Function.composeAcross artw artw id "tpl/s" inner (template ()) with
              | Error(NonTotal "ir/irr") -> ()
              | other -> failtestf "expected NonTotal, got %A" other ]

// ---- Phase 49: memoised application (applyMemo / applyMemoComposed) ----

/// A full valid param-set for the reference `template ()`.
let private fullArgs count =
    Map.ofList
        [ "tpl/t", ValueArg "Hello"
          "tpl/c", ValueArg count
          "tpl/s", SlotArg(RNode.leaf "p" "para" "hi") ]

/// The key `applyMemo` stores an application under, read off a memo it was applied to alone.
let private memoKeyOf args fn =
    match Function.applyMemo artw encNode args fn Memo.empty with
    | Ok(_, c) -> c.Entries |> Map.toList |> List.exactlyOne |> fst
    | Error e -> failtestf "unexpected %A" e

/// Thread `applyMemoBounded` over a list of param-sets for the reference `template ()`.
let private applyAllBounded (b: BoundedMemoCache<RNode>) (argSets: Map<string, Arg<RNode>> list) =
    (b, argSets)
    ||> List.fold (fun b args ->
        match Function.applyMemoBounded artw encNode args (template ()) b with
        | Ok(r, b') ->
            Expect.equal
                (Ok r)
                (Function.apply artw args (template ()))
                "a bounded application answers what apply does"

            b'
        | Error e -> failtestf "unexpected %A" e)

/// Thread `applyMemo` over a list of param-sets for the reference `template ()`.
let private applyAllUnbounded (argSets: Map<string, Arg<RNode>> list) =
    (Memo.empty, argSets)
    ||> List.fold (fun c args ->
        match Function.applyMemo artw encNode args (template ()) c with
        | Ok(_, c') -> c'
        | Error e -> failtestf "unexpected %A" e)

[<Tests>]
let boundedMemoTests =
    testList
        "Function.memo.bounded"
        [ testCase "applyMemoBounded: past the bound the least-recently-used entry is evicted; a hit refreshes"
          <| fun _ ->
              let a, b, c = fullArgs "1", fullArgs "2", fullArgs "3"

              let ka, kb, kc =
                  memoKeyOf a (template ()), memoKeyOf b (template ()), memoKeyOf c (template ())

              let m = applyAllBounded (BoundedMemo.empty 2) [ a; b; a; c ]
              Expect.equal (BoundedMemo.byRecency m) [ ka; kc ] "b, used longest ago, was evicted; a's hit kept it"
              Expect.equal (BoundedMemo.count m) 2 "the bound holds"
              Expect.equal (m.Cache.Hits, m.Cache.Misses) (1, 3) "one hit (a), three misses (a, b, c)"
              let m' = applyAllBounded m [ b ]
              Expect.equal m'.Cache.Misses 4 "the evicted application is computed again: a miss"
              Expect.equal (BoundedMemo.byRecency m') [ kc; kb ] "b's re-store evicts a, now the least recent"

          testCase "applyMemoBounded: a bound at least the working set behaves exactly as the unbounded memo"
          <| fun _ ->
              let sets = [ fullArgs "1"; fullArgs "2"; fullArgs "1"; fullArgs "2"; fullArgs "3" ]
              let bounded = applyAllBounded (BoundedMemo.empty 3) sets
              Expect.equal bounded.Cache (applyAllUnbounded sets) "the same entries and the same counters"

          testCase "applyMemoBounded: capacity zero retains nothing (a negative capacity reads as zero)"
          <| fun _ ->
              for cap in [ 0; -3 ] do
                  let m = applyAllBounded (BoundedMemo.empty cap) [ fullArgs "1"; fullArgs "1" ]
                  Expect.equal m.Capacity 0 "the bound"
                  Expect.equal (BoundedMemo.count m) 0 "nothing retained"
                  Expect.equal (m.Cache.Hits, m.Cache.Misses) (0, 2) "every memoisable application computes"

          testCase "applyMemoBounded: a bypassed or refused application uses nothing"
          <| fun _ ->
              let effFn =
                  { template () with
                      Eff =
                          { Host = Pure
                            Determinism = Effect.clock } }

              let a, b = fullArgs "1", fullArgs "2"
              let m = applyAllBounded (BoundedMemo.empty 2) [ a; b ]
              let before = BoundedMemo.byRecency m

              match Function.applyMemoBounded artw encNode a effFn m with
              | Ok(_, m1) ->
                  Expect.equal (BoundedMemo.byRecency m1) before "a bypass moves no recency"
                  Expect.equal m1.Cache.Bypasses 1 "the bypass is counted"

                  match Function.applyMemoBounded artw encNode Map.empty (template ()) m1 with
                  | Error _ -> ()
                  | Ok _ -> failtest "expected a refusal for unbound holes"
              | Error e -> failtestf "unexpected %A" e

          testCase "BoundedMemo.ofCache: carried entries are least recent, in key order, and the bound holds"
          <| fun _ ->
              let snapshot = applyAllUnbounded [ fullArgs "1"; fullArgs "2"; fullArgs "3" ]
              let keys = snapshot.Entries |> Map.toList |> List.map fst
              let m = BoundedMemo.ofCache 2 snapshot
              Expect.equal (BoundedMemo.byRecency m) (List.skip 1 keys) "the least key went first"
              Expect.equal m.Cache.Misses snapshot.Misses "the counters are carried"

              Expect.equal
                  (BoundedMemo.ofCache 8 snapshot).Cache
                  snapshot
                  "under the bound the snapshot is carried whole"

          testCase "BoundedMemo.tryFind / add: a host keyed on its own addresses threads the same bound"
          <| fun _ ->
              let leaf v = RNode.leaf "p" "para" v

              let m =
                  BoundedMemo.empty 2
                  |> BoundedMemo.add "x" (leaf "1")
                  |> BoundedMemo.add "y" (leaf "2")

              match BoundedMemo.tryFind "x" m with
              | Some(t, m1) ->
                  Expect.equal t (leaf "1") "the stored result is served"
                  let m2 = m1 |> BoundedMemo.add "x" (leaf "1b")
                  Expect.equal (BoundedMemo.byRecency m2) [ "y"; "x" ] "re-storing a held key evicts nothing"
                  let m3 = m2 |> BoundedMemo.add "z" (leaf "3")
                  Expect.equal (BoundedMemo.byRecency m3) [ "x"; "z" ] "a new key past the bound evicts y"
                  Expect.isNone (BoundedMemo.tryFind "y" m3) "an evicted key is not served"
                  Expect.equal (m3.Cache.Hits, m3.Cache.Misses) (1, 4) "the same counting applyMemo uses"
              | None -> failtest "a stored key was not served"

          testCase "applyMemoComposedBounded answers what applyMemoComposed answers"
          <| fun _ ->
              let innerFn () =
                  RNode.node "in" "para" [ RNode.hole "iv" "field" "x" (ValueHole AnyString) ]

              let inners v =
                  [ { Slot = "tpl/s"
                      Inner = innerFn ()
                      Args = Map.ofList [ "in/iv", ValueArg v ] } ]

              let outerArgs = Map.ofList [ "tpl/t", ValueArg "Hi"; "tpl/c", ValueArg "3" ]

              let run v (c, b) =
                  match
                      Function.applyMemoComposed artw encNode (inners v) outerArgs (template ()) c,
                      Function.applyMemoComposedBounded artw encNode (inners v) outerArgs (template ()) b
                  with
                  | Ok(r1, c'), Ok(r2, b') ->
                      Expect.equal r2 r1 "the same composed tree"
                      c', b'
                  | other -> failtestf "unexpected %A" other

              let c, b = (Memo.empty, BoundedMemo.empty 1) |> run "a" |> run "b" |> run "a"
              Expect.equal (BoundedMemo.count b) 1 "the bound holds across a composition"
              Expect.isGreaterThan b.Cache.Misses c.Misses "eviction costs re-derivations, never a different tree" ]

[<Tests>]
let memoTests =
    testList
        "Function.memo"
        [ testCase "applyMemo: a miss computes + stores the direct apply, a re-apply is a hit"
          <| fun _ ->
              let args = fullArgs "5"
              let direct = Function.apply artw args (template ())

              match Function.applyMemo artw encNode args (template ()) Memo.empty with
              | Ok(r1, c1) ->
                  Expect.equal (Ok r1) direct "miss returns exactly what apply produces"
                  Expect.equal c1.Misses 1 "one miss"
                  Expect.equal c1.Hits 0 "no hit on the miss"
                  Expect.equal (Memo.count c1) 1 "one entry stored"

                  match Function.applyMemo artw encNode args (template ()) c1 with
                  | Ok(r2, c2) ->
                      Expect.equal r2 r1 "the hit serves the same tree"
                      Expect.equal c2.Hits 1 "the re-apply is a cache hit"
                      Expect.equal (Memo.count c2) 1 "no new entry on a hit"
                  | Error e -> failtestf "unexpected %A" e
              | Error e -> failtestf "unexpected %A" e

          testCase "applyMemo: a changed param-set misses (the original still re-hits)"
          <| fun _ ->
              match Function.applyMemo artw encNode (fullArgs "5") (template ()) Memo.empty with
              | Ok(_, c1) ->
                  match Function.applyMemo artw encNode (fullArgs "6") (template ()) c1 with
                  | Ok(_, c2) ->
                      Expect.equal c2.Misses 2 "the changed param-set is a second miss"
                      Expect.equal c2.Hits 0 "no hit on the changed param-set"

                      match Function.applyMemo artw encNode (fullArgs "5") (template ()) c2 with
                      | Ok(_, c3) -> Expect.equal c3.Hits 1 "the original param-set still re-hits"
                      | Error e -> failtestf "unexpected %A" e
                  | Error e -> failtestf "unexpected %A" e
              | Error e -> failtestf "unexpected %A" e

          testCase "applyMemo: an effecting function is bypassed — computed directly, never cached (Fork 3)"
          <| fun _ ->
              let effFn =
                  { template () with
                      Eff =
                          { Host = Pure
                            Determinism = Effect.clock } }

              let args = fullArgs "5"
              let direct = Function.apply artw args effFn

              match Function.applyMemo artw encNode args effFn Memo.empty with
              | Ok(r1, c1) ->
                  Expect.equal (Ok r1) direct "bypass still returns the correct result"
                  Expect.isTrue (Map.isEmpty c1.Entries) "nothing stored for an effecting function"
                  Expect.equal c1.Bypasses 1 "the bypass is counted"
                  Expect.equal c1.Hits 0 "never a hit"

                  // even a re-apply never serves it from cache
                  match Function.applyMemo artw encNode args effFn c1 with
                  | Ok(_, c2) ->
                      Expect.equal c2.Hits 0 "still never served from cache"
                      Expect.isTrue (Map.isEmpty c2.Entries) "still nothing stored"
                  | Error e -> failtestf "unexpected %A" e
              | Error e -> failtestf "unexpected %A" e

          // Phase 290 — the key is INJECTIVE: the two aliases the bare-join key admitted must miss.
          testCase
              "applyMemo: a value spelling the separator and the next binding is not served the two-binding result (Phase 290)"
          <| fun _ ->
              // `{tpl/c = "5\u0001tpl/s=s…"; tpl/t = …}` spelt, under the bare join the key used
              // until Phase 290, the same pre-image as `{tpl/c = "5"; tpl/s = …; tpl/t = …}` — so a
              // cache holding the latter served its tree for the former, whose own `apply` is a
              // REFUSAL (`tpl/s` is a declared hole left unbound).
              let full = fullArgs "5"

              let forged =
                  full
                  |> Map.remove "tpl/s"
                  |> Map.add
                      "tpl/c"
                      (ValueArg(
                          "5"
                          + Hash.foldSep
                          + "tpl/s=s"
                          + Tree.encodePreimage nodew encNode (RNode.leaf "p" "para" "hi")
                      ))

              match Function.applyMemo artw encNode full (template ()) Memo.empty with
              | Ok(_, c1) ->
                  let direct = Function.apply artw forged (template ())
                  Expect.isError direct "the forged set is refused by apply — a hole is unbound"

                  match Function.applyMemo artw encNode forged (template ()) c1 with
                  | Ok(_, _) -> failtest "the forged set was SERVED from the cache"
                  | Error e -> Expect.equal direct (Error e) "applyMemo answers exactly what apply answers"
              | Error e -> failtestf "unexpected %A" e

          testCase "applyMemo: two functions one MoveNode apart — one preorder — key distinctly (Phase 290)"
          <| fun _ ->
              // `MoveNode(s, c)` re-nests the slot hole under the count hole: the preorder is
              // unchanged (tpl, t, c, s), so under the arity-free fold both functions had ONE
              // `encodeHash` and one memo key — and the moved hole's address changed, so the cached
              // result of the first is the wrong answer for the second (whose own `apply` refuses
              // `tpl/s` as an unknown address).
              let flat = template ()

              let nested =
                  match Ops.apply Policy.none (OpScope.plain nodew idw) (MoveNode("s", "c")) flat with
                  | Ok t -> t
                  | Error e -> failtestf "the move was refused: %A" e

              Expect.equal
                  (Tree.preorder nodew nested |> List.map _.Id)
                  (Tree.preorder nodew flat |> List.map _.Id)
                  "the premise: one preorder"

              Expect.notEqual
                  (Tree.encodeHash nodew encNode flat)
                  (Tree.encodeHash nodew encNode nested)
                  "distinct digests"

              let args = fullArgs "5"

              match Function.applyMemo artw encNode args flat Memo.empty with
              | Ok(_, c1) ->
                  let direct = Function.apply artw args nested
                  Expect.isError direct "the moved hole's address is unknown to the nested function"

                  match Function.applyMemo artw encNode args nested c1 with
                  | Ok(_, _) -> failtest "the nested function was SERVED the flat function's tree"
                  | Error e -> Expect.equal direct (Error e) "applyMemo answers exactly what apply answers"
              | Error e -> failtestf "unexpected %A" e

          // subtree-level memo: a single-hole edit re-derives only the affected path.
          testCase "applyMemoComposed: editing only the OUTER hole reuses the unchanged inner (a hit)"
          <| fun _ ->
              let innerFn () =
                  RNode.node "in" "para" [ RNode.hole "iv" "field" "x" (ValueHole AnyString) ]

              let innerArgs = Map.ofList [ "in/iv", ValueArg "deep" ]

              let inners () =
                  [ { Slot = "tpl/s"
                      Inner = innerFn ()
                      Args = innerArgs } ]

              let outerArgs c =
                  Map.ofList [ "tpl/t", ValueArg "Hi"; "tpl/c", ValueArg c ]

              match Function.applyMemoComposed artw encNode (inners ()) (outerArgs "3") (template ()) Memo.empty with
              | Ok(r1, c1) ->
                  Expect.equal c1.Misses 2 "first run: inner + outer both miss"
                  Expect.equal c1.Hits 0 "no hits on the first run"
                  // the inner subtree was wired into the body slot, and bound
                  let bodyKid =
                      Tree.tryFind nodew idw "s" r1
                      |> Option.bind (fun s -> s.Children |> List.tryHead)
                      |> Option.bind (fun inn -> inn.Children |> List.tryHead)
                      |> Option.map _.Value

                  Expect.equal bodyKid (Some "deep") "the inner hole was bound under the slot"

                  // edit ONLY the outer count hole; the inner is unchanged.
                  match Function.applyMemoComposed artw encNode (inners ()) (outerArgs "4") (template ()) c1 with
                  | Ok(_, c2) ->
                      Expect.equal c2.Hits 1 "the unchanged inner sub-function is served from cache"
                      Expect.equal c2.Misses 3 "only the outer (affected path) re-derives"
                  | Error e -> failtestf "unexpected %A" e
              | Error e -> failtestf "unexpected %A" e

          testCase "applyMemoComposed: editing the INNER hole re-derives the affected path (no reuse)"
          <| fun _ ->
              let innerFn () =
                  RNode.node "in" "para" [ RNode.hole "iv" "field" "x" (ValueHole AnyString) ]

              let outerArgs = Map.ofList [ "tpl/t", ValueArg "Hi"; "tpl/c", ValueArg "3" ]

              let innersWith v =
                  [ { Slot = "tpl/s"
                      Inner = innerFn ()
                      Args = Map.ofList [ "in/iv", ValueArg v ] } ]

              match Function.applyMemoComposed artw encNode (innersWith "deep") outerArgs (template ()) Memo.empty with
              | Ok(_, c1) ->
                  match Function.applyMemoComposed artw encNode (innersWith "other") outerArgs (template ()) c1 with
                  | Ok(_, c2) ->
                      Expect.equal c2.Hits c1.Hits "an inner edit yields no cache reuse"
                      Expect.equal c2.Misses 4 "both the inner and the (content-changed) outer re-derive"
                  | Error e -> failtestf "unexpected %A" e
              | Error e -> failtestf "unexpected %A" e

          // ---- Phase 32: Deferred async-result envelope ----

          testCase "Deferred map / bind / toResult behave (Ready lifts; Pending/Failed propagate)"
          <| fun _ ->
              Expect.equal (Deferred.map ((+) 1) (Ready 41)) (Ready 42) "map over Ready"
              Expect.equal (Deferred.map ((+) 1) Pending) Pending "map propagates Pending"
              Expect.equal (Deferred.map ((+) 1) (Failed "x")) (Failed "x") "map propagates Failed"
              Expect.equal (Deferred.bind (fun v -> Ready(v * 2)) (Ready 21)) (Ready 42) "bind over Ready"
              Expect.equal (Deferred.bind (fun v -> Ready(v * 2)) (Failed "e")) (Failed "e") "bind propagates Failed"
              Expect.equal (Deferred.toResult (Ready 7)) (Ok 7) "toResult Ready → Ok"
              Expect.equal (Deferred.toResult (Failed "boom")) (Error "boom") "toResult Failed → Error"
              Expect.equal (Deferred.toResult (Pending: Deferred<int>)) (Error "pending") "toResult Pending → Error"

          testCase "Deferred round-trips the wire for all three cases"
          <| fun _ ->
              let encInt (n: int) : JVal = JInt n

              let decInt =
                  function
                  | JInt i -> Ok i
                  | _ -> Error "not int"

              for d in [ Pending; Ready 99; Failed "nope" ] do
                  match CapabilityCodec.decodeDeferred decInt (CapabilityCodec.encodeDeferred encInt d) with
                  | Ok d2 -> Expect.equal d2 d (sprintf "round-trip %A" d)
                  | Error m -> failtestf "decode failed for %A: %s" d m

          testCase "deferredLaws certify round-trip + combinators + Ready replay (Phase 32)"
          <| fun _ ->
              let results = Conformance.deferredLaws 4242 200
              Expect.equal (List.length results) 3 "round-trip + combinators + replay reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "deferredLaws failed:\n%s" (String.concat "\n" fails)

              Expect.equal (Conformance.deferredLaws 4242 200) results "same seed ⇒ identical report"

          // ---- Phase 35: serializable capability pipeline (capability-DAG) ----

          testCase "CapabilityPipeline type-checks a well-typed DAG and names an ill-typed edge"
          <| fun _ ->
              let prodSig: Signature =
                  { Name = "prod"
                    Holes = []
                    Effect = Effect.pureDeterministic }

              let consSig: Signature =
                  { Name = "cons"
                    Holes =
                      [ { Addr = "x"
                          Name = "x"
                          Kind = ValueHole(IntRange(0, 100))
                          Required = true } ]
                    Effect = Effect.pureDeterministic }

              let reg =
                  CapabilityRegistry.empty
                  |> CapabilityRegistry.register (
                      Capability.create "prod" prodSig BuildTime (Returns.Value(IntRange(0, 100)))
                  )
                  |> Result.bind (
                      CapabilityRegistry.register (
                          Capability.create "cons" consSig BuildTime (Returns.Value(IntRange(0, 100)))
                      )
                  )
                  |> function
                      | Ok r -> CapabilityLookup.ofRegistry r
                      | Error e -> failtestf "registry build failed: %A" e

              let good =
                  { Nodes =
                      [ Invoke("n1", "prod", IntRange(0, 100), [])
                        Invoke("n2", "cons", IntRange(0, 100), [ "x", FromNode "n1" ]) ] }

              Expect.equal (CapabilityPipeline.typeCheck reg good) (Ok()) "well-typed DAG passes"

              // an int arg fed by a string producer
              let bad =
                  { good with
                      Nodes =
                          [ Invoke("n1", "prod", AnyString, [])
                            Invoke("n2", "cons", IntRange(0, 100), [ "x", FromNode "n1" ]) ] }

              match CapabilityPipeline.typeCheck reg bad with
              | Error(PipelineError.EdgeTypeMismatch("n2", "x", "anyString", "int")) -> ()
              | other -> failtestf "expected PipelineError.EdgeTypeMismatch, got %A" other

              // an unregistered capability is default-deny
              let unreg = { Nodes = [ Invoke("n1", "ghost", IntRange(0, 100), []) ] }

              match CapabilityPipeline.typeCheck reg unreg with
              | Error(PipelineError.PipelineNoSuchCapability("ghost", _)) -> ()
              | other -> failtestf "expected PipelineError.PipelineNoSuchCapability, got %A" other

          testCase "CapabilityPipeline round-trips the wire"
          <| fun _ ->
              let p =
                  { Nodes =
                      [ Source("src", "sales-2026", AnyString)
                        Invoke("n1", "load", IntRange(0, 10), [ "p", Literal "3"; "q", FromNode "src" ]) ] }

              match CapabilityPipeline.decode (CapabilityPipeline.encode p) with
              | Ok p2 -> Expect.equal p2 p "pipeline round-trips"
              | Error m -> failtestf "decode failed: %s" m

          testCase "capabilityPipelineLaws certify type-check + round-trip + node replay (Phase 35)"
          <| fun _ ->
              let results = Conformance.capabilityPipelineLaws 4242 200

              Expect.equal
                  (List.length results)
                  8
                  "type-check + round-trip + replay + space relation + soundness + order + checked-first + the call's declared output against its capability's result (Phase 642) reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "capabilityPipelineLaws failed:\n%s" (String.concat "\n" fails)

              Expect.equal (Conformance.capabilityPipelineLaws 4242 200) results "same seed ⇒ identical report"

          testCase "eval walks the DAG resolving FromNode edges; evalFrom reuses clean branches (Phase 62)"
          <| fun _ ->
              let inc =
                  Capability.create
                      "inc"
                      { Name = "inc"
                        Holes =
                          [ { Addr = "x"
                              Name = "x"
                              Kind = ValueHole(IntRange(0, 1000))
                              Required = true } ]
                        Effect = Effect.pureDeterministic }
                      Server
                      (Returns.Value(IntRange(0, 1000)))

              let lookup =
                  CapabilityRegistry.empty
                  |> CapabilityRegistry.register inc
                  |> function
                      | Ok r -> CapabilityLookup.ofRegistry r
                      | Error e -> failtestf "registry build failed: %A" e

              // s1 → a, s2 → b : a change to s1 leaves the s2/b branch clean.
              let p: CapabilityPipeline =
                  { Nodes =
                      [ Source("s1", "r1", IntRange(0, 1000))
                        Source("s2", "r2", IntRange(0, 1000))
                        Invoke("a", "inc", IntRange(0, 1000), [ "x", FromNode "s1" ])
                        Invoke("b", "inc", IntRange(0, 1000), [ "x", FromNode "s2" ]) ] }

              let bodyWith (sv: Map<string, int>) (invoked: ResizeArray<string>) =
                  fun (node: PipelineNode) (args: (string * PipelineArg<int>) list) ->
                      invoked.Add(CapabilityPipeline.nodeId node)

                      match node with
                      | Source(id, _, _) -> Ok(Map.find id sv)
                      | Invoke _ ->
                          Ok(
                              1
                              + (args
                                 |> List.sumBy (fun (_, a) ->
                                     match a with
                                     | FromUpstream v -> v
                                     | LiteralArg s -> int s))
                          )

              match
                  CapabilityPipeline.eval
                      lookup
                      ()
                      []
                      string
                      (bodyWith (Map.ofList [ "s1", 10; "s2", 20 ]) (ResizeArray()))
                      p
              with
              | Error e -> failtestf "eval errored: %A" e
              | Ok prior ->
                  Expect.equal prior (Map.ofList [ "s1", 10; "s2", 20; "a", 11; "b", 21 ]) "full eval resolves edges"

                  // change s1 only → dirty {s1, a}; s2/b reused
                  let incrInvoked = ResizeArray()

                  match
                      CapabilityPipeline.evalFrom
                          lookup
                          ()
                          []
                          string
                          (bodyWith (Map.ofList [ "s1", 100; "s2", 20 ]) incrInvoked)
                          prior
                          (Set.ofList [ "s1" ])
                          p
                  with
                  | Error e -> failtestf "evalFrom errored: %A" e
                  | Ok result ->
                      Expect.equal
                          result
                          (Map.ofList [ "s1", 100; "s2", 20; "a", 101; "b", 21 ])
                          "evalFrom byte-identical to a full eval over the changed inputs"

                      Expect.equal (Set.ofSeq incrInvoked) (Set.ofList [ "s1"; "a" ]) "only the dirty branch re-invoked"

                      Expect.equal
                          (Propagation.dirtyFromChangedIds (CapabilityPipeline.dependencyMap p) (Set.ofList [ "s1" ]))
                          (Set.ofList [ "s1"; "a" ])
                          "the dirty set = changed ∪ dependents"

          testCase "capabilityPipelineIncrementalLaws certify evalFrom ≡ eval + minimal reuse (Phase 62)"
          <| fun _ ->
              let results = Conformance.capabilityPipelineIncrementalLaws 4242 200

              Expect.equal
                  (List.length results)
                  4
                  "byte-identical + minimal + effect-honesty + the Phase 121 node-reuse adequacy guard reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "capabilityPipelineIncrementalLaws failed:\n%s" (String.concat "\n" fails)

              Expect.equal
                  (Conformance.capabilityPipelineIncrementalLaws 4242 200)
                  results
                  "same seed ⇒ identical report"

          // ---- Phase 57: content-pack packaging contract ----

          testCase "ContentPack.load curries + registers each packed function under its narrowed signature"
          <| fun _ ->
              let baseEntry = packBaseEntry ()
              let reg = packBaseReg ()
              // a pack that binds h0 — distributing a partially-applied (curried) artifact-function
              let pf = ContentPack.pack "house-style" (Set.ofList [ "h0" ]) baseEntry

              let manifest =
                  { PackId = "legal-pack"
                    Domain = "legal"
                    PackVersion = 1
                    Functions = [ pf ] }

              match ContentPack.load manifest reg with
              | Ok loaded ->
                  // the narrowed signature is now in the index — findable from the smaller context {h1}
                  let ids =
                      FunctionRegistry.findBySignature
                          Subsumes
                          { ResultType = Some "doc"
                            Available = [ packIntHole "h1" ] }
                          loaded
                      |> List.map _.Capability.Id

                  Expect.contains ids "house-style" "narrowed pack entry findable from the smaller context"
                  Expect.isFalse (List.contains "doc-fn" ids) "un-narrowed base still needs h0 — not findable from {h1}"
                  // FGP 6 — the pack carried no body; the HOST supplies it at dispatch (content stays domain-side)
                  let dispatched =
                      FunctionRegistry.dispatch loaded () None "house-style" [ "h1", "5" ] (fun _ () ->
                          Ready "rendered")

                  Expect.equal
                      dispatched
                      (Ok(Ready "rendered"))
                      "host-supplied body runs; the pack carried only the typed declaration"
              | Error e -> failtestf "load failed: %A" e

          testCase "ContentPack.load refuses a pack pinned to a stale base-signature version (never binds stale)"
          <| fun _ ->
              let baseEntry = packBaseEntry ()
              let reg = packBaseReg ()
              let pf = ContentPack.pack "p" (Set.ofList [ "h0" ]) baseEntry

              let stale =
                  { pf with
                      BaseSignatureVersion = "v-old" }

              let manifest =
                  { PackId = "pk"
                    Domain = "d"
                    PackVersion = 1
                    Functions = [ stale ] }

              match ContentPack.load manifest reg with
              | Error(SignatureVersionMismatch("pk", "doc-fn", "v-old", actual)) ->
                  Expect.equal
                      actual
                      (ContentPack.signatureFingerprint packBaseSig)
                      "actual = the registry's live fingerprint"
              | other -> failtestf "expected SignatureVersionMismatch, got %A" other

          testCase "ContentPack.load default-denies an unknown base function (enumerating the known ids)"
          <| fun _ ->
              let reg = packBaseReg ()

              let ghost =
                  { NewId = "g"
                    BaseId = "ghost"
                    BaseSignatureVersion = "x"
                    BoundNames = Set.empty }

              let manifest =
                  { PackId = "pk"
                    Domain = "d"
                    PackVersion = 1
                    Functions = [ ghost ] }

              match ContentPack.load manifest reg with
              | Error(UnknownBaseFunction("pk", "ghost", known)) ->
                  Expect.contains known "doc-fn" "enumerates the known base ids"
              | other -> failtestf "expected UnknownBaseFunction, got %A" other

          testCase "ContentPack.load surfaces a duplicate registration as PackRegisterFailed"
          <| fun _ ->
              let baseEntry = packBaseEntry ()
              let reg = packBaseReg ()
              // a packed function whose NewId collides with the already-registered base id
              let dup = ContentPack.pack "doc-fn" (Set.ofList [ "h0" ]) baseEntry

              let manifest =
                  { PackId = "pk"
                    Domain = "d"
                    PackVersion = 1
                    Functions = [ dup ] }

              match ContentPack.load manifest reg with
              | Error(PackRegisterFailed("pk", "doc-fn", DuplicateCapability "doc-fn")) -> ()
              | other -> failtestf "expected PackRegisterFailed (DuplicateCapability), got %A" other

          testCase "the packaging contract carries no pack content (FGP 6 — content-free manifest)"
          <| fun _ ->
              // A manifest is fully expressible from ids / hole names / version tags ALONE — no domain node,
              // tree, or payload is constructible into it (PackManifest is non-generic: it has no 'Node type
              // parameter). Authoring the distribution surface never touches a domain type, so the Apache-2.0
              // abstractions package depends on no domain payload.
              let manifest =
                  { PackId = "artist-pack-vol1"
                    Domain = "music"
                    PackVersion = 3
                    Functions =
                      [ { NewId = "swing-feel"
                          BaseId = "groove"
                          BaseSignatureVersion = "abc123"
                          BoundNames = Set.ofList [ "style" ] } ] }

              Expect.equal manifest.Functions.Length 1 "a content pack is just typed partial-application declarations"
              Expect.equal manifest.Domain "music" "carries only metadata — domain tag, ids, hole names, version" ]

// ---- Phase 295: the invocable seams converge ----

let private intEntry (addr: string) (sp: ValueSpace) : SigEntry =
    { Addr = addr
      Name = addr
      Kind = ValueHole sp
      Required = true }

/// A capability over `holes`, answering an integer in the range its pipelines declare (Phase 642).
let private capOver (id: string) (holes: SigEntry list) : Capability =
    Capability.create
        id
        { Name = id
          Holes = holes
          Effect = Effect.pureDeterministic }
        Server
        (Returns.Value(IntRange(0, 100)))

[<Tests>]
let convergenceTests =
    testList
        "Function.convergence (Phase 295)"
        [ testCase "Space.subsumes compares bounds, widens int into float, and keeps trees apart"
          <| fun _ ->
              Expect.isFalse (Space.subsumes (IntRange(0, 10)) (IntRange(0, 1000))) "a wider int range does not fit"
              Expect.isTrue (Space.subsumes (IntRange(0, 1000)) (IntRange(0, 10))) "a narrower one does"
              Expect.isTrue (Space.subsumes (FloatRange(0.0, 10.0)) (IntRange(0, 5))) "int widens into float"
              Expect.isFalse (Space.subsumes (IntRange(0, 10)) (FloatRange(0.0, 5.0))) "float never narrows to int"
              Expect.isTrue (Space.subsumes (Enum [ "a"; "b" ]) (Enum [ "a" ])) "an enum subset fits"
              Expect.isTrue (Space.subsumes (StringLen(1, 3)) (Enum [ "ab" ])) "a bounded enum fits a length"
              Expect.isTrue (Space.subsumes AnyString (IntRange(0, 5))) "AnyString tops the scalars"
              Expect.isFalse (Space.subsumes AnyString (SlotTree None)) "no scalar space admits a tree"
              Expect.isTrue (Space.subsumes (SlotTree None) (SlotTree(Some "para"))) "an open slot admits any kind"
              Expect.isFalse (Space.subsumes (SlotTree(Some "table")) (SlotTree(Some "para"))) "a kind is a kind"

          testCase "a numeric argument is read strictly and has one canonical spelling"
          <| fun _ ->
              Expect.isFalse (Space.validate (IntRange(0, 10)) " 5") "leading white space refused"
              Expect.isFalse (Space.validate (IntRange(0, 10)) "+5") "a + sign refused"
              Expect.equal (Space.canonical (IntRange(0, 10)) "05") (Some "5") "leading zeros read, written short"
              Expect.equal (Space.canonical (FloatRange(0.0, 10.0)) "1.50") (Some "1.5") "the canonical float layout"
              Expect.isFalse (Space.validate (FloatRange(0.0, 10.0)) ".5") "a bare fraction refused"
              Expect.isFalse (Space.validate (FloatRange(-1e300, 1e300)) "Infinity") "Infinity refused"

              let c = capOver "k" [ intEntry "n" (IntRange(0, 10)) ]

              Expect.equal
                  (Capability.invocationKey c [ "n", "05" ])
                  (Capability.invocationKey c [ "n", "5" ])
                  "one value, one capture key"

          testCase "a bounded repeat is Required, and strict apply and validateArgs both demand it"
          <| fun _ ->
              let tree =
                  RNode.node "root" "doc" [ RNode.hole "r" "region" "rep" (RepeatHole(IntRange(0, 5))) ]

              let sg = Function.signature artw "r" tree
              Expect.isTrue (sg.Holes |> List.forall _.Required) "the repeat is required"

              match Function.apply artw Map.empty tree with
              | Error(RequiredHolesUnbound [ _ ]) -> ()
              | other -> failtestf "strict apply should demand the repeat, got %A" other

              match Capability.validateArgs (Capability.create "rep" sg Server (Returns.Value AnyString)) [] with
              | Error(RequiredArgsUnbound [ _ ]) -> ()
              | other -> failtestf "validateArgs should demand the repeat, got %A" other

          testCase "registration refuses a non-total capability, naming the hole"
          <| fun _ ->
              let unbounded =
                  RNode.node "root" "doc" [ RNode.hole "r" "region" "rep" (RepeatHole AnyString) ]

              let cap =
                  Capability.create "u" (Function.signature artw "u" unbounded) Server (Returns.Value AnyString)

              match CapabilityRegistry.register cap CapabilityRegistry.empty with
              | Error(NonTotalCapability("u", [ _ ])) -> ()
              | other -> failtestf "expected NonTotalCapability, got %A" other

              match
                  FunctionRegistry.register
                      (FunctionRegistry.entry
                          { cap with
                              Result = Returns.Value(SlotTree(Some "doc")) })
                      FunctionRegistry.empty
              with
              | Error(NonTotalCapability("u", _)) -> ()
              | other -> failtestf "the function registry should refuse it too, got %A" other

          testCase "compose checks totality on both parts, as composeAcross does"
          <| fun _ ->
              let outer = RNode.node "root" "doc" [ RNode.hole "s" "slot" "body" (SlotHole None) ]

              let inner =
                  RNode.node "ir" "para" [ RNode.hole "irr" "region" "rep" (RepeatHole AnyString) ]

              let slotAddr = (Function.signature artw "o" outer).Holes |> List.head |> _.Addr

              match Function.compose artw slotAddr inner outer with
              | Error(NonTotal _) -> ()
              | other -> failtestf "expected NonTotal, got %A" other

          testCase "a hand-built capability's determinism is its signature's"
          <| fun _ ->
              let sg =
                  { Name = "clocked"
                    Holes = []
                    Effect =
                      { Host = ReadsHost
                        Determinism = Effect.clock } }

              let c =
                  { Id = "clocked"
                    Signature = sg
                    Result = Returns.Nothing
                    Placement = Server }

              Expect.equal c.Determinism Effect.clock "derived from the signature"
              Expect.equal (Capability.determinismTag c) "clock" "and keyed by it"

          // Phase 409: an entry IS its hole kind, so the reader refuses a tag without the member its
          // kind needs, at that member. Before 409 the bare signature reader READ each of these
          // documents (as an entry of no hole kind) and the capability reader refused it only as
          // non-total, `OutOfRange` at `signature.holes` — the go-red, measured against the tree this
          // phase started from, is recorded in DECISIONS.md D139.
          testCase "the capability reader refuses an entry without the member its kind needs, at that member"
          <| fun _ ->
              let entryJson (kind: string) (members: string) =
                  "{\"addr\":\"h\",\"name\":\"h\",\"kind\":\""
                  + kind
                  + "\",\"required\":"
                  + (if kind = "action" then "false" else "true")
                  + members
                  + "}"

              let capJson (entry: string) =
                  CapabilityCodec
                      .encode(capOver "c" [ intEntry "h" (IntRange(0, 3)) ])
                      .Replace(
                          "{\"addr\":\"h\",\"kind\":\"value\",\"name\":\"h\",\"required\":true,\"space\":{\"$type\":\"intRange\",\"max\":3,\"min\":0}}",
                          entry
                      )

              let detailed (text: string) =
                  match CapabilityCodec.decodeDetailedWith ReadPolicy.Lenient text with
                  | Ok _ -> None
                  | Error e -> Some(e.Code, e.Path)

              let at (members: string list) =
                  [ PathSegment.Key "signature"; PathSegment.Key "holes"; PathSegment.Index 0 ]
                  @ (members |> List.map PathSegment.Key)

              // the probe's control: the well-formed entry reads
              Expect.isNone
                  (detailed (capJson (entryJson "value" ",\"space\":{\"$type\":\"intRange\",\"min\":0,\"max\":3}")))
                  "the well-formed entry reads"

              for kind, needed in [ "value", "space"; "repeat", "space"; "action", "actionEffect" ] do
                  let doc = capJson (entryJson kind "")
                  Expect.notEqual doc (CapabilityCodec.encode (capOver "c" [ intEntry "h" (IntRange(0, 3)) ])) "probed"

                  Expect.equal
                      (detailed doc)
                      (Some(DecodeCode.MissingField, at [ needed ]))
                      (kind + ": refused MissingField at the member its kind needs")

                  // the bare signature reader refuses it too: it ran no totality check, so it read it
                  match Decoder.tryMember "signature" (Json.parse doc |> Result.defaultWith failwith) with
                  | Some sj ->
                      Expect.isError (CapabilityCodec.signatureOf sj) (kind + ": the signature reader refuses it")
                  | None -> failtest "the probe carries a signature"

              // a slot needs no member: an unconstrained slot reads, its space the tree of any kind
              match CapabilityCodec.decode (capJson (entryJson "slot" "")) with
              | Ok c ->
                  Expect.equal (c.Signature.Holes |> List.map _.Kind) [ SlotHole None ] "an unconstrained slot"
                  Expect.equal (c.Signature.Holes |> List.map _.Space) [ Some(SlotTree None) ] "its derived space"
              | Error e -> failtestf "an unconstrained slot was refused: %s" e

          testCase "the capability codec refuses an unknown hole kind; the space reader refuses the descriptor spelling"
          <| fun _ ->
              // Phase 409: no entry carries a tag outside `HoleKind.tags`, so the probe is a document.
              let text = CapabilityCodec.encode (capOver "odd" [ intEntry "n" (IntRange(0, 3)) ])
              let odd = text.Replace("\"kind\":\"value\"", "\"kind\":\"int\"")
              Expect.notEqual odd text "the probe document carries the tag"

              match CapabilityCodec.decodeDetailedWith ReadPolicy.Lenient odd with
              | Error e ->
                  Expect.equal (e.Code, List.last e.Path) (DecodeCode.UnknownTag, PathSegment.Key "kind") "at the kind"
                  Expect.equal e.Expected "one of 'value', 'slot', 'repeat', 'action'" "naming the known kinds"

                  Expect.equal
                      e.Message
                      (DecodeError.sentence e.Code e.Expected "value 'int'")
                      "naming the kind, projected"
              | Ok _ -> failtest "an unknown kind decoded"

              // Phase 405 — ONE reader spelling. The descriptor spelling `toSchema` writes (`"kind"`;
              // a string length as `minLength` / `maxLength`) is refused for every space, by the
              // codec's existing fault: a missing `"$type"`, at `$type`. It is never read. (This is
              // the go-red of the pinning vector it replaces, which read it back.)
              for s in
                  [ IntRange(0, 3)
                    FloatRange(0.5, 1.5)
                    StringLen(1, 4)
                    Enum [ "a"; "b" ]
                    AnyString
                    SlotTree(Some "card")
                    SlotTree None ] do
                  match SpaceCodec.decoder (SpaceCodec.descriptorJson s) with
                  | Ok v -> failtestf "the descriptor spelling of %A was read, as %A" s v
                  | Error e ->
                      Expect.equal e.Code DecodeCode.MissingField (sprintf "%A: refused as a missing tag" s)
                      Expect.equal e.Path [ PathSegment.Key "$type" ] (sprintf "%A: at the tag it names" s)

              Expect.equal
                  (SpaceCodec.decoder (SpaceCodec.toJson (StringLen(1, 4))))
                  (Ok(StringLen(1, 4)))
                  "the document spelling reads back"

          testCase "a pack binding a name that is not a bindable hole is refused UnknownBoundName"
          <| fun _ ->
              let pf = ContentPack.pack "doc-fn.typo" (Set.ofList [ "h9" ]) (packBaseEntry ())

              let manifest =
                  { PackId = "p"
                    Domain = "d"
                    PackVersion = 1
                    Functions = [ pf ] }

              match ContentPack.load manifest (packBaseReg ()) with
              | Error(UnknownBoundName("p", "doc-fn.typo", "h9", [ "h0"; "h1" ])) -> ()
              | other -> failtestf "expected UnknownBoundName, got %A" other

              match FunctionRegistry.narrow "x" (Set.ofList [ "h0" ]) (packBaseEntry ()) with
              | Ok e -> Expect.equal (e.Capability.Signature.Holes |> List.map _.Addr) [ "h1" ] "narrowed"
              | Error e -> failtestf "a bindable hole was refused: %A" e

          testCase "a pipeline refuses a self-edge, a cycle and a forward edge by name, and eval type-checks first"
          <| fun _ ->
              let cons = capOver "cons" [ intEntry "x" (IntRange(0, 100)) ]

              let lookup =
                  FunctionRegistry.empty
                  |> FunctionRegistry.register (FunctionRegistry.entry cons)
                  |> function
                      | Ok r -> CapabilityLookup.ofFunctionRegistry r
                      | Error e -> failtestf "register failed: %A" e

              let check nodes =
                  CapabilityPipeline.typeCheck lookup { Nodes = nodes }

              Expect.equal
                  (check [ Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "a" ]) ])
                  (Error(PipelineError.PipelineCycle("a", [ "a" ])))
                  "self-edge"

              Expect.equal
                  (check
                      [ Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "b" ])
                        Invoke("b", "cons", IntRange(0, 100), [ "x", FromNode "a" ]) ])
                  (Error(PipelineError.PipelineCycle("a", [ "a"; "b" ])))
                  "cycle"

              Expect.equal
                  (check
                      [ Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "s" ])
                        Source("s", "ref", IntRange(0, 100)) ])
                  (Error(PipelineError.PipelineForwardEdge("a", "x", "s")))
                  "forward edge"

              Expect.equal
                  (check [ Invoke("a", "cons", IntRange(0, 100), [ "x", Literal "500" ]) ])
                  (Error(PipelineError.PipelineArgRefused("a", ArgOutOfSpace("x", IntRange(0, 100), "500"))))
                  "an out-of-space literal carries the space and the value"

              Expect.equal
                  (check
                      [ Source("s", "ref", IntRange(0, 1000))
                        Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "s" ]) ])
                  (Error(PipelineError.EdgeTypeMismatch("a", "x", "int", "int")))
                  "a wider producer range does not feed a narrower argument"

              let mutable ran = false

              let body (_: PipelineNode) (_: (string * PipelineArg<int>) list) : Result<int, string> =
                  ran <- true
                  Ok 1

              match
                  CapabilityPipeline.eval
                      lookup
                      ()
                      []
                      string
                      body
                      { Nodes = [ Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "a" ]) ] }
              with
              | Error(PipelineEvalError.EvalIllTyped(PipelineError.PipelineCycle _)) when not ran -> ()
              | other -> failtestf "expected PipelineEvalError.EvalIllTyped before any body, got %A (ran %b)" other ran

              let narrow =
                  { Nodes =
                      [ Source("s", "ref", IntRange(0, 100))
                        Invoke("a", "cons", IntRange(0, 100), [ "x", FromNode "s" ]) ] }

              let overflow (n: PipelineNode) (_: (string * PipelineArg<int>) list) : Result<int, string> =
                  Ok(if CapabilityPipeline.nodeId n = "s" then 500 else 0)

              match CapabilityPipeline.eval lookup () [] string overflow narrow with
              | Error(PipelineEvalError.EvalArgRefused("a", ArgOutOfSpace("x", IntRange(0, 100), "500"))) -> ()
              | other -> failtestf "expected PipelineEvalError.EvalArgRefused, got %A" other

          testCase "Deferred.settled keeps Pending apart from a failure that says pending"
          <| fun _ ->
              Expect.equal (Deferred.settled (Pending: Deferred<int>)) None "pending"
              Expect.equal (Deferred.settled (Failed "pending": Deferred<int>)) (Some(Error "pending")) "failed"
              Expect.equal (Deferred.settled (Ready 3)) (Some(Ok 3)) "ready" ]

// ---- Phase 307: validated declarations on the invocable seams ----

let private entry307 addr kind : SigEntry =
    { Addr = addr
      Name = addr
      Kind = kind
      Required = true }

let private sig307 holes : Signature =
    { Name = "f"
      Holes = holes
      Effect = Effect.pureDeterministic }

let private register307 (holes: SigEntry list) : Result<unit, InvokeError> =
    CapabilityRegistry.register
        (Capability.create "c" (sig307 holes) Server (Returns.Value AnyString))
        CapabilityRegistry.empty
    |> Result.map ignore

let private registerFn307 (holes: SigEntry list) : Result<unit, InvokeError> =
    FunctionRegistry.register
        (FunctionRegistry.entry (Capability.create "c" (sig307 holes) Server (Returns.Value(SlotTree(Some "t")))))
        FunctionRegistry.empty
    |> Result.map ignore

/// The value-hole and repeat-hole declarations the probes built, each with the refusal both
/// registries must give it.
let private probes307: (string * SigEntry list * InvokeError) list =
    [ "an infinite count", [ entry307 "r" (RepeatHole(FloatRange(0.0, infinity))) ], NonTotalCapability("c", [ "r" ])
      "a count past the cap",
      [ entry307 "r" (RepeatHole(IntRange(0, Space.maxRepeatCount + 1))) ],
      NonTotalCapability("c", [ "r" ])
      "a negative count", [ entry307 "r" (RepeatHole(IntRange(-1, 3))) ], NonTotalCapability("c", [ "r" ])
      "an empty int range",
      [ entry307 "n" (ValueHole(IntRange(5, 1))) ],
      IllFormedCapability("c", EmptySpace("n", IntRange(5, 1)))
      "an empty enum", [ entry307 "e" (ValueHole(Enum [])) ], IllFormedCapability("c", EmptySpace("e", Enum []))
      "an empty string length",
      [ entry307 "s" (ValueHole(StringLen(0, -1))) ],
      IllFormedCapability("c", EmptySpace("s", StringLen(0, -1)))
      "a NaN bound", [ entry307 "x" (ValueHole(FloatRange(nan, 1.0))) ], IllFormedCapability("c", NonFiniteBound "x")
      "an infinite bound",
      [ entry307 "x" (ValueHole(FloatRange(-infinity, 1.0))) ],
      IllFormedCapability("c", NonFiniteBound "x")
      "two holes at one address",
      [ entry307 "a" (ValueHole AnyString)
        { entry307 "a" (ValueHole AnyString) with
            Name = "b" } ],
      IllFormedCapability("c", DuplicateHoleAddr "a")
      // Phase 712 (D281): the qualified name is held to the segment grammar and to uniqueness
      "a hole name holding a space",
      [ { entry307 "a" (ValueHole AnyString) with
            Name = "my a" } ],
      IllFormedCapability("c", IllFormedHoleName "my a")
      "two holes with one name",
      [ entry307 "a" (ValueHole AnyString)
        { entry307 "b" (ValueHole AnyString) with
            Name = "a" } ],
      IllFormedCapability("c", DuplicateHoleName "a") ]

/// A capability over one integer hole, for the reader and duplicate checks.
let private intCap307 =
    Capability.create
        "n"
        (sig307 [ entry307 "n" (ValueHole(IntRange(-10, 10))) ])
        Server
        (Returns.Value(IntRange(-10, 10)))

[<Tests>]
let validatedDeclarationTests =
    testList
        "Validated declarations (Phase 307)"
        [ testCase "every probe declaration is refused at registration, by both registries, with a typed reason"
          <| fun _ ->
              for name, holes, expected in probes307 do
                  Expect.equal (register307 holes) (Error expected) (name + ": CapabilityRegistry<unit>")
                  Expect.equal (registerFn307 holes) (Error expected) (name + ": FunctionRegistry<unit>")

          testCase "a declaration fault reads as a sentence naming what is wrong"
          <| fun _ ->
              Expect.stringContains
                  (DeclarationFault.describe (EmptySpace("n", IntRange(5, 1))))
                  "an integer from 5 to 1"
                  "an empty space names its bounds"

              Expect.stringContains (DeclarationFault.describe (DuplicateHoleAddr "a")) "'a'" "the address"
              Expect.stringContains (DeclarationFault.describe (HoleUnderSlot "s")) "'s'" "the slot's node"

              Expect.stringStarts
                  (InvokeError.describe (IllFormedCapability("c", NonFiniteBound "x")))
                  "Refused: the tool 'c' cannot be registered"
                  "inside the registration refusal"

          testCase "Space.wellFormed and Space.isCount say what a space and a count are"
          <| fun _ ->
              Expect.equal (Space.wellFormed (IntRange(1, 1))) (Ok()) "a one-value range"
              Expect.equal (Space.wellFormed (IntRange(2, 1))) (Error SpaceFault.Empty) "an empty range"
              Expect.equal (Space.wellFormed (FloatRange(1.0, nan))) (Error SpaceFault.NonFinite) "NaN"
              Expect.equal (Space.wellFormed (FloatRange(2.0, 1.0))) (Error SpaceFault.Empty) "an empty float range"
              Expect.equal (Space.wellFormed (FloatRange(-1e300, 9.0e15 * 4.0))) (Ok()) "bounds past 2^53"
              Expect.equal (Space.wellFormed AnyString) (Ok()) "any string"
              Expect.isTrue (Space.isCount (IntRange(0, Space.maxRepeatCount))) "the cap is a count"
              Expect.isFalse (Space.isCount (IntRange(0, Space.maxRepeatCount + 1))) "past the cap is not"
              Expect.isFalse (Space.isCount (FloatRange(0.0, 3.0))) "a float range is no count"
              Expect.isFalse (Space.isCount (IntRange(3, 2))) "an empty range counts nothing"

          testCase "a repeat over no count space is non-total, not required, and refused by apply"
          <| fun _ ->
              let art =
                  RNode.node "root" "doc" [ RNode.hole "r" "field" "rows" (RepeatHole(FloatRange(0.0, infinity))) ]

              let sg = Function.signature artw "f" art
              Expect.isFalse (Function.isTotal sg) "not total"
              Expect.isFalse (sg.Holes |> List.forall _.Required) "and not required"

              Expect.equal
                  (Function.apply artw (Map.ofList [ "root/r", ValueArg "1e300" ]) art)
                  (Error(NonTotal "root/r"))
                  "apply refuses it before reading the count"

          testCase "a hole beneath a slot is refused, naming the slot's node"
          <| fun _ ->
              let nested =
                  RNode.node
                      "root"
                      "doc"
                      [ { RNode.hole "s" "region" "body" (SlotHole None) with
                            Children = [ RNode.hole "u" "field" "under" (ValueHole AnyString) ] } ]

              Expect.equal (Function.validate artw nested) (Error(HoleUnderSlot "s")) "the nested hole"
              Expect.equal (Function.validate artw (template ())) (Ok()) "the template is well-formed"

          testCase "compose refuses a result whose inner hole captures an outer address"
          <| fun _ ->
              // The inner tree's hole has the id of an outer hole beside the slot, so after
              // composition two holes share one address — one argument would fill both.
              let inner =
                  RNode.node "body" "para" [ RNode.hole "t" "field" "title" (ValueHole AnyString) ]

              match Function.compose artw "tpl/s" inner (template ()) with
              | Error(IllFormedResult(DuplicateHoleAddr _)) -> ()
              | other -> failtestf "expected IllFormedResult(DuplicateHoleAddr _), got %A" other

          testCase "every registrable capability's JSON Schema renders as valid canonical JSON"
          <| fun _ ->
              let finite = FloatRange(-1e300, 1e300)

              let sg =
                  sig307 [ entry307 "x" (ValueHole finite); entry307 "n" (ValueHole(IntRange(-5, 5))) ]

              Expect.isOk (register307 sg.Holes) "it registers"
              Expect.isOk (Canonical.tryWrite Rendering.CrossHost (Function.toJsonSchema sg)) "and its schema renders"

              let cap = Capability.create "c" sg Server (Returns.Value AnyString)
              Expect.equal (CapabilityCodec.tryEncode cap) (Ok(CapabilityCodec.encode cap)) "tryEncode is encode"

              let bad =
                  Capability.create
                      "c"
                      (sig307 [ entry307 "x" (ValueHole(FloatRange(0.0, infinity))) ])
                      Server
                      (Returns.Value AnyString)

              Expect.isError (CapabilityCodec.tryEncode bad) "a non-finite bound is refused by the guarded encode"

          testCase "the integer reader is the same under every culture; U+2212 is refused everywhere"
          <| fun _ ->
              let saved = System.Globalization.CultureInfo.CurrentCulture

              try
                  for culture in [ "en-US"; "he-IL"; "fa-IR"; "ar-SA"; "sv-SE"; "nb-NO"; "fi-FI" ] do
                      System.Globalization.CultureInfo.CurrentCulture <- System.Globalization.CultureInfo culture
                      Expect.equal (Capability.validateArgs intCap307 [ "n", "-5" ]) (Ok()) (culture + ": -5")

                      Expect.isError
                          (Capability.validateArgs intCap307 [ "n", "\u22125" ])
                          (culture + ": U+2212 is refused")

                      Expect.equal
                          (Capability.typeArgs intCap307 [ "n", "-05" ])
                          (Ok [ "n", IntValue -5 ])
                          (culture + ": the value handed on is the integer")
              finally
                  System.Globalization.CultureInfo.CurrentCulture <- saved

          testCase "an address bound twice is DuplicateArg at every seam that reads an argument list"
          <| fun _ ->
              let args = [ "n", "1"; "n", "2" ]
              Expect.equal (Capability.validateArgs intCap307 args) (Error(DuplicateArg "n")) "validateArgs"
              Expect.equal (Capability.validateArgsAll intCap307 args) (Error [ DuplicateArg "n" ]) "validateArgsAll"

              Expect.isError
                  (CapabilityCodec.decodeInvocation (CapabilityCodec.encodeInvocation "n" args))
                  "decodeInvocation"

              let lookup =
                  CapabilityLookup.ofRegistry (
                      match CapabilityRegistry.register intCap307 CapabilityRegistry.empty with
                      | Ok r -> r
                      | Error e -> failtestf "register: %A" e
                  )

              let p =
                  { Nodes = [ Invoke("i", "n", IntRange(-10, 10), [ "n", Literal "1"; "n", Literal "2" ]) ] }

              Expect.equal
                  (CapabilityPipeline.typeCheck lookup p)
                  (Error(PipelineError.PipelineArgRefused("i", DuplicateArg "n")))
                  "typeCheck"

          testCase "a slot entry is invocable at the tree of its constraint"
          <| fun _ ->
              let slot = entry307 "s" (SlotHole(Some "para"))

              let c = Capability.create "c" (sig307 [ slot ]) Server (Returns.Value AnyString)
              Expect.equal (Capability.validateArgs c [ "s", """{"kind":"para"}""" ]) (Ok()) "a tree of its kind"

              Expect.equal
                  (Capability.validateArgs c [ "s", """{"kind":"heading"}""" ])
                  (Error(ArgOutOfSpace("s", SlotTree(Some "para"), """{"kind":"heading"}""")))
                  "a tree of another kind"

          testCase "the capability decoder checks its $type and refuses an ill-formed signature"
          <| fun _ ->
              let good =
                  Capability.create
                      "c"
                      (sig307 [ entry307 "n" (ValueHole(IntRange(0, 3))) ])
                      Server
                      (Returns.Value AnyString)

              let text = CapabilityCodec.encode good
              Expect.equal (CapabilityCodec.decode text) (Ok good) "round trip"

              Expect.isError
                  (CapabilityCodec.decode (text.Replace("\"$type\":\"capability\"", "\"$type\":\"invocation\"")))
                  "another document type"

              Expect.isError (CapabilityCodec.decode (text.Replace("\"$type\":\"capability\",", ""))) "no document type"

              let empty = text.Replace("\"max\":3,\"min\":0", "\"max\":0,\"min\":3")
              Expect.notEqual empty text "the probe edited the bounds"
              Expect.isError (CapabilityCodec.decode empty) "an empty range is refused on read"

          testCase "strict apply refuses an open slot argument; curry accepts it"
          <| fun _ ->
              let openTree =
                  RNode.node "in" "para" [ RNode.hole "o" "field" "o" (ValueHole AnyString) ]

              let args =
                  Map.ofList [ "tpl/t", ValueArg "x"; "tpl/c", ValueArg "3"; "tpl/s", SlotArg openTree ]

              Expect.equal (Function.apply artw args (template ())) (Error(SlotArgOpen("tpl/s", [ "in/o" ]))) "apply"

              Expect.isOk (Function.curry artw args (template ())) "curry"
              Expect.isTrue (Function.isClosed artw (RNode.leaf "in" "para" "z")) "a leaf is closed"
              Expect.isFalse (Function.isClosed artw openTree) "a tree with a hole is open"

          testCase "applyMemo and applyMemoComposed agree on the Clock-slot probe: both bypass"
          <| fun _ ->
              let clockLeaf =
                  { RNode.leaf "in" "para" "now" with
                      Eff =
                          { Host = Pure
                            Determinism = Effect.clock } }

              let outerArgs = Map.ofList [ "tpl/t", ValueArg "x"; "tpl/c", ValueArg "3" ]
              let direct = Map.add "tpl/s" (SlotArg clockLeaf) outerArgs

              match Function.applyMemo artw encNode direct (template ()) Memo.empty with
              | Ok(_, c) ->
                  Expect.equal (c.Bypasses, c.Misses, c.Hits) (1, 0, 0) "applyMemo bypasses an effecting slot argument"
              | Error e -> failtestf "applyMemo: %A" e

              match
                  Function.applyMemoComposed
                      artw
                      encNode
                      [ { Slot = "tpl/s"
                          Inner = clockLeaf
                          Args = Map.empty } ]
                      outerArgs
                      (template ())
                      Memo.empty
              with
              | Ok(_, c) -> Expect.equal c.Hits 0 "applyMemoComposed serves nothing from the cache either"
              | Error e -> failtestf "applyMemoComposed: %A" e

          testCase
              "the capability and pipeline keys' bytes are pinned: no journal moved when they came to share Hash.keyedBy"
          <| fun _ ->
              // Recorded from the build before Phase 510 routed the keys through `Hash.keyedBy` (D173).
              let sg: Signature =
                  { Name = "k"
                    Holes = []
                    Effect = Effect.pureDeterministic }

              let cap = Capability.create "k" sg Server (Returns.Value AnyString)

              Expect.equal
                  (Capability.invocationKey cap [ "b", "2"; "a", "x\u0001y\u0010" ])
                  "k#7c9a6e54"
                  "values spelling the separator and the escape"

              Expect.equal (Capability.invocationKey cap []) "k#811c9dc5" "no arguments"

              Expect.equal
                  (CapabilityPipeline.nodeInvocationKey (Source("s1", "data/ref\u0001", AnyString)))
                  "source#s1#064f94ba"
                  "a source"

              Expect.equal
                  (CapabilityPipeline.nodeInvocationKey (
                      Invoke(
                          "n1",
                          "cap.x",
                          AnyString,
                          [ "b", FromNode "s1"
                            "a", Literal "x\u0001y"
                            "a2", Literal "\u0010"
                            "a", Literal "" ]
                      )
                  ))
                  "cap.x#n1#f7055500"
                  "an invoke, its bindings ordered by their encoded pre-image"

              Expect.equal
                  (CapabilityPipeline.nodeInvocationKey (Invoke("n2", "c", AnyString, [])))
                  "c#n2#cb29bce7"
                  "an argument-less invoke"

          testCase
              "dependencyMap is the pipeline's FromNode edges, and its dirty set is Propagation's closure over them (Phases 510, 544)"
          <| fun _ ->
              let p: CapabilityPipeline =
                  { Nodes =
                      [ Source("s1", "r", AnyString)
                        Source("s2", "r", AnyString)
                        Invoke("a", "c", AnyString, [ "x", FromNode "s1"; "y", Literal "1" ])
                        Invoke("b", "c", AnyString, [ "x", FromNode "a"; "y", FromNode "s2" ])
                        Invoke("d", "c", AnyString, [ "x", FromNode "s2" ])
                        // a repeated id carries the union of its nodes' edges, as the copy it replaced did
                        Invoke("d", "c", AnyString, [ "x", FromNode "b" ]) ] }

              let deps =
                  Map.ofList
                      [ "s1", Set.empty
                        "s2", Set.empty
                        "a", Set.singleton "s1"
                        "b", Set.ofList [ "a"; "s2" ]
                        "d", Set.ofList [ "s2"; "b" ] ]

              Expect.equal
                  (CapabilityPipeline.dependencyMap p)
                  deps
                  "the map is each id to the upstreams its FromNode edges name, a repeated id to the union"

              // the closure over it is Propagation's — one name, no forward (Phase 544)
              Expect.equal
                  (Propagation.dirtyFromChangedIds (CapabilityPipeline.dependencyMap p) (Set.singleton "s1"))
                  (Set.ofList [ "s1"; "a"; "b"; "d" ])
                  "s1 reaches a, b and, through b, the second d"

              Expect.equal
                  (Propagation.dirtyFromChangedIds (CapabilityPipeline.dependencyMap p) (Set.ofList [ "a"; "ghost" ]))
                  (Set.ofList [ "a"; "ghost"; "b"; "d" ])
                  "a changed id the map does not hold is dirty and reaches nothing"

          testCase "the node kind leads the pipeline key: a Source and an Invoke never share one"
          <| fun _ ->
              let s = Source("source", "source", AnyString)
              let i = Invoke("source", "source", AnyString, [])
              Expect.notEqual (CapabilityPipeline.nodeInvocationKey s) (CapabilityPipeline.nodeInvocationKey i) "apart"

          testCase "evalFrom refuses a reordered pipeline exactly as eval does"
          <| fun _ ->
              let up = Capability.create "up" (sig307 []) Server (Returns.Value AnyString)

              let down =
                  Capability.create
                      "down"
                      (sig307 [ entry307 "x" (ValueHole AnyString) ])
                      Server
                      (Returns.Value AnyString)

              let lookup =
                  [ up; down ]
                  |> List.fold
                      (fun r c ->
                          match CapabilityRegistry.register c r with
                          | Ok r' -> r'
                          | Error e -> failtestf "register: %A" e)
                      CapabilityRegistry.empty
                  |> CapabilityLookup.ofRegistry

              let reordered =
                  { Nodes =
                      [ Invoke("b", "down", AnyString, [ "x", FromNode "a" ])
                        Invoke("a", "up", AnyString, []) ] }

              let body _ _ = Ok "v"
              let e1 = CapabilityPipeline.eval lookup () [] id body reordered

              let e2 =
                  CapabilityPipeline.evalFrom lookup () [] id body Map.empty (Set.ofList [ "a" ]) reordered

              Expect.isError e1 "eval refuses"
              Expect.equal e2 e1 "evalFrom refuses with the same reason" ]

// ---- Phase 383 — composeAcross checks its result as compose does ----

[<Tests>]
let composeAcrossResultTests =
    testList
        "Function.composeAcross validates its result (Phase 383)"
        [ testCase "a cross-witness composition whose embedded hole captures an outer address is IllFormedResult"
          <| fun _ ->
              // The embedded inner's hole has the id of an outer hole beside the slot, so after the
              // binding two holes share one address — the tree `compose` refuses (Phase 307).
              let inner =
                  RNode.node "body" "para" [ RNode.hole "t" "field" "title" (ValueHole AnyString) ]

              match Function.composeAcross artw artw id "tpl/s" inner (template ()) with
              | Error(IllFormedResult(DuplicateHoleAddr _)) -> ()
              | other -> failtestf "expected IllFormedResult(DuplicateHoleAddr _), got %A" other

              Expect.equal
                  (Function.composeAcross artw artw id "tpl/s" inner (template ()))
                  (Function.compose artw "tpl/s" inner (template ()))
                  "at one witness and the identity embedding, the two compositions agree on the refusal" ]

// ---- Phase 385 — the capability reader runs the registries' whole admission gate ----

[<Tests>]
let readerAdmissionTests =
    testList
        "CapabilityCodec runs the registries' admission gate (Phase 385)"
        [ testCase "a declaration the registries refuse is refused at the reader with the registry's own error"
          <| fun _ ->
              // Every probe the encoder can write (a non-finite bound has no JSON spelling) reaches
              // the reader, and the reader answers exactly the sentence `register` answers.
              let read =
                  [ for name, holes, expected in probes307 do
                        match
                            CapabilityCodec.tryEncode (
                                Capability.create "c" (sig307 holes) Server (Returns.Value AnyString)
                            )
                        with
                        | Error _ -> ()
                        | Ok text ->
                            Expect.equal (register307 holes) (Error expected) (name + ": the registry's refusal")

                            match CapabilityCodec.decodeDetailedWith ReadPolicy.Lenient text with
                            | Error e ->
                                Expect.equal e.Code DecodeCode.OutOfRange (name + ": out of the admitted range")

                                Expect.isTrue
                                    (DecodeError.resolvesIn (Json.parse text |> Result.toOption |> Option.get) e)
                                    (name + ": the path resolves")

                                Expect.equal
                                    e.Message
                                    (DecodeError.sentence e.Code e.Expected (InvokeError.describe expected))
                                    (name + ": the reader's refusal is the registry's, projected")

                                Expect.equal
                                    (CapabilityCodec.decode text)
                                    (Error e.Message)
                                    (name + ": the string form is it")
                            | Ok c -> failtestf "%s: the reader admitted %A" name c

                            yield name ]

              Expect.containsAll
                  read
                  [ "a count past the cap"
                    "a negative count"
                    "two holes at one address"
                    "an empty enum"
                    "a hole name holding a space"
                    "two holes with one name" ]
                  "both halves of the gate — totality and well-formedness — reach the reader"

          testCase "a non-total declaration is NonTotalCapability at the reader, not a well-formedness refusal"
          <| fun _ ->
              let holes = [ entry307 "r" (RepeatHole(IntRange(-1, 3))) ]

              let text =
                  CapabilityCodec.encode (Capability.create "c" (sig307 holes) Server (Returns.Value AnyString))

              match
                  CapabilityCodec.decodeJsonDetailedWith
                      ReadPolicy.Lenient
                      (Json.parse text |> Result.toOption |> Option.get)
              with
              | Error e ->
                  Expect.equal
                      e.Message
                      (DecodeError.sentence e.Code e.Expected (InvokeError.describe (NonTotalCapability("c", [ "r" ]))))
                      "the totality half, projected"

                  Expect.equal e.Path [ PathSegment.Key "signature"; PathSegment.Key "holes" ] "at the holes"
                  Expect.equal e.Code DecodeCode.OutOfRange "out of the admitted range"
              | Ok c -> failtestf "a non-total declaration was read: %A" c

          testCase "an admitted declaration still round-trips"
          <| fun _ ->
              Expect.equal (CapabilityCodec.decode (CapabilityCodec.encode intCap307)) (Ok intCap307) "round trip" ]

// ---------------------------------------------------------------------------
// Phase 528 - the capability-side seam baselines. Every refusal and declaration union the seam
// writes is pinned here by its exact bytes, and every reader by the refusal it answers (through the
// typed `DecodeError` where the reader is typed, its code and path; through the sentence where the
// reader answers a string), so the codecs that replace these hand codecs (fuaran-core#551, derived
// from the IDL) are held to the documents and journals already written. A case added to one of the
// refusal unions without a row here reds `QueryTests`' tag-naming guard.
// ---------------------------------------------------------------------------

/// Every `InvokeError` case (and, through `illFormedCapability`, every `DeclarationFault` case) with
/// the exact document `CapabilityCodec.encodeInvokeError` writes for it.
let internal invokeBaselines528: (InvokeError * string) list =
    [ NoSuchCapability("x", [ "a"; "b" ]), "{\"$type\":\"noSuchCapability\",\"id\":\"x\",\"known\":[\"a\",\"b\"]}"
      DuplicateCapability "x", "{\"$type\":\"duplicateCapability\",\"id\":\"x\"}"
      UnknownArg("a", [ "b"; "c" ]), "{\"$type\":\"unknownArg\",\"declared\":[\"b\",\"c\"],\"name\":\"a\"}"
      ArgOutOfSpace("a", IntRange(-1, 1), "9"),
      "{\"$type\":\"argOutOfSpace\",\"got\":\"9\",\"name\":\"a\",\"space\":{\"$type\":\"intRange\",\"max\":1,\"min\":-1}}"
      RequiredArgsUnbound [ "a"; "b" ], "{\"$type\":\"requiredArgsUnbound\",\"names\":[\"a\",\"b\"]}"
      UninvocableArg "a", "{\"$type\":\"uninvocableArg\",\"name\":\"a\"}"
      BodyFailed "boom", "{\"$type\":\"bodyFailed\",\"reason\":\"boom\"}"
      NonTotalCapability("x", [ "r" ]), "{\"$type\":\"nonTotalCapability\",\"id\":\"x\",\"names\":[\"r\"]}"
      IllFormedCapability("x", EmptySpace("a", Enum [])),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"emptySpace\",\"name\":\"a\",\"space\":{\"$type\":\"enum\",\"values\":[]}},\"id\":\"x\"}"
      IllFormedCapability("x", NonFiniteBound "b"),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"nonFiniteBound\",\"name\":\"b\"},\"id\":\"x\"}"
      IllFormedCapability("x", DuplicateHoleAddr "c"),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"duplicateHoleAddr\",\"addr\":\"c\"},\"id\":\"x\"}"
      IllFormedCapability("x", HoleUnderSlot "n"),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"holeUnderSlot\",\"node\":\"n\"},\"id\":\"x\"}"
      IllFormedCapability("x", EmptyResult(Enum [])),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"emptyResult\",\"space\":{\"$type\":\"enum\",\"values\":[]}},\"id\":\"x\"}"
      IllFormedCapability("x", NonFiniteResult),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"nonFiniteResult\"},\"id\":\"x\"}"
      IllFormedCapability("x", IllFormedHoleName "my a"),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"illFormedHoleName\",\"name\":\"my a\"},\"id\":\"x\"}"
      IllFormedCapability("x", DuplicateHoleName "slotA.x"),
      "{\"$type\":\"illFormedCapability\",\"fault\":{\"$type\":\"duplicateHoleName\",\"name\":\"slotA.x\"},\"id\":\"x\"}"
      DuplicateArg "a", "{\"$type\":\"duplicateArg\",\"name\":\"a\"}"
      PolicyRefused("p", "r", [ "a" ]),
      "{\"$type\":\"policyRefused\",\"allowed\":[\"a\"],\"policy\":\"p\",\"reason\":\"r\"}"
      ApprovalRequired "p", "{\"$type\":\"approvalRequired\",\"policy\":\"p\"}" ]

/// What `CapabilityCodec.decodeInvokeError` answers for malformed documents, sentence for sentence.
let private invokeRefusals528: (string * string) list =
    [ "[]", "expected object, got array"
      "{}", "missing property: $type"
      "{\"$type\":1}", "expected string, got int"
      "{\"$type\":\"nope\"}",
      "unknown $type 'nope'; expected one of 'noSuchCapability', 'duplicateCapability', 'unknownArg', 'argOutOfSpace', 'requiredArgsUnbound', 'uninvocableArg', 'bodyFailed', 'nonTotalCapability', 'illFormedCapability', 'duplicateArg', 'policyRefused', 'approvalRequired'"
      "{\"$type\":\"noSuchCapability\"}", "missing property: id"
      "{\"$type\":\"noSuchCapability\",\"id\":\"x\",\"known\":[1]}", "expected string, got int"
      "{\"$type\":\"argOutOfSpace\",\"name\":\"a\",\"got\":\"g\",\"space\":{\"$type\":\"intRange\",\"min\":\"x\",\"max\":1}}",
      "expected int, got string"
      "{\"$type\":\"illFormedCapability\",\"id\":\"x\",\"fault\":{\"$type\":\"nope\"}}",
      "unknown $type 'nope'; expected one of 'emptySpace', 'nonFiniteBound', 'duplicateHoleAddr', 'holeUnderSlot', 'emptyResult', 'nonFiniteResult', 'illFormedHoleName', 'duplicateHoleName'"
      "{\"$type\":\"illFormedCapability\",\"id\":\"x\",\"fault\":{\"$type\":\"holeUnderSlot\"}}",
      "missing property: node"
      "{\"$type\":\"policyRefused\",\"policy\":\"p\",\"reason\":\"r\"}", "missing property: allowed"
      "{\"$type\":\"queryPolicyRefused\",\"allowed\":[],\"policy\":\"p\",\"reason\":\"r\"}",
      "unknown $type 'queryPolicyRefused'; expected one of 'noSuchCapability', 'duplicateCapability', 'unknownArg', 'argOutOfSpace', 'requiredArgsUnbound', 'uninvocableArg', 'bodyFailed', 'nonTotalCapability', 'illFormedCapability', 'duplicateArg', 'policyRefused', 'approvalRequired'" ]

/// Every `Placement` case with the `placement` member a capability declaration writes for it.
let private placementBaselines528: (Placement * string) list =
    [ BuildTime, "{\"$type\":\"buildTime\"}"
      Server, "{\"$type\":\"server\"}"
      ClientDeclarative, "{\"$type\":\"clientDeclarative\"}"
      ClientIsland Pyodide, "{\"$type\":\"clientIsland\",\"island\":\"pyodide\"}"
      ClientIsland Fable, "{\"$type\":\"clientIsland\",\"island\":\"fable\"}"
      ClientIsland Js, "{\"$type\":\"clientIsland\",\"island\":\"js\"}"
      Precomputed, "{\"$type\":\"precomputed\"}" ]

/// The declaration every placement refusal below is planted into, at its `placement` member.
let private placementHost528 =
    "{\"$type\":\"capability\",\"determinism\":\"deterministic\",\"id\":\"c\",\"placement\":{\"$type\":\"server\"},\"result\":{\"$type\":\"nothing\"},\"signature\":{\"effect\":{\"determinism\":\"deterministic\",\"host\":\"pure\"},\"holes\":[],\"name\":\"c\"}}"

/// A planted `placement`, then the typed refusal under `Lenient` and under `Strict`, rendered as
/// code, path and sentence (`DecodeError.render`).
let private placementRefusals528: (string * string * string) list =
    [ "{\"$type\":\"moon\"}",
      "UnknownTag at $[\"placement\"][\"$type\"]: unknown $type 'moon'; expected one of 'buildTime', 'server', 'clientDeclarative', 'precomputed', 'clientIsland'",
      "UnknownTag at $[\"placement\"][\"$type\"]: unknown $type 'moon'; expected one of 'buildTime', 'server', 'clientDeclarative', 'precomputed', 'clientIsland'"
      "{\"$type\":\"clientIsland\"}",
      "MissingField at $[\"placement\"][\"island\"]: missing property: island",
      "MissingField at $[\"placement\"][\"island\"]: missing property: island"
      "{\"$type\":\"clientIsland\",\"island\":\"lua\"}",
      "UnknownTag at $[\"placement\"][\"island\"]: unknown case 'lua' of enum 'IslandKind'; expected one of 'pyodide', 'fable', 'js'",
      "UnknownTag at $[\"placement\"][\"island\"]: unknown case 'lua' of enum 'IslandKind'; expected one of 'pyodide', 'fable', 'js'"
      "{\"$type\":\"clientIsland\",\"island\":1}",
      "WrongKind at $[\"placement\"][\"island\"]: expected string, got int",
      "WrongKind at $[\"placement\"][\"island\"]: expected string, got int"
      "{\"$type\":\"server\",\"x\":1}",
      "OK",
      "UndeclaredMember at $[\"placement\"][\"x\"]: undeclared member: 'x'; expected one of the members '$type'"
      "{\"$type\":\"clientIsland\",\"island\":\"js\",\"x\":1}",
      "OK",
      "UndeclaredMember at $[\"placement\"][\"x\"]: undeclared member: 'x'; expected one of the members '$type', 'island'"
      // Phase 551: a tag the union does not declare has no roster, so the strict read of an unknown tag
      // that carries a member answers the lenient read's refusal, `UnknownTag` at `$type`.
      "{\"$type\":\"moon\",\"x\":1}",
      "UnknownTag at $[\"placement\"][\"$type\"]: unknown $type 'moon'; expected one of 'buildTime', 'server', 'clientDeclarative', 'precomputed', 'clientIsland'",
      "UnknownTag at $[\"placement\"][\"$type\"]: unknown $type 'moon'; expected one of 'buildTime', 'server', 'clientDeclarative', 'precomputed', 'clientIsland'"
      "{}",
      "MissingField at $[\"placement\"][\"$type\"]: missing property: $type",
      "MissingField at $[\"placement\"][\"$type\"]: missing property: $type"
      "3",
      "WrongKind at $[\"placement\"]: expected object, got int",
      "WrongKind at $[\"placement\"]: expected object, got int" ]

/// A `Deferred` document, then `decodeDeferred`'s answer and `decodeDeferredWith Strict`'s ("OK" for
/// an accepted document), over a payload reader that takes a string.
let private deferredRefusals528: (string * string * string) list =
    [ "{\"$type\":\"ready\"}", "missing property: value", "missing property: value"
      "{\"$type\":\"ready\",\"value\":1}",
      "out of range: not a string; expected a payload its reader accepts",
      "out of range: not a string; expected a payload its reader accepts"
      "{\"$type\":\"failed\",\"message\":2}", "expected string, got int", "expected string, got int"
      "{\"$type\":\"failed\"}", "missing property: message", "missing property: message"
      "{\"$type\":\"later\"}",
      "unknown $type 'later'; expected one of 'pending', 'ready', 'failed'",
      "unknown $type 'later'; expected one of 'pending', 'ready', 'failed'"
      "{\"$type\":\"pending\",\"x\":1}", "OK", "undeclared member: 'x'; expected one of the members '$type'"
      "{\"$type\":\"ready\",\"value\":\"v\",\"x\":1}",
      "OK",
      "undeclared member: 'x'; expected one of the members '$type', 'value'"
      "[]", "expected object, got array", "expected object, got array" ]

/// A pipeline holding both `PipelineNode` cases and both `ArgSource` cases, as `encode` writes it.
let private pipelineBaseline528 =
    "{\"nodes\":[{\"$type\":\"source\",\"dataRef\":\"ref\",\"id\":\"s\",\"outputType\":{\"$type\":\"intRange\",\"max\":9,\"min\":0}},{\"$type\":\"invoke\",\"args\":[{\"name\":\"a\",\"source\":{\"$type\":\"literal\",\"value\":\"1\"}},{\"name\":\"b\",\"source\":{\"$type\":\"fromNode\",\"node\":\"s\"}}],\"capabilityId\":\"cap\",\"id\":\"i\",\"outputType\":{\"$type\":\"anyString\"}}]}"

/// A pipeline document, then `decodeDetailed`'s refusal (code, path and sentence).
let private pipelineRefusals528: (string * string) list =
    [ "{}", "MissingField at $[\"nodes\"]: missing property: nodes"
      "{\"nodes\":[{\"$type\":\"sink\"}]}",
      "UnknownTag at $[\"nodes\"][0][\"$type\"]: unknown $type 'sink'; expected one of 'source', 'invoke'"
      "{\"nodes\":[{\"$type\":\"source\",\"id\":\"s\",\"dataRef\":\"r\"}]}",
      "MissingField at $[\"nodes\"][0][\"outputType\"]: missing property: outputType"
      "{\"nodes\":[{\"$type\":\"invoke\",\"id\":\"i\",\"capabilityId\":\"c\",\"outputType\":{\"$type\":\"anyString\"},\"args\":[{\"name\":\"a\",\"source\":{\"$type\":\"constant\"}}]}]}",
      "UnknownTag at $[\"nodes\"][0][\"args\"][0][\"source\"][\"$type\"]: unknown $type 'constant'; expected one of 'literal', 'fromNode'"
      "{\"nodes\":[{\"$type\":\"invoke\",\"id\":\"i\",\"capabilityId\":\"c\",\"outputType\":{\"$type\":\"anyString\"},\"args\":[{\"name\":\"a\",\"source\":{\"$type\":\"literal\"}}]}]}",
      "MissingField at $[\"nodes\"][0][\"args\"][0][\"source\"][\"value\"]: missing property: value"
      "{\"nodes\":[{\"$type\":\"invoke\",\"id\":\"i\",\"capabilityId\":\"c\",\"outputType\":{\"$type\":\"anyString\"},\"args\":[{\"name\":\"a\",\"source\":{\"$type\":\"fromNode\",\"nodeId\":3}}]}]}",
      "MissingField at $[\"nodes\"][0][\"args\"][0][\"source\"][\"node\"]: missing property: node" ]

/// A schema delta amending every `FieldChange` case, as `SchemaDeltaCodec.encode` writes it.
let private deltaBaseline528 =
    "{\"added\":[],\"amended\":[{\"member\":\"unit\",\"name\":\"a\",\"to\":\"m\"},{\"from\":\"x\",\"member\":\"label\",\"name\":\"a\"},{\"from\":\"d\",\"member\":\"description\",\"name\":\"a\",\"to\":\"e\"},{\"key\":\"k\",\"member\":\"ext\",\"name\":\"a\",\"to\":\"v\"}],\"order\":[\"a\"],\"removed\":[],\"reordered\":false,\"retyped\":[]}"

/// A delta document, then the `ColumnError` `SchemaDeltaCodec.decode` answers (`%A`, whitespace folded).
let private deltaRefusals528: (string * string) list =
    [ "{\"added\":[],\"amended\":[{\"member\":\"colour\",\"name\":\"a\",\"to\":\"m\"},{\"from\":\"x\",\"member\":\"label\",\"name\":\"a\"},{\"from\":\"d\",\"member\":\"description\",\"name\":\"a\",\"to\":\"e\"},{\"key\":\"k\",\"member\":\"ext\",\"name\":\"a\",\"to\":\"v\"}],\"order\":[\"a\"],\"removed\":[],\"reordered\":false,\"retyped\":[]}",
      "MalformedShape \"amended.member: unknown member 'colour'; expected one of 'unit', 'label', 'description', 'ext'\""
      "{\"added\":[],\"amended\":[{\"member\":\"unit\",\"name\":\"a\",\"to\":\"furlongs per quark\"},{\"from\":\"x\",\"member\":\"label\",\"name\":\"a\"},{\"from\":\"d\",\"member\":\"description\",\"name\":\"a\",\"to\":\"e\"},{\"key\":\"k\",\"member\":\"ext\",\"name\":\"a\",\"to\":\"v\"}],\"order\":[\"a\"],\"removed\":[],\"reordered\":false,\"retyped\":[]}",
      "MalformedShape \"amended.to: out of range: 'furlongs per quark' is not a unit the kit parses; expected a unit the kit parses\""
      "{\"added\":[],\"amended\":[{\"member\":\"unit\",\"name\":\"a\",\"to\":\"m\"},{\"from\":\"x\",\"member\":\"label\",\"name\":\"a\"},{\"from\":\"d\",\"member\":\"description\",\"name\":\"a\",\"to\":\"e\"},{\"key\":7,\"member\":\"ext\",\"name\":\"a\",\"to\":\"v\"}],\"order\":[\"a\"],\"removed\":[],\"reordered\":false,\"retyped\":[]}",
      "MalformedShape \"amended.key: expected string, got int\""
      "{\"added\":[],\"amended\":[{\"member\":\"unit\",\"name\":\"a\",\"to\":\"m\"},{\"from\":1,\"member\":\"label\",\"name\":\"a\"},{\"from\":\"d\",\"member\":\"description\",\"name\":\"a\",\"to\":\"e\"},{\"key\":\"k\",\"member\":\"ext\",\"name\":\"a\",\"to\":\"v\"}],\"order\":[\"a\"],\"removed\":[],\"reordered\":false,\"retyped\":[]}",
      "MalformedShape \"amended.from: expected string, got int\"" ]

/// Every `Rejection` case (both `NestRelation`s) with the exact document `RejectionCodec.render` writes.
let internal rejectionBaselines528: (Rejection<string> * string) list =
    [ Rejection.UnknownNode("t", [ "a"; "b" ]),
      "{\"$type\":\"unknownNode\",\"addressable\":[\"a\",\"b\"],\"target\":\"t\"}"
      DuplicateId "d", "{\"$type\":\"duplicateId\",\"id\":\"d\"}"
      CannotRemoveRoot, "{\"$type\":\"cannotRemoveRoot\"}"
      WouldNestUnderSelf("t", NestRelation.Self),
      "{\"$type\":\"wouldNestUnderSelf\",\"relation\":\"self\",\"target\":\"t\"}"
      WouldNestUnderSelf("t", NestRelation.Descendant),
      "{\"$type\":\"wouldNestUnderSelf\",\"relation\":\"descendant\",\"target\":\"t\"}"
      NotAContainer("t", "k"), "{\"$type\":\"notAContainer\",\"kindTag\":\"k\",\"target\":\"t\"}"
      ReorderMismatch("p", [ "a" ], [ "b" ]),
      "{\"$type\":\"reorderMismatch\",\"expected\":[\"a\"],\"got\":[\"b\"],\"parent\":\"p\"}"
      Rejected("c", "m"), "{\"$type\":\"rejected\",\"code\":\"c\",\"message\":\"m\"}"
      KeyedPosition("t", "h", 2), "{\"$type\":\"keyedPosition\",\"holder\":\"h\",\"slot\":2,\"target\":\"t\"}"
      IllegalChild("c", "ck", "p", "pk", [ "x"; "y" ]),
      "{\"$type\":\"illegalChild\",\"child\":\"c\",\"childKind\":\"ck\",\"legal\":[\"x\",\"y\"],\"parent\":\"p\",\"parentKind\":\"pk\"}"
      StillReferenced("t", [ "r" ]), "{\"$type\":\"stillReferenced\",\"referrers\":[\"r\"],\"target\":\"t\"}"
      RootIdMismatch("a", "b"), "{\"$type\":\"rootIdMismatch\",\"after\":\"b\",\"before\":\"a\"}" ]

/// The capability every journal baseline below dispatches: a `Network` capability over one hole.
let private netCap528 =
    Capability.create
        "net"
        { Name = "net"
          Holes =
            [ { Addr = "n"
                Name = "n"
                Kind = ValueHole(IntRange(0, 9))
                Required = true } ]
          Effect =
            { Host = ReadsHost
              Determinism = Effect.network } }
        Server
        (Returns.Value AnyString)

let private netReg528 =
    CapabilityRegistry.register netCap528 CapabilityRegistry.empty
    |> Result.toOption
    |> Option.get

/// A captured journal as one line per record: seq, key, occurrence, determinism, phase, value, the
/// previous hash and the hash.
let internal journalLines528 (j: KeyedCapture list) : string list =
    j
    |> List.map (fun k ->
        sprintf "%d|%s|%d|%s|%A|%s|%s|%s" k.Seq k.Key k.Occurrence k.Determinism k.Phase k.Value k.PrevHash k.Hash)

/// The journal as it was recorded before Phase 825 bound an attempt to its invocation: every attempt's
/// identity put back to `null` and the chain walked again, so the pins taken before it still say that
/// nothing else a captured dispatch writes has moved. `invocations` are the attempts' pre-images, in
/// order, and each identity is held to its own first.
let internal beforeIdentities825 (invocations: string list) (j: KeyedCapture list) : KeyedCapture list =
    Expect.equal
        (j |> List.filter (fun c -> c.Phase = CapturePhase.Attempted) |> List.map _.Value)
        (invocations |> List.map (fun i -> JsonString.quote (Hash.sha256Hex i)))
        "each attempt carries its invocation's identity"

    j
    |> List.fold
        (fun (prev, acc) c ->
            let bare =
                { c with
                    Value = (if c.Phase = CapturePhase.Attempted then "null" else c.Value)
                    PrevHash = prev }

            let line = KeyedCapture.toJsonl [ bare ]

            let payload =
                line.Substring(0, line.LastIndexOf(",\"prevHash\":", System.StringComparison.Ordinal))
                + "}"

            let hashed =
                { bare with
                    Hash = OpStream.defaultHash prev payload }

            hashed.Hash, hashed :: acc)
        ((match j with
          | c :: _ -> c.PrevHash
          | [] -> ""),
         [])
    |> snd
    |> List.rev

/// The inverse of `journalLines528`: a journal read back from its pinned lines, as a journal written
/// before this phase is read by a replay after it. The value sits between the first five fields and
/// the two hashes, so a value holding `|` reads back whole.
let internal journalOfLines528 (lines: string list) : KeyedCapture list =
    lines
    |> List.map (fun l ->
        let parts = l.Split '|'
        let n = parts.Length

        { Seq = int parts[0]
          Key = parts[1]
          Occurrence = int parts[2]
          Determinism = parts[3]
          Phase =
            match parts[4] with
            | "Attempted" -> CapturePhase.Attempted
            | "Completed" -> CapturePhase.Completed
            | _ -> CapturePhase.Refused
          Value = System.String.Join("|", parts[5 .. n - 3])
          PrevHash = parts[n - 2]
          Hash = parts[n - 1] })

/// The keyed capture journal three dispatches write: a completion (`n = 1`), a body failure
/// (`n = 2`) and an attempt left pending (`n = 3`).
let private capabilityJournal528: string list =
    [ "0|net#6d5af976|0|network|Attempted|null||e2917db8"
      "1|net#6d5af976|0|network|Completed|\"ok\"|e2917db8|fbd5da43"
      "2|net#955d7705|0|network|Attempted|null|fbd5da43|ccd0ca61"
      "3|net#955d7705|0|network|Refused|\"down\"|ccd0ca61|5a78e47d"
      "4|net#b95fee48|0|network|Attempted|null|5a78e47d|fc70fb5b" ]

let private normalised (s: string) =
    System.Text.RegularExpressions.Regex.Replace(s, "\\s+", " ")

let private payload528 (j: JVal) : Result<string, string> =
    match j with
    | JStr s -> Ok s
    | _ -> Error "not a string"

let private answer528 (r: Result<'T, string>) : string =
    match r with
    | Ok _ -> "OK"
    | Error e -> e

[<Tests>]
let seamBaselineTests528 =
    testList
        "Phase 528 - capability-side seam baselines"
        [ testCase "every InvokeError and DeclarationFault case writes its pinned bytes and reads back"
          <| fun _ ->
              for e, doc in invokeBaselines528 do
                  Expect.equal (CapabilityCodec.encodeInvokeError e) doc (sprintf "%A" e)
                  Expect.equal (CapabilityCodec.decodeInvokeError doc) (Ok e) doc

          testCase "the invoke-error reader answers each malformed document as pinned"
          <| fun _ ->
              for doc, refusal in invokeRefusals528 do
                  Expect.equal (CapabilityCodec.decodeInvokeError doc) (Error refusal) doc

          testCase "every Placement case writes its pinned member and reads back"
          <| fun _ ->
              let host = CapabilityCodec.decode placementHost528 |> Result.toOption |> Option.get

              for p, mem in placementBaselines528 do
                  let doc = CapabilityCodec.encode { host with Placement = p }
                  Expect.stringContains doc ("\"placement\":" + mem + ",") (sprintf "%A" p)
                  Expect.equal (CapabilityCodec.decode doc |> Result.map _.Placement) (Ok p) (sprintf "%A" p)

          testCase "a planted placement is refused with its pinned code and path, under both policies"
          <| fun _ ->
              let render policy doc =
                  match CapabilityCodec.decodeDetailedWith policy doc with
                  | Ok _ -> "OK"
                  | Error e -> DecodeError.render e

              for planted, lenient, strict in placementRefusals528 do
                  let doc = placementHost528.Replace("{\"$type\":\"server\"}", planted)
                  Expect.notEqual doc placementHost528 "the plant landed"
                  Expect.equal (render ReadPolicy.Lenient doc) lenient ("lenient " + planted)
                  Expect.equal (render ReadPolicy.Strict doc) strict ("strict " + planted)

          testCase "every Deferred case writes its pinned bytes, and its reader refuses as pinned"
          <| fun _ ->
              for d, doc in
                  [ Pending, "{\"$type\":\"pending\"}"
                    Ready "v", "{\"$type\":\"ready\",\"value\":\"v\"}"
                    Failed "m", "{\"$type\":\"failed\",\"message\":\"m\"}" ] do
                  Expect.equal (CapabilityCodec.encodeDeferred JStr d) doc (sprintf "%A" d)
                  Expect.equal (CapabilityCodec.decodeDeferredWith ReadPolicy.Strict payload528 doc) (Ok d) doc

              for doc, lenient, strict in deferredRefusals528 do
                  Expect.equal (answer528 (CapabilityCodec.decodeDeferred payload528 doc)) lenient ("lenient " + doc)

                  Expect.equal
                      (answer528 (CapabilityCodec.decodeDeferredWith ReadPolicy.Strict payload528 doc))
                      strict
                      ("strict " + doc)

          testCase "a pipeline writes its pinned bytes, and its reader refuses with the pinned code and path"
          <| fun _ ->
              let p =
                  { Nodes =
                      [ Source("s", "ref", IntRange(0, 9))
                        Invoke("i", "cap", AnyString, [ "a", Literal "1"; "b", FromNode "s" ]) ] }

              Expect.equal (CapabilityPipeline.encode p) pipelineBaseline528 "bytes"
              Expect.equal (CapabilityPipeline.decode pipelineBaseline528) (Ok p) "round trip"

              for doc, refusal in pipelineRefusals528 do
                  Expect.equal
                      (CapabilityPipeline.decodeDetailed doc |> Result.mapError DecodeError.render)
                      (Error refusal)
                      doc

          testCase "a schema delta amending every FieldChange case writes its pinned bytes and refuses as pinned"
          <| fun _ ->
              let metre = Unit.parse "m" |> Result.toOption |> Option.get

              let delta =
                  { Added = []
                    Removed = []
                    Retyped = []
                    Reordered = false
                    Order = [ "a" ]
                    Amended =
                      [ "a", FieldChange.Unit(None, Some metre)
                        "a", FieldChange.Label(Some "x", None)
                        "a", FieldChange.Description(Some "d", Some "e")
                        "a", FieldChange.Ext("k", None, Some "v") ] }

              Expect.equal (SchemaDeltaCodec.encode delta) deltaBaseline528 "bytes"
              Expect.equal (SchemaDeltaCodec.decode deltaBaseline528) (Ok delta) "round trip"

              for doc, refusal in deltaRefusals528 do
                  match SchemaDeltaCodec.decode doc with
                  | Ok _ -> failtest ("accepted " + doc)
                  | Error e -> Expect.equal (normalised (sprintf "%A" e)) refusal doc

          testCase "every Rejection case renders its pinned bytes"
          <| fun _ ->
              for r, doc in rejectionBaselines528 do
                  Expect.equal (RejectionCodec.render id r) doc (sprintf "%A" r)

          testCase "the capability seam's captured journal is pinned record for record"
          <| fun _ ->
              let enc (s: string) = "\"" + s + "\""

              let dispatch n body journal =
                  (CapabilityRegistry.dispatchCaptured
                      OpStream.defaultHash
                      enc
                      netReg528
                      ()
                      None
                      "net"
                      [ "n", n ]
                      body
                      journal)
                      .Journal

              let journal =
                  []
                  |> dispatch "1" (fun _ () -> Ready "ok")
                  |> dispatch "2" (fun _ () -> Failed "down")
                  |> dispatch "3" (fun _ () -> Pending)

              let c = CapabilityRegistry.tryFind "net" netReg528 |> Option.get

              let before =
                  journal
                  |> beforeIdentities825 [ for n in [ "1"; "2"; "3" ] -> Capability.invocationPreimage c [ "n", n ] ]

              Expect.equal (journalLines528 before) capabilityJournal528 "all but the identities, byte for byte"

          testCase "a journal written before this phase replays to the same answers and the same refusal"
          <| fun _ ->
              let journal = journalOfLines528 capabilityJournal528
              Expect.equal (journalLines528 journal) capabilityJournal528 "the pinned lines read back"

              let dec (s: string) =
                  match Json.parse s with
                  | Ok(JStr v) -> Ok v
                  | _ -> Error "not a string"

              let replay n =
                  (CapabilityRegistry.dispatchReplayed
                      dec
                      netReg528
                      ()
                      None
                      "net"
                      [ "n", n ]
                      (fun _ () -> Ready "live")
                      Map.empty
                      journal)
                      .Outcome

              Expect.equal (replay "1") (Ok(Ready "ok")) "the completion"
              Expect.equal (replay "2") (Error(ReplayFailure.Refused(BodyFailed "down"))) "the recorded refusal"
              Expect.equal (replay "3") (Ok Pending) "the attempt that never settled"

          testCase "Phase 551: under Strict an undeclared placement member loses to a fault read before it"
          <| fun _ ->
              // The placement's members are policed by its derived strict reader where it is read, after
              // the declaration's `determinism`; so a document wrong at both is refused at `determinism`.
              let doc =
                  placementHost528
                      .Replace(
                          "\"capability\",\"determinism\":\"deterministic\"",
                          "\"capability\",\"determinism\":\"network\""
                      )
                      .Replace("{\"$type\":\"server\"}", "{\"$type\":\"server\",\"x\":1}")

              Expect.notEqual doc placementHost528 "the plants landed"

              Expect.equal
                  (CapabilityCodec.decodeDetailedWith ReadPolicy.Strict doc
                   |> Result.mapError DecodeError.render)
                  (Error
                      "OutOfRange at $[\"determinism\"]: out of range: capability determinism disagrees with signature effect: wire 'network' vs signature 'deterministic'; expected 'deterministic', the signature's determinism")
                  "the earlier-read fault wins" ]

// ---- Phase 712 (D281): a capability invocation binds by the hole's qualified name ----

/// A fragment of kind `kind` holding one value hole named `name`; `id` keeps its node ids distinct
/// from every other use of the fragment.
let private fragOf (id: string) (kind: string) (name: string) (hk: HoleKind) : RNode =
    RNode.node id kind [ RNode.hole (id + "h") "field" name hk ]

/// A signature built from the composed tree, or the test fails naming the composition's refusal.
let private composedSig (name: string) (r: Result<RNode, ApplyError>) : RNode * Signature =
    match r with
    | Ok n -> n, Function.signature artw name n
    | Error e -> failtestf "the composition was refused: %A" e

/// root [ sa: slot `slotA` (kind `frag`); act: action `onDone` ], with a fragment holding `amount`
/// (an integer from 0 to 10) and `body` (a `para` slot) bound into `slotA`.
let private ledger () : RNode * Signature =
    let frag =
        RNode.node
            "fa"
            "frag"
            [ RNode.hole "faAmt" "field" "amount" (ValueHole(IntRange(0, 10)))
              RNode.hole "faTree" "region" "body" (SlotHole(Some "para")) ]

    let outer =
        RNode.node
            "root"
            "doc"
            [ RNode.hole "sa" "region" "slotA" (SlotHole(Some "frag"))
              RNode.hole "act" "button" "onDone" (ActionHole Effect.pureDeterministic) ]

    composedSig "ledger" (Function.compose artw "root/sa" frag outer)

let private capOf (sg: Signature) : Capability =
    Capability.create sg.Name sg Server (Returns.Value AnyString)

let private memberOf (name: string) (j: JVal) : JVal =
    match j with
    | JObj ms ->
        match List.tryFind (fst >> (=) name) ms with
        | Some(_, v) -> v
        | None -> failtestf "no member %s in %A" name j
    | other -> failtestf "not an object: %A" other

/// The names `toJsonSchema` keys a property by, and the names it lists as required.
let private schemaNames (sg: Signature) : string list * string list =
    let schema = Function.toJsonSchema sg

    let props =
        match memberOf "properties" schema with
        | JObj ms -> ms |> List.map fst
        | other -> failtestf "properties is not an object: %A" other

    let required =
        match memberOf "required" schema with
        | JArr xs ->
            xs
            |> List.map (function
                | JStr s -> s
                | other -> failtestf "a required entry is not a string: %A" other)
        | other -> failtestf "required is not an array: %A" other

    props, required

[<Tests>]
let qualifiedNameTests =
    testList
        "Capability arguments by qualified name (Phase 712, D281)"
        [ testCase "a hole composed through a slot is named by the slot, and its address is the artifact's"
          <| fun _ ->
              let _, sg = ledger ()

              Expect.equal
                  (sg.Holes |> List.map (fun h -> h.Name, h.Addr))
                  [ "slotA.amount", "root/sa/fa/faAmt"
                    "slotA.body", "root/sa/fa/faTree"
                    "onDone", "root/act" ]
                  "qualified names, addresses unchanged"

          testCase "every argument refusal names the hole by its qualified name"
          <| fun _ ->
              let c = capOf (snd (ledger ()))
              let declared = [ "slotA.amount"; "slotA.body"; "onDone" ]
              let tree = """{"kind":"para"}"""

              Expect.equal
                  (Capability.validateArgs c [ "slotA.amount", "4"; "slotA.body", tree ])
                  (Ok())
                  "bound by name, admitted"

              Expect.equal
                  (Capability.validateArgs c [ "slotA.amout", "4" ])
                  (Error(UnknownArg("slotA.amout", declared)))
                  "UnknownArg names the stray and every declared name"

              Expect.equal
                  (Capability.validateArgs c [ "slotA.amount", "11"; "slotA.body", tree ])
                  (Error(ArgOutOfSpace("slotA.amount", IntRange(0, 10), "11")))
                  "ArgOutOfSpace names the hole"

              Expect.equal
                  (Capability.validateArgs c [])
                  (Error(RequiredArgsUnbound [ "slotA.amount"; "slotA.body" ]))
                  "RequiredArgsUnbound names the unbound holes"

              Expect.equal
                  (Capability.validateArgs c [ "onDone", "x" ])
                  (Error(UninvocableArg "onDone"))
                  "an action hole is UninvocableArg by name"

              Expect.equal
                  (Capability.validateArgs c [ "slotA.amount", "4"; "slotA.body", "3" ])
                  (Error(UninvocableArg "slotA.body"))
                  "a slot handed no tree is UninvocableArg by name"

              Expect.equal
                  (Capability.validateArgs c [ "slotA.amount", "4"; "slotA.amount", "5" ])
                  (Error(DuplicateArg "slotA.amount"))
                  "DuplicateArg names the repeated name"

              Expect.equal
                  (CapabilityRegistry.register
                      (Capability.create
                          "unbounded"
                          { Name = "unbounded"
                            Holes =
                              [ { Addr = "u/r"
                                  Name = "rows"
                                  Kind = RepeatHole AnyString
                                  Required = false } ]
                            Effect = Effect.pureDeterministic }
                          Server
                          (Returns.Value AnyString))
                      CapabilityRegistry.empty<unit>
                   |> Result.map ignore)
                  (Error(NonTotalCapability("unbounded", [ "rows" ])))
                  "NonTotalCapability names the hole"

          testCase "an invocation keyed by an address is refused UnknownArg naming the qualified names"
          <| fun _ ->
              let c = capOf (snd (ledger ()))

              Expect.equal
                  (Capability.validateArgs c [ "root/sa/fa/faAmt", "4"; "slotA.body", """{"kind":"para"}""" ])
                  (Error(UnknownArg("root/sa/fa/faAmt", [ "slotA.amount"; "slotA.body"; "onDone" ])))
                  "the address is not a key the seam binds by"

          testCase "a repeat hole's count is bound by the repeat hole's qualified name"
          <| fun _ ->
              let outer =
                  RNode.node "root" "doc" [ RNode.hole "sr" "region" "rows" (SlotHole(Some "frag")) ]

              let _, sg =
                  composedSig
                      "rows"
                      (Function.compose artw "root/sr" (fragOf "fr" "frag" "count" (RepeatHole(IntRange(0, 5)))) outer)

              let c = capOf sg
              Expect.equal (sg.Holes |> List.map _.Name) [ "rows.count" ] "one argument, the count"
              Expect.equal (Capability.validateArgs c [ "rows.count", "3" ]) (Ok()) "the count binds by name"

              Expect.equal
                  (Capability.validateArgs c [ "rows.count", "9" ])
                  (Error(ArgOutOfSpace("rows.count", IntRange(0, 5), "9")))
                  "a count outside the space is refused by name"

              Expect.equal
                  (Capability.validateArgs c [])
                  (Error(RequiredArgsUnbound [ "rows.count" ]))
                  "a bounded repeat is required, by name"

          testCase "a slot hole is bound by its name; once composed its holes are slot.inner, and invocable so"
          <| fun _ ->
              let tpl = template ()
              let open' = capOf (Function.signature artw "tpl" tpl)

              Expect.equal
                  (Capability.validateArgs open' [ "title", "Hi"; "count", "3"; "body", """{"kind":"para"}""" ])
                  (Ok())
                  "the slot binds a tree by its name"

              let composed, sg =
                  composedSig "tpl" (Function.compose artw "tpl/s" (fragOf "p" "para" "x" (ValueHole AnyString)) tpl)

              let c = capOf sg
              Expect.equal (sg.Holes |> List.map _.Name) [ "title"; "count"; "body.x" ] "the inner hole is body.x"

              Expect.equal
                  (Capability.validateArgs c [ "title", "Hi"; "count", "3"; "body.x", "v" ])
                  (Ok())
                  "invocable by the qualified name"

              Expect.equal
                  (Capability.validateArgs c [ "title", "Hi"; "count", "3"; "x", "v" ])
                  (Error(UnknownArg("x", [ "title"; "count"; "body.x" ])))
                  "the bare inner name is not a key"

              // a function registry maps each name to its address through the signature, then applies
              let args = [ "title", "Hi"; "count", "3"; "body.x", "v" ]
              let entry = FunctionRegistry.entry c
              let addressed = FunctionRegistry.addressed entry args

              Expect.equal
                  addressed
                  [ "tpl/t", "Hi"; "tpl/c", "3"; "tpl/s/p/ph", "v" ]
                  "re-keyed to addresses in argument order"

              match
                  Function.apply artw (addressed |> List.map (fun (a, v) -> a, ValueArg v) |> Map.ofList) composed
              with
              | Ok r -> Expect.equal (valueOf "ph" r) (Some "v") "the inner hole bound by its address"
              | Error e -> failtestf "apply refused the addressed arguments: %A" e

          testCase "nested composition qualifies a hole by every slot outermost first"
          <| fun _ ->
              let mid =
                  RNode.node "mid" "frag" [ RNode.hole "si" "region" "inner" (SlotHole(Some "leaf")) ]

              let outer =
                  RNode.node "root" "doc" [ RNode.hole "so" "region" "outer" (SlotHole(Some "frag")) ]

              let _, sg =
                  composedSig
                      "nested"
                      (Function.compose artw "mid/si" (fragOf "lf" "leaf" "x" (ValueHole AnyString)) mid
                       |> Result.bind (fun m -> Function.compose artw "root/so" m outer))

              Expect.equal
                  (sg.Holes |> List.map (fun h -> h.Name, h.Addr))
                  [ "outer.inner.x", "root/so/mid/si/lf/lfh" ]
                  "outer.inner.x"

              Expect.equal (Capability.validateArgs (capOf sg) [ "outer.inner.x", "v" ]) (Ok()) "invocable so"

          testCase
              "the admission gate refuses an ill-formed hole name: a space, an empty segment, a '.' a witness writes"
          <| fun _ ->
              let sigOf names =
                  { Name = "s"
                    Holes =
                      names
                      |> List.mapi (fun i n ->
                          { Addr = sprintf "s/h%d" i
                            Name = n
                            Kind = ValueHole AnyString
                            Required = true })
                    Effect = Effect.pureDeterministic }

              for bad in [ "my amount"; ""; ".x"; "x."; "slotA..x"; "amount!"; "naïve" ] do
                  Expect.equal
                      (Signature.validate (sigOf [ "ok"; bad ]))
                      (Error(IllFormedHoleName bad))
                      (sprintf "'%s' is ill-formed" bad)

              Expect.equal (Signature.validate (sigOf [ "slotA.x"; "a_b-9" ])) (Ok()) "well-formed names are admitted"

              Expect.equal
                  (CapabilityRegistry.register (capOf (sigOf [ "my amount" ])) CapabilityRegistry.empty<unit>
                   |> Result.map ignore)
                  (Error(IllFormedCapability("s", IllFormedHoleName "my amount")))
                  "the registry runs the gate"

              // a witness writing a '.' INTO a hole's own name: the joined name reads `a.b`, but it is no
              // slot's `b`, and the artifact gate (which sees the segments) refuses it
              let dotted =
                  RNode.node "root" "doc" [ RNode.hole "h" "field" "a.b" (ValueHole AnyString) ]

              Expect.equal (Function.validate artw dotted) (Error(IllFormedHoleName "a.b")) "a '.' inside a segment"

              let spaced =
                  RNode.node "root" "doc" [ RNode.hole "h" "field" "my amount" (ValueHole AnyString) ]

              Expect.equal (Function.validate artw spaced) (Error(IllFormedHoleName "my amount")) "a space"

              let outer =
                  RNode.node "root" "doc" [ RNode.hole "sa" "region" "slotA" (SlotHole(Some "frag")) ]

              Expect.equal
                  (Function.compose artw "root/sa" (fragOf "f" "frag" "a.b" (ValueHole AnyString)) outer)
                  (Error(IllFormedResult(IllFormedHoleName "slotA.a.b")))
                  "compose refuses a fragment whose hole name holds a '.'"

          testCase "the admission gate refuses two holes with one qualified name, at the second"
          <| fun _ ->
              let sg =
                  { Name = "dup"
                    Holes =
                      [ { Addr = "d/a"
                          Name = "slotA.x"
                          Kind = ValueHole AnyString
                          Required = true }
                        { Addr = "d/b"
                          Name = "slotA.y"
                          Kind = ValueHole AnyString
                          Required = true }
                        { Addr = "d/c"
                          Name = "slotA.x"
                          Kind = ValueHole AnyString
                          Required = true } ]
                    Effect = Effect.pureDeterministic }

              Expect.equal (Signature.validate sg) (Error(DuplicateHoleName "slotA.x")) "DuplicateHoleName"

              Expect.equal
                  (CapabilityRegistry.register (capOf sg) CapabilityRegistry.empty<unit>
                   |> Result.map ignore)
                  (Error(IllFormedCapability("dup", DuplicateHoleName "slotA.x")))
                  "the registry runs the gate"

          testCase "the JSON Schema keys and requires exactly the names an invocation accepts and demands"
          <| fun _ ->
              let repeats =
                  RNode.node
                      "root"
                      "doc"
                      [ RNode.hole "r" "region" "rows" (RepeatHole(IntRange(0, 5)))
                        RNode.hole "u" "region" "extra" (RepeatHole AnyString) ]

              let withAction =
                  RNode.node
                      "root"
                      "doc"
                      [ RNode.hole "n" "field" "n" (ValueHole(IntRange(0, 3)))
                        RNode.hole "go" "button" "onGo" (ActionHole Effect.pureDeterministic) ]

              let signatures =
                  [ Function.signature artw "tpl" (template ())
                    snd (ledger ())
                    Function.signature artw "rows" repeats
                    Function.signature artw "act" withAction
                    snd (
                        composedSig
                            "tpl"
                            (Function.compose artw "tpl/s" (fragOf "p" "para" "x" (ValueHole AnyString)) (template ()))
                    ) ]

              for sg in signatures do
                  let c = capOf sg
                  let props, required = schemaNames sg

                  // a name is ACCEPTED when some value bound to it is not refused as no argument of this
                  // capability (UnknownArg) or as one no value can fill (UninvocableArg)
                  let accepted (name: string) =
                      [ "0"; """{"kind":"para"}""" ]
                      |> List.exists (fun v ->
                          match Capability.validateArgs c [ name, v ] with
                          | Error(UnknownArg _)
                          | Error(UninvocableArg _) -> false
                          | _ -> true)

                  let candidates =
                      (sg.Holes |> List.collect (fun h -> [ h.Name; h.Addr ])) @ [ "nope" ]
                      |> List.distinct

                  Expect.equal
                      (Set.ofList props)
                      (candidates |> List.filter accepted |> Set.ofList)
                      (sprintf "%s: the properties are the accepted names" sg.Name)

                  let demanded =
                      match Capability.validateArgs c [] with
                      | Error(RequiredArgsUnbound names) -> names
                      | Ok() -> []
                      | other -> failtestf "%s: an empty invocation answered %A" sg.Name other

                  Expect.equal required demanded (sprintf "%s: required is what an empty invocation demands" sg.Name)

          testCase "an invocation document keyed by address is refused: no name, and strict names addr undeclared"
          <| fun _ ->
              let old =
                  """{"$type":"invocation","capabilityId":"c","args":[{"addr":"h0","value":"1"}]}"""

              match CapabilityCodec.decodeInvocationDetailedWith ReadPolicy.Lenient old with
              | Error e ->
                  Expect.equal
                      (e.Code, e.Path)
                      (DecodeCode.MissingField, [ PathSegment.Key "args"; PathSegment.Index 0; PathSegment.Key "name" ])
                      "MissingField at args[0].name"
              | Ok r -> failtestf "the old document was read as %A" r

              Expect.isError (CapabilityCodec.decodeInvocation old) "the text reader refuses it too"

              match CapabilityCodec.decodeInvocationDetailedWith ReadPolicy.Strict old with
              | Error e ->
                  Expect.equal
                      (e.Code, e.Path)
                      (DecodeCode.UndeclaredMember,
                       [ PathSegment.Key "args"; PathSegment.Index 0; PathSegment.Key "addr" ])
                      "strict names addr an undeclared member"
              | Ok r -> failtestf "the old document was read as %A" r

              Expect.equal
                  (CapabilityCodec.decodeInvocation
                      """{"$type":"invocation","capabilityId":"c","args":[{"name":"slotA.x","value":"1"}]}""")
                  (Ok("c", [ "slotA.x", "1" ]))
                  "the document keyed by name reads back" ]
