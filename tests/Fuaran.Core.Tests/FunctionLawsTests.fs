module Fuaran.Core.Tests.FunctionLawsTests

// Phase 331 — the tests of the kit's function laws (`FunctionLaws.fs`): composition, memoisation and
// artifact-function verification, moved verbatim from `ConformanceTests.fs`. The in-repo validity
// oracle and the parameter generator they drive stay in `ConformanceTests.fs`.

open Expecto
open Fuaran.Core
open Fuaran.Core.Tests.Reference
open Fuaran.Core.Tests.Reference2
open Fuaran.Core.Tests.Reference.Counter
open Fuaran.Core.Tests.ConformanceTests

[<Tests>]
let functionLawTests =
    testList
        "Conformance"
        [ // Phase 47 — the cross-witness composition laws.
          testCase "compositionLaws certify nested-application + associativity + hygiene + effect-join (Phase 47)"
          <| fun _ ->
              let results = Conformance.compositionLawsAt artw artw id genComposition 4242 200

              Expect.equal
                  (List.length results)
                  4
                  "nested-application + associativity + hygiene + effect-join laws reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "compositionLaws failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism
              Expect.equal
                  (Conformance.compositionLawsAt artw artw id genComposition 4242 200)
                  results
                  "same seed ⇒ identical report"

          // Phase 49 — the memoised-application laws.
          testCase "memoLaws certify equals-direct + param-miss + effecting-bypass + replay-parity (Phase 49)"
          <| fun _ ->
              let results =
                  Conformance.memoLawsAt artw encNode genMemo OpStream.defaultHash 4242 200

              Expect.equal
                  (List.length results)
                  6
                  "equals-direct + param-miss + effecting-bypass + replay-parity + separator-miss (Phase 290) + bounded-parity (Phase 490) laws reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "memoLaws failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism
              Expect.equal
                  (Conformance.memoLawsAt artw encNode genMemo OpStream.defaultHash 4242 200)
                  results
                  "same seed ⇒ identical report"

          // Phase 51 — the cross-witness composition pilot (RNode outer + R2Node inner).
          testCase "compositionPilot certifies composeAcross + applyMemo across two distinct witnesses (Phase 51)"
          <| fun _ ->
              let results =
                  Conformance.compositionPilotAt artw artw2 embedToR encNode encNode2 genComposition2 4242 200

              Expect.equal
                  (List.length results)
                  6
                  "composeAcross (nested + associative + hygiene + effect-join) + applyMemo (sub-fn + composed) reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "compositionPilot failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism
              Expect.equal
                  (Conformance.compositionPilotAt artw artw2 embedToR encNode encNode2 genComposition2 4242 200)
                  results
                  "same seed ⇒ identical report"

          // Phase 53 — the memo audited-effect soundness laws.
          testCase "memoSoundnessLaws certify an under-declared-impure function is bypassed (Phase 53)"
          <| fun _ ->
              // root declares Pure/Deterministic, but the count node secretly observes the clock — the
              // under-declared case the pre-Phase-53 declared-root gate would have wrongly memoised.
              let underDeclared =
                  { RNode.node
                        "ud"
                        "template"
                        [ { RNode.hole "c" "field" "count" (ValueHole(IntRange(0, 5))) with
                              Eff =
                                  { Host = Pure
                                    Determinism = Effect.clock } } ] with
                      Eff = Effect.pureDeterministic }

              let underDeclaredArgs = Map.ofList [ "ud/c", ValueArg "3" ]

              let results =
                  Conformance.memoSoundnessLawsAt artw encNode underDeclared underDeclaredArgs 4242 50

              Expect.equal (List.length results) 2 "gate-distinction + bypass laws reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "memoSoundnessLaws failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism
              Expect.equal
                  (Conformance.memoSoundnessLawsAt artw encNode underDeclared underDeclaredArgs 4242 50)
                  results
                  "same seed ⇒ identical report" ]

/// Phase 348 — the coverage a report must state: `Sampled` with the count actually evaluated when a
/// counterexample stopped the run (its `Iteration + 1`), and the full count otherwise.
let private expectSampled (what: string) (planned: int) (size: int option) (r: FunctionVerifyReport<RNode, string>) =
    let evaluated =
        match r.Counterexample with
        | Some cx -> cx.Iteration + 1
        | None -> planned

    Expect.equal r.Coverage (Sampled(evaluated, size)) what

/// A single-hole template: just a `count` over [lo, hi] — a small finite space for the symbolic mode.
let private countOnly (lo, hi) =
    { RNode.node "ct" "template" [ RNode.hole "c" "field" "count" (ValueHole(IntRange(lo, hi))) ] with
        Eff = Effect.pureDeterministic }

[<Tests>]
let functionVerifyTests =
    testList
        "Conformance.functionVerify"
        [ testCase "a sound function verifies clean; a broken one yields a (param-set, defect) counterexample"
          <| fun _ ->
              let sound =
                  Conformance.verifyFunction artw (tplCount (0, 5)) countReg genParamsFor 4242 200

              Expect.isTrue sound.Verified "count∈[0,5] never violates the ≤5 rule"
              Expect.isNone sound.Counterexample "a sound function has no counterexample"

              let broken =
                  Conformance.verifyFunction artw (tplCount (0, 10)) countReg genParamsFor 4242 200

              Expect.isFalse broken.Verified "count∈[0,10] admits a >5 value — not correct-by-construction"

              match broken.Counterexample with
              | Some cx ->
                  match cx.Defect with
                  | ValidatorRejected ds -> Expect.isNonEmpty ds "the validator's defect travels in the counterexample"
                  | other -> failtestf "expected ValidatorRejected, got %A" other

                  Expect.stringContains
                      (Conformance.renderCounterexample artw cx)
                      "tpl/c"
                      "the rendered counterexample cites the count hole"
              | None -> failtest "a broken function must surface a counterexample"

          testCase "verification is deterministic — same seed ⇒ identical report"
          <| fun _ ->
              let a =
                  Conformance.verifyFunction artw (tplCount (0, 10)) countReg genParamsFor 999 200

              let b =
                  Conformance.verifyFunction artw (tplCount (0, 10)) countReg genParamsFor 999 200

              Expect.equal a b "same seed reproduces the verdict + counterexample"

          testCase "symbolic mode exhaustively covers a small space and reports the coverage (Phase 48)"
          <| fun _ ->
              let sound =
                  Conformance.verifyFunctionSymbolic artw (countOnly (0, 5)) countReg Map.empty 100 7

              Expect.equal sound.Coverage (Exhaustive 6) "6 ints in [0,5], all enumerated"
              Expect.isTrue sound.Verified "every value in [0,5] respects the ≤5 rule"

              let broken =
                  Conformance.verifyFunctionSymbolic artw (countOnly (0, 10)) countReg Map.empty 100 7

              // Phase 348 — the enumeration stops at 6, its seventh case: seven evaluated of eleven, and the
              // report says so. It reported `Exhaustive 11` until then.
              Expect.equal broken.Coverage (Sampled(7, Some 11)) "7 of the 11 ints in [0,10] evaluated, then stopped"
              Expect.isFalse broken.Verified "exhaustive enumeration finds the >5 values"

          testCase "Phase 348 — both verifiers stopped early on one function report the count they evaluated"
          <| fun _ ->
              // The same broken function (a count over [0, 10] under the ≤5 rule) through both
              // verifiers, each stopped by its first counterexample. Until Phase 348 the two reports
              // disagreed about the same kind of run: `verifyFunction` said how many it drew, and
              // `verifyFunctionSymbolic` claimed `Exhaustive 11` after evaluating seven.
              let fn = countOnly (0, 10)
              let sampled = Conformance.verifyFunction artw fn countReg genParamsFor 4242 200
              let symbolic = Conformance.verifyFunctionSymbolic artw fn countReg Map.empty 100 7

              for name, r, size in [ "verifyFunction", sampled, None; "verifyFunctionSymbolic", symbolic, Some 11 ] do
                  match r.Counterexample with
                  | None -> failtestf "%s: the probe needs a run a counterexample stops" name
                  | Some cx ->
                      Expect.equal r.Coverage (Sampled(cx.Iteration + 1, size)) (sprintf "%s: the count evaluated" name)

              match symbolic.Coverage with
              | Exhaustive _ -> failtest "an enumeration stopped early claims no exhaustion"
              | Sampled _ -> ()

              // A stop AT the last case is still every case: [5, 6] fails only at 6, its last value.
              let atLast =
                  Conformance.verifyFunctionSymbolic artw (countOnly (5, 6)) countReg Map.empty 100 7

              Expect.isFalse atLast.Verified "6 breaks the rule"
              Expect.equal atLast.Coverage (Exhaustive 2) "both cases evaluated, so the enumeration was exhaustive"

          testCase "symbolic mode samples a large space with the coverage reported (coverage honesty)"
          <| fun _ ->
              let report =
                  Conformance.verifyFunctionSymbolic artw (countOnly (0, 100000)) countReg Map.empty 50 7

              expectSampled "a sample of the 100,001-value space, the count drawn" 50 (Some 100001) report

          // Phase 297 — the space size is an int64 product that saturates, so a multi-hole space too
          // large for an `int` can neither wrap into an exhaustive enumeration nor be misreported.
          testCase "symbolic mode sizes a multi-hole space without wrapping (Phase 297)"
          <| fun _ ->
              let holes (n: int) (lo, hi) =
                  { RNode.node
                        "mh"
                        "template"
                        [ for k in 1..n -> RNode.hole (sprintf "h%d" k) "field" "count" (ValueHole(IntRange(lo, hi))) ] with
                      Eff = Effect.pureDeterministic }

              // 100^4 = 10^8 fits an int: sampled, and the size reported exactly.
              let fits =
                  Conformance.verifyFunctionSymbolic artw (holes 4 (0, 99)) countReg Map.empty 50 7

              expectSampled "four holes of 100: sampled, the size exact" 50 (Some 100000000) fits

              // 1000^4 = 10^12: as an unchecked `int` product this wrapped to a negative number, which
              // passed `<= maxCases` and materialised the full cartesian product. It samples now, and
              // the size — too large for the report's `int` — is reported unknown, never wrapped.
              let wraps =
                  Conformance.verifyFunctionSymbolic artw (holes 4 (0, 999)) countReg Map.empty 50 7

              expectSampled "four holes of 1,000: sampled, the size unknown" 50 None wraps

              Expect.isFalse wraps.Verified "values above five are drawn, and the validator catches one"

          testCase "a hole over the whole int range is sampled, not refused as an overflowing size (Phase 297)"
          <| fun _ ->
              // `hi - lo + 1` for IntRange(0, Int32.MaxValue) overflowed `int` and read as an empty
              // domain, reporting a false DidNotApply. Sized in int64 it samples, and the ≤5 rule's real
              // counterexample surfaces.
              let report =
                  Conformance.verifyFunctionSymbolic artw (countOnly (0, System.Int32.MaxValue)) countReg Map.empty 50 7

              match report.Counterexample with
              | Some cx ->
                  match cx.Defect with
                  | ValidatorRejected _ -> ()
                  | other -> failtestf "expected the validator's defect, got %A" other
              | None -> failtest "a count over the whole int range must surface a value above five"

          testCase "symbolic mode varies value holes while slots are pinned via fixedArgs"
          <| fun _ ->
              let fixedArgs =
                  Map.ofList [ "tpl/t", ValueArg "T"; "tpl/s", SlotArg(RNode.leaf "p" "para" "x") ]

              let report =
                  Conformance.verifyFunctionSymbolic artw (tplCount (0, 5)) countReg fixedArgs 100 7

              Expect.equal report.Coverage (Exhaustive 6) "only the count hole varies (6 cases)"
              Expect.isTrue report.Verified "clean across the pinned-slot param space"

          testCase "verifyFunction surfaces an undeclared effect as a defect (Fork-3 cross-check)"
          <| fun _ ->
              // a 'pure'-declared template whose count node secretly observes the clock.
              let leaky =
                  { RNode.node
                        "lk"
                        "template"
                        [ { RNode.hole "c" "field" "count" (ValueHole(IntRange(0, 5))) with
                              Eff =
                                  { Host = Pure
                                    Determinism = Effect.clock } } ] with
                      Eff = Effect.pureDeterministic }

              let report = Conformance.verifyFunction artw leaky Validator.empty genParamsFor 1 25

              Expect.isFalse report.Verified "an effect the declaration doesn't cover is a defect"

              match report.Counterexample with
              | Some cx ->
                  match cx.Defect with
                  | EffectObserved(_, observed) ->
                      Expect.equal observed.Determinism Effect.clock "the observed clock effect is named"
                  | other -> failtestf "expected EffectObserved, got %A" other
              | None -> failtest "the effect leak must surface a counterexample"

          testCase "functionVerifyLaws certify sound-clean + broken-fails + determinism (Phase 48)"
          <| fun _ ->
              let results =
                  Conformance.functionVerifyLawsAt
                      artw
                      (tplCount (0, 5))
                      (tplCount (0, 10))
                      countReg
                      genParamsFor
                      777
                      200

              Expect.equal (List.length results) 3 "sound + broken + determinism laws reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "functionVerifyLaws failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism of the kit itself
              Expect.equal
                  (Conformance.functionVerifyLawsAt
                      artw
                      (tplCount (0, 5))
                      (tplCount (0, 10))
                      countReg
                      genParamsFor
                      777
                      200)
                  results
                  "same seed ⇒ identical report"

          // Phase 52 — the verifyFunction contract honesty boundary (effect-class-aware guard).
          testCase
              "verifyHonestyLaws certify stochastic-verifies-on-structure + effect-class-agnostic verdict (Phase 52)"
          <| fun _ ->
              // structurally-identical functions under a chosen effect-determinism axis: sound
              // (count∈[0,5], never violates the ≤5 rule) and broken (count∈[0,10], admits a >5 value).
              let mkSoundDet (d: DeterminismSource) =
                  { tplCount (0, 5) with
                      Eff = { Host = Pure; Determinism = d } }

              let mkBrokenDet (d: DeterminismSource) =
                  { tplCount (0, 10) with
                      Eff = { Host = Pure; Determinism = d } }

              let results =
                  Conformance.verifyHonestyLawsAt artw mkSoundDet mkBrokenDet countReg genParamsFor 777 200

              Expect.equal (List.length results) 2 "stochastic-verifies + effect-class-agnostic laws reported"

              if results |> List.exists (fun r -> not r.Passed) then
                  let fails =
                      results
                      |> List.filter (fun r -> not r.Passed)
                      |> List.map (fun r -> sprintf "%s — %A" r.Law r.Counterexample)

                  failtestf "verifyHonestyLaws failed:\n%s" (String.concat "\n" fails)

              // seed-replay determinism
              Expect.equal
                  (Conformance.verifyHonestyLawsAt artw mkSoundDet mkBrokenDet countReg genParamsFor 777 200)
                  results
                  "same seed ⇒ identical report" ]

// ---- Phase 714 (DECISIONS.md D282) — a model's argument object, read against its signature ----
// The reader did not exist before Phase 714, so its tests cannot be red on the old code (they do not
// compile there). The two schema tests below can: on the old `toJsonSchema` the object carried no
// `additionalProperties` and a slot's property no `kind`. The agreement law is in `capabilityLaws`.

let private hole (name: string) (kind: HoleKind) (required: bool) : SigEntry =
    { Addr = "h-" + name
      Name = name
      Kind = kind
      Required = required }

let private argsSig: Signature =
    { Name = "fill"
      Holes =
        [ hole "count" (ValueHole(IntRange(0, 10))) true
          hole "ratio" (ValueHole(FloatRange(0.0, 1.0))) false
          hole "title" (ValueHole(StringLen(1, 20))) true
          hole "colour" (ValueHole(Enum [ "red"; "green" ])) false
          hole "body" (SlotHole(Some "para")) false
          hole "order" (ValueHole(Document None)) false
          hole "onSave" (ActionHole Effect.pureDeterministic) false ]
      Effect = Effect.pureDeterministic }

let private argsCap = Capability.create "fill" argsSig Server Returns.Nothing

let private refusals (r: Result<'T, DecodeError list>) : (DecodeCode * string) list =
    match r with
    | Ok v -> failtestf "expected refusals, read %A" v
    | Error es -> es |> List.map (fun e -> e.Code, DecodePath.render e.Path)

[<Tests>]
let argumentObjectTests =
    testList
        "CapabilityCodec.decodeArgs"
        [ testCase
              "reads the object toJsonSchema describes into the seam's list, in declaration order and canonical spelling"
          <| fun _ ->
              let read =
                  CapabilityCodec.decodeArgs
                      Rendering.V2
                      argsCap
                      """{"title":"x","order":{"b":1,"a":2},"count":5,"ratio":0.50,"colour":"red","body":{"kind":"para"}}"""

              Expect.equal
                  read
                  (Ok
                      [ "count", "5"
                        "ratio", "0.5"
                        "title", "x"
                        "colour", "red"
                        "body", "{\"kind\":\"para\"}"
                        "order", "{\"a\":2,\"b\":1}" ])
                  "every hole read, each in its space's canonical spelling"

              match read with
              | Ok args ->
                  Expect.equal (Capability.validateArgs argsCap args) (Ok()) "what it reads the seam admits"

                  Expect.equal
                      (Capability.invoke argsCap args (fun () -> Ready 1))
                      (Ok(Ready 1))
                      "and invokes with no conversion by the host"
              | Error _ -> ()

          testCase "a number the schema calls an integer is read as one, and a fractional one is refused"
          <| fun _ ->
              Expect.equal
                  (CapabilityCodec.decodeArgsJson Rendering.V2 argsCap (JObj [ "count", JFloat 5.0; "title", JStr "x" ]))
                  (Ok [ "count", "5"; "title", "x" ])
                  "an integral number is the integer"

              Expect.equal
                  (refusals (
                      CapabilityCodec.decodeArgsJson
                          Rendering.V2
                          argsCap
                          (JObj [ "count", JFloat 5.5; "title", JStr "x" ])
                  ))
                  [ DecodeCode.WrongKind, "$[\"count\"]" ]
                  "a fractional number is no integer"

          testCase "every refusal of the reader, each at the member it is about"
          <| fun _ ->
              let one (el: JVal) =
                  refusals (CapabilityCodec.decodeArgsJson Rendering.V2 argsCap el)

              let base' = [ "count", JInt 1; "title", JStr "x" ]

              Expect.equal
                  (one (JObj(base' @ [ "zz", JInt 0 ])))
                  [ DecodeCode.UndeclaredMember, "$[\"zz\"]" ]
                  "undeclared"

              Expect.equal
                  (one (JObj(base' @ [ "onSave", JStr "handler" ])))
                  [ DecodeCode.UndeclaredMember, "$[\"onSave\"]" ]
                  "an action hole is no property"

              Expect.equal
                  (one (JObj(base' @ [ "count", JInt 2 ])))
                  [ DecodeCode.OutOfRange, "$[\"count\"]" ]
                  "a member given twice, at its second occurrence"

              Expect.equal
                  (one (JObj [ "count", JStr "5"; "title", JStr "x" ]))
                  [ DecodeCode.WrongKind, "$[\"count\"]" ]
                  "a stringified number is another kind"

              Expect.equal
                  (one (JObj [ "count", JInt 11; "title", JStr "x" ]))
                  [ DecodeCode.OutOfRange, "$[\"count\"]" ]
                  "past the upper bound"

              Expect.equal
                  (one (JObj(base' @ [ "body", JStr "{\"kind\":\"para\"}" ])))
                  [ DecodeCode.WrongKind, "$[\"body\"]" ]
                  "a stringified tree is no object"

              Expect.equal
                  (one (JObj(base' @ [ "body", JObj [ "kind", JStr "list" ] ])))
                  [ DecodeCode.OutOfRange, "$[\"body\"]" ]
                  "a tree of another kind than the slot's"

              Expect.equal
                  (one (JObj [ "count", JInt 1 ]))
                  [ DecodeCode.MissingField, "$[\"title\"]" ]
                  "a required hole absent"

              Expect.equal (one (JArr [])) [ DecodeCode.WrongKind, "$" ] "no object"

              Expect.equal
                  (refusals (CapabilityCodec.decodeArgs Rendering.V2 argsCap "{\"count\":"))
                  [ DecodeCode.InvalidJson, "$" ]
                  "text that is not JSON"

              let e =
                  match
                      CapabilityCodec.decodeArgsJson Rendering.V2 argsCap (JObj [ "count", JInt 11; "title", JStr "x" ])
                  with
                  | Error [ e ] -> e
                  | other -> failtestf "expected one refusal, got %A" other

              Expect.equal e.Expected "an integer from 0 to 10" "an out-of-space refusal says what would be accepted"

          testCase "every defect at once: members in authored order, then each hole in declaration order"
          <| fun _ ->
              Expect.equal
                  (refusals (
                      CapabilityCodec.decodeArgsJson
                          Rendering.V2
                          argsCap
                          (JObj [ "ratio", JStr "half"; "zz", JInt 0; "count", JInt 99; "zz", JInt 1 ])
                  ))
                  [ DecodeCode.UndeclaredMember, "$[\"zz\"]"
                    DecodeCode.OutOfRange, "$[\"zz\"]"
                    DecodeCode.OutOfRange, "$[\"count\"]"
                    DecodeCode.WrongKind, "$[\"ratio\"]"
                    DecodeCode.MissingField, "$[\"title\"]" ]
                  "one answer repairs every defect"

          testCase "toJsonSchema refuses an argument naming no data hole (red on the schema before Phase 714)"
          <| fun _ ->
              match Function.toJsonSchema argsSig with
              | JObj members ->
                  Expect.equal
                      (members |> List.tryFind (fun (k, _) -> k = "additionalProperties"))
                      (Some("additionalProperties", JBool false))
                      "the seam refuses an undeclared argument, and the schema says so"
              | other -> failtestf "not an object: %A" other

          testCase "toJsonSchema requires a slot's kind, its constraint (red on the schema before Phase 714)"
          <| fun _ ->
              let json = Json.render (Function.toJsonSchema argsSig)

              Expect.stringContains
                  json
                  "\"body\":{\"type\":\"object\",\"description\":\"slot of kind: para\",\"properties\":{\"kind\":{\"enum\":[\"para\"]}},\"required\":[\"kind\"]}"
                  "an object the seam would refuse is refused by the schema"

          testCase "the argument-object law is among capabilityLaws, and green"
          <| fun _ ->
              let law =
                  Conformance.capabilityLaws 714 100
                  |> List.tryFind (fun r -> r.Law.Contains "a model's argument object")

              match law with
              | Some r -> Expect.isTrue r.Passed (sprintf "%A" r.Counterexample)
              | None -> failtest "the argument-object law is not reported" ]
