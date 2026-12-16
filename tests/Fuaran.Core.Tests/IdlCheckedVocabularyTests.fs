module Fuaran.Core.Tests.IdlCheckedVocabularyTests

open System
open System.Reflection
open Expecto
open Fuaran.Core.Idl
open Fuaran.Core.Idl.Codegen.Types

// ---------------------------------------------------------------------------
// Phase 877 (DECISIONS.md D310) — every generator entry takes a checked vocabulary.
//
// `CheckedIdl` is a vocabulary the declaration check admitted. `Declare.check` is its one constructor,
// defined over `Declare.errors`, so the two answer one analysis. Every entry of `Gen` and `FStarTarget`
// takes one and none takes an `Idl`, so a vocabulary the check refuses has no public route to generated
// text, and the check runs once for a vocabulary however many targets it is generated for.
// ---------------------------------------------------------------------------

/// Every vocabulary the fixtures library commits: each static value of type `Idl` it declares.
let private committed: (string * Idl) list =
    [ for t in typeof<Renders.Render>.Assembly.GetTypes() do
          for p in t.GetProperties(BindingFlags.Static ||| BindingFlags.Public ||| BindingFlags.NonPublic) do
              if p.PropertyType = typeof<Idl> && p.GetIndexParameters().Length = 0 then
                  yield t.FullName + "." + p.Name, p.GetValue null :?> Idl ]

let private kindField (tag: string) (name: string) (change: IdlField -> IdlField) (v: Idl) =
    { v with
        Kinds =
            v.Kinds
            |> List.map (fun k ->
                if k.Tag = tag then
                    { k with
                        Fields = k.Fields |> List.map (fun f -> if f.Name = name then change f else f) }
                else
                    k) }

/// The three vocabularies the check refuses and, before Phase 877, an entry still generated text for:
/// an alias spelt as a key its object already carries, a declared default that is not canonical, and a
/// host-only member that is not typed `TFn`.
let private refused: (string * Idl) list =
    let mini = MiniIdl.miniIdl
    let first = mini.Kinds |> List.find (fun k -> k.Fields.Length >= 2)
    let field = first.Fields.Head
    let other = first.Fields |> List.item 1

    [ "an alias spelt as a key its object carries",
      kindField first.Tag field.Name (fun f -> { f with Aliases = [ other.Name ] }) mini
      "a declared default that is not canonical",
      kindField
          "Place"
          "spot"
          (fun f ->
              { f with
                  Opt = OmitDefault(VRecord [ "t", VStr "b" ]) })
          CanonicalFormHostsIdl.proved
      "a host-only member not typed TFn", kindField first.Tag field.Name (fun f -> { f with Opt = HostOnly }) mini ]

/// The public types of the two assemblies a vocabulary reaches a generator through. The command-line
/// tool's assembly exports its entry point alone.
let private surface: Type list =
    [ typeof<Idl>.Assembly; typeof<VectorModel>.Assembly ]
    |> List.collect (fun a -> a.GetExportedTypes() |> List.ofArray)

let rec private mentions (target: Type) (t: Type) : bool =
    t = target
    || (t.IsArray && mentions target (t.GetElementType()))
    || (t.IsGenericType && t.GetGenericArguments() |> Array.exists (mentions target))

let private publicMethods (t: Type) =
    t.GetMethods(
        BindingFlags.Public
        ||| BindingFlags.Static
        ||| BindingFlags.Instance
        ||| BindingFlags.DeclaredOnly
    )

/// Whether a member's answer carries generated text: a string, or a `Result` whose success value holds one
/// (a module, a schema, or the named schemas of a contract).
let private isText (t: Type) : bool =
    let rec holdsText (t: Type) =
        t = typeof<string>
        || (t.IsGenericType && t.GetGenericArguments() |> Array.exists holdsText)

    if t.IsGenericType && t.GetGenericTypeDefinition() = typedefof<Result<_, _>> then
        holdsText (t.GetGenericArguments().[0])
    else
        holdsText t

[<Tests>]
let tests =
    testList
        "Phase 877 — every generator entry takes a checked vocabulary"
        [ testCase "the check and the fault list are one analysis, on every committed vocabulary and three refused ones"
          <| fun _ ->
              Expect.isGreaterThan committed.Length 20 "the reflection finds the committed vocabularies"

              for name, idl in committed @ refused do
                  match Declare.check idl, Declare.errors idl with
                  | Ok admitted, [] ->
                      Expect.equal admitted.Idl idl (name + ": the admitted vocabulary is the one given")
                  | Error faults, (_ :: _ as errors) ->
                      Expect.equal faults errors (name + ": the check refuses with every fault the list names")
                  | verdict, errors ->
                      failtestf "%s: the check answers %A where the fault list holds %d" name verdict errors.Length

              for name, idl in refused do
                  Expect.isError (Declare.check idl) (name + ": the check refuses it")

          testCase "go-red: a vocabulary the check refuses reaches no entry, which before took it and emitted"
          <| fun _ ->
              // Each of the three emitted through at least one entry at the base tree (the premise record of
              // Phase 877). An `Idl` is not a `CheckedIdl`, so no entry can be handed one: the route that
              // emitted is now the check, which refuses it.
              for name, idl in refused do
                  match Declare.check idl with
                  | Ok admitted -> failtestf "%s: admitted, so %A could reach an entry" name (Gen.fsharpTypes admitted)
                  | Error faults -> Expect.isNonEmpty faults (name + ": refused, naming its faults")

          testCase "no public member that answers generated text takes an Idl, and none takes a type holding one"
          <| fun _ ->
              // Three members of the generator assembly take an `Idl` and answer no generated text: the value
              // hardener, its policy check, and the instance differ.
              let takesIdl =
                  [ for t in surface do
                        for m in publicMethods t do
                            if
                                m.GetParameters()
                                |> Array.exists (fun p -> mentions typeof<Idl> p.ParameterType)
                            then
                                yield t, m ]

              let emitting =
                  takesIdl
                  |> List.filter (fun (t, m) -> t.Assembly = typeof<VectorModel>.Assembly && isText m.ReturnType)
                  |> List.map (fun (t, m) -> t.FullName + "." + m.Name)

              Expect.equal emitting [] "no generator member that answers text takes an Idl"

              let generatorTakesIdl =
                  takesIdl
                  |> List.filter (fun (t, _) -> t.Assembly = typeof<VectorModel>.Assembly)
                  |> List.map (fun (t, m) -> t.FullName + "." + m.Name)
                  |> List.distinct
                  |> List.sort

              Expect.equal
                  generatorTakesIdl
                  [ "Fuaran.Core.Idl.Diff.ofValues"
                    "Fuaran.Core.Idl.Trust.checkHardenPolicy"
                    "Fuaran.Core.Idl.Trust.harden" ]
                  "the generator members that take an Idl are the three that emit no text"

              let holding =
                  [ for t in surface do
                        for p in t.GetProperties() do
                            if t.Assembly <> typeof<Idl>.Assembly && mentions typeof<Idl> p.PropertyType then
                                yield t.FullName + "." + p.Name ]

              Expect.isEmpty holding "no public type of the generator holds an Idl an entry could be handed"

          testCase "the check is the only constructor: no public constructor, copy, creator or setter"
          <| fun _ ->
              let t = typeof<CheckedIdl>

              Expect.isEmpty
                  (t.GetConstructors(BindingFlags.Public ||| BindingFlags.Instance ||| BindingFlags.Static))
                  "no public constructor"

              Expect.isEmpty
                  (t.GetProperties(BindingFlags.Public ||| BindingFlags.Instance ||| BindingFlags.Static)
                   |> Array.filter (fun p -> p.CanWrite || p.Name <> "Idl")
                   |> Array.map _.Name)
                  "one public property, the vocabulary for reading, and it cannot be set"

              Expect.isEmpty
                  (t.GetMethods(BindingFlags.Public ||| BindingFlags.Static ||| BindingFlags.DeclaredOnly)
                   |> Array.map _.Name)
                  "no public static creator on the type"

              // Every public member that answers a `CheckedIdl` reaches it through `Declare.check`: the check
              // itself, the four readers of a vocabulary document, a delta applied to a checked vocabulary, and
              // the vocabulary a contract's types derive (each a new value, checked where it is made).
              let minting =
                  [ for t in surface do
                        for m in publicMethods t do
                            if
                                mentions typeof<CheckedIdl> m.ReturnType
                                && not (m.IsSpecialName && m.Name.StartsWith "get_")
                                && m.DeclaringType <> typeof<CheckedIdl>
                            then
                                yield t.FullName + "." + m.Name ]
                  |> List.distinct
                  |> List.sort

              Expect.equal
                  minting
                  [ "Fuaran.Core.Idl.Artifact.ofJson"
                    "Fuaran.Core.Idl.Artifact.ofJsonDetailed"
                    "Fuaran.Core.Idl.Artifact.parse"
                    "Fuaran.Core.Idl.Artifact.parseDetailed"
                    "Fuaran.Core.Idl.Declare.check"
                    "Fuaran.Core.Idl.FStarTarget.contractTypes"
                    "Fuaran.Core.Idl.ProposalModule.applyDelta" ]
                  "the members that answer a checked vocabulary are the check and the routes through it"

          testCase "the generator asks the check nowhere: one value, five targets, one check"
          <| fun _ ->
              // The one check is the value's construction. No method body of the generator assembly calls a
              // member of the declaration check except `contractTypes`, which checks the vocabulary it derives.
              let generator = typeof<VectorModel>.Assembly
              let declare = typeof<CheckedIdl>.Assembly.GetType "Fuaran.Core.Idl.Declare"

              let checks =
                  set
                      [ "check"
                        "errors"
                        "layoutErrors"
                        "wireShapeErrors"
                        "enumWireErrors"
                        "hostedWireErrors" ]

              let callers =
                  [ for t in generator.GetTypes() do
                        for m in
                            t.GetMethods(
                                BindingFlags.Public
                                ||| BindingFlags.NonPublic
                                ||| BindingFlags.Static
                                ||| BindingFlags.Instance
                                ||| BindingFlags.DeclaredOnly
                            ) do
                            match m.GetMethodBody() with
                            | null -> ()
                            | body ->
                                let il = body.GetILAsByteArray()

                                for i in 0 .. il.Length - 5 do
                                    // call (0x28) and callvirt (0x6F), each followed by a method token.
                                    if il[i] = 0x28uy || il[i] = 0x6Fuy then
                                        let token = BitConverter.ToInt32(il, i + 1)

                                        match
                                            (try
                                                Some(m.Module.ResolveMethod token)
                                             with _ ->
                                                 None)
                                        with
                                        | Some called when called.DeclaringType = declare && checks.Contains called.Name ->
                                            yield t.FullName + "." + m.Name + " -> " + called.Name
                                        | _ -> () ]
                  |> List.distinct

              Expect.isNotNull declare "the declaration check's module is found"

              Expect.all
                  callers
                  (fun c -> c.StartsWith "Fuaran.Core.Idl.FStarTarget" && c.EndsWith "-> check")
                  (sprintf "only contractTypes asks the check, of the vocabulary it derives: %A" callers)

              Expect.isNonEmpty callers "go-red: the scan finds contractTypes' check of its derived vocabulary"

              let vocabulary = checkedOf ScoreDomainIdl.scoreIdl
              let tags = vocabulary.Idl.Kinds |> List.map _.Tag

              let proofKinds =
                  FStarTarget.partition vocabulary
                  |> List.filter _.Refusal.IsNone
                  |> List.map _.Tag

              for name, generated in
                  [ "F#", Gen.fsharpModule "Score.Generated" vocabulary tags
                    "TypeScript", Gen.typescriptModule vocabulary tags
                    "TypeScript declarations", Gen.typescriptDeclarations vocabulary tags
                    "JSON Schema", Gen.jsonSchema vocabulary
                    "F*", FStarTarget.vocabularyModule "ScoreModel" vocabulary proofKinds ] do
                  Expect.isOk generated (name + ": the one checked value generates") ]

// ---------------------------------------------------------------------------
// Phase 896 (DECISIONS.md D318) — a declared value on a cycle that does harm is refused, by name.
//
// A cycle of omit tests and synthesised constants is one whose encoding never ends; a cycle of members
// left absent is one whose value never ends. A cycle mixing the two does neither and is accepted. The
// drawn vocabularies below are judged two ways: what the check admits ends in every walk (the
// interpreter's encode, decode and re-encode, and both generators), and what it refuses does the harm it
// names, by a reading of this file's own with a step budget, never by the code under test. Both run in a
// child process on a thread of one megabyte, so a walk that exhausts the stack fails a test rather than
// ending the run.
// ---------------------------------------------------------------------------

/// The drawn vocabularies and the independent reading of each declared value. Public: the child process
/// runs [[report]] from this assembly.
module DefaultCycleDraws =

    open Fuaran.Core

    let private field (name: string) (t: IdlType) (opt: Optionality) : IdlField =
        { Name = name
          Type = t
          Opt = opt
          Aliases = []
          Keyed = false
          Presence = None
          Annotations = Annotations.Empty }

    let private record (name: string) (fields: IdlField list) : IdlRecord =
        { Name = name
          Params = []
          Fields = fields
          Annotations = Annotations.Empty
          Inline = false }

    let private case (tag: string) (fields: IdlField list) : IdlUnionCase =
        { Hosted = None
          Tag = tag
          Fields = fields
          Annotations = Annotations.Empty }

    let private union (name: string) (cases: IdlUnionCase list) (discrimination: UnionDiscrimination) : IdlUnion =
        { Name = name
          Params = []
          Cases = cases
          Annotations = Annotations.Empty
          TagRule = UnionTagRule.CaseName
          Discrimination = discrimination }

    /// A vocabulary of a kind `K` and records, unions and keyed unions only.
    let vocabulary (kinds: IdlKind list) (unions: IdlUnion list) (records: IdlRecord list) : Idl =
        { Kinds = kinds
          Unions = unions
          Enums = []
          Records = records
          Defaults = []
          NodeFields = []
          Ops = []
          Wire = WireShape.Default
          Harden = HardenPolicy.Undeclared
          Contracts = [] }

    let private kindK (fields: IdlField list) : IdlKind =
        { Tag = "K"
          Category = "test"
          Fields = fields
          Annotations = Annotations.Empty }

    /// What declaration `i` of a ring is: a record, a tagged union's case, or a presence-keyed union
    /// held by a record, whose case `B` synthesises the declared value.
    type Shape =
        | Rec
        | Case
        | Keyed

    /// How declaration `i`'s member holds a value of the next declaration.
    type Wrap =
        | Direct
        | ListOf
        | MapOf
        | TupleOf
        | BoxOf

    /// How declaration `i`'s declared value reaches the next declaration: it holds none of its
    /// values, or one with the next member present, or one with it absent. A keyed next declaration is
    /// reached through its constant whatever the choice.
    type Reach =
        | Nothing
        | Carries
        | LeavesOut

    let private refOf (shapes: Shape[]) (j: int) : IdlType =
        match shapes[j] with
        | Rec -> TRecord(sprintf "R%d" j, [])
        | Case -> TUnion(sprintf "U%d" j, [])
        | Keyed -> TRecord(sprintf "H%d" j, [])

    let private wrapType (w: Wrap) (i: int) (t: IdlType) : IdlType =
        match w with
        | Direct -> t
        | ListOf -> TList t
        | MapOf -> TMap t
        | TupleOf -> TTuple [ TList t; TInt ]
        | BoxOf -> TRecord(sprintf "Box%d" i, [])

    let private wrapValue (w: Wrap) (inner: IdlValue option) : IdlValue =
        match w, inner with
        | Direct, Some x -> x
        | Direct, None -> invalidArg "inner" "a direct member holds a value"
        | ListOf, x -> VList(Option.toList x)
        | MapOf, x -> VMap(x |> Option.map (fun x -> "a", x) |> Option.toList)
        | TupleOf, x -> VList [ VList(Option.toList x); VInt 0 ]
        | BoxOf, x -> VRecord(x |> Option.map (fun x -> "o", x) |> Option.toList)

    /// A value of declaration `j`, carrying its member (at the member's empty value) or leaving it out.
    let private valueOf (shapes: Shape[]) (wraps: Wrap[]) (j: int) (carries: bool) : IdlValue =
        let carries = carries && wraps[j] <> Direct

        match shapes[j] with
        | Rec -> VRecord(if carries then [ "m", wrapValue wraps[j] None ] else [])
        | Case -> VUnion(sprintf "C%d" j, (if carries then [ "m", wrapValue wraps[j] None ] else []))
        | Keyed -> VRecord [ "t", VUnion(sprintf "B%d" j, [ "kb", VInt 1 ]) ]

    /// One drawn ring of one to three declarations, each holding the next, the last the first: the
    /// vocabulary, how each link was drawn (`P` carries, `A` leaves out, `C` a constant, `-` none), and
    /// the node values to encode.
    let draw (rng: System.Random) : Idl * string * IdlValue list =
        let n = rng.Next(1, 4)
        let shapes = Array.init n (fun _ -> [| Rec; Rec; Case; Keyed |][rng.Next 4])

        let wraps =
            Array.init n (fun _ -> [| Direct; ListOf; MapOf; TupleOf; BoxOf |][rng.Next 5])

        let next i = (i + 1) % n

        let reaches =
            Array.init n (fun i ->
                if wraps[i] = Direct then
                    [| Carries; LeavesOut |][rng.Next 2]
                else
                    [| Nothing; Carries; LeavesOut |][rng.Next 3])

        let declared i =
            match reaches[i] with
            | Nothing -> wrapValue wraps[i] None
            | r -> wrapValue wraps[i] (Some(valueOf shapes wraps (next i) (r = Carries)))

        let link i =
            match reaches[i], shapes[next i] with
            | Nothing, _ -> "-"
            | _, Keyed -> "C"
            | Carries, _ when wraps[next i] <> Direct -> "P"
            | _ -> "A"

        let memberType i =
            wrapType wraps[i] i (refOf shapes (next i))

        let records =
            [ for i in 0 .. n - 1 do
                  match shapes[i] with
                  | Rec ->
                      yield
                          record
                              (sprintf "R%d" i)
                              [ field "m" (memberType i) (OmitDefault(declared i)); field "o" TInt Optional ]
                  | Keyed -> yield record (sprintf "H%d" i) [ field "t" (TUnion(sprintf "T%d" i, [])) Required ]
                  | Case -> ()

                  if wraps[i] = BoxOf then
                      yield record (sprintf "Box%d" i) [ field "o" (refOf shapes (next i)) Optional ] ]

        let unions =
            [ for i in 0 .. n - 1 do
                  match shapes[i] with
                  | Case ->
                      yield
                          union
                              (sprintf "U%d" i)
                              [ case (sprintf "C%d" i) [ field "m" (memberType i) (OmitDefault(declared i)) ]
                                case (sprintf "N%d" i) [] ]
                              UnionDiscrimination.Tagged
                  | Keyed ->
                      yield
                          union
                              (sprintf "T%d" i)
                              [ case (sprintf "A%d" i) [ field "ka" TStr Required; field "z" (memberType i) Required ]
                                case (sprintf "B%d" i) [ field "kb" TInt Required ] ]
                              (UnionDiscrimination.ByPresence
                                  [ { Case = sprintf "A%d" i
                                      Key = "ka"
                                      Synthesised = [] }
                                    { Case = sprintf "B%d" i
                                      Key = "kb"
                                      Synthesised = [ "z", declared i ] } ])
                  | Rec -> () ]

        let idl =
            vocabulary [ kindK [ field "r" (refOf shapes 0) Required ] ] unions records

        let nodes =
            [ for carries in [ true; false ] -> VNode("1", "K", [ "r", valueOf shapes wraps 0 carries ]) ]

        idl, String.init n (fun i -> link i), nodes

    /// The cycle of a carried member and a member left out (operator ruling, 2026-12-16): `S.x`'s default
    /// carries `m`, and `R.m`'s default leaves `x` out. Each walk follows one kind of link, so each ends.
    let mixed () : Idl =
        vocabulary
            [ kindK [ field "s" (TRecord("S", [])) Required ] ]
            []
            [ record "S" [ field "x" (TRecord("R", [])) (OmitDefault(VRecord [ "m", VRecord [] ])) ]
              record "R" [ field "m" (TRecord("Box", [])) (OmitDefault(VRecord [ "o", VRecord [] ])) ]
              record "Box" [ field "o" (TRecord("S", [])) Optional ] ]

    /// Four values of [[mixed]], each at or away from each default.
    let mixedNodes () : IdlValue list =
        [ VRecord []
          VRecord [ "x", VRecord [] ]
          VRecord [ "x", VRecord [ "m", VRecord [] ] ]
          VRecord [ "x", VRecord [ "m", VRecord [ "o", VRecord [] ] ] ] ]
        |> List.map (fun s -> VNode("1", "K", [ "s", s ]))

    /// `t` with each type parameter `params` names replaced by its argument in `args`.
    let rec private bind (pars: string list) (args: IdlType list) (t: IdlType) : IdlType =
        let go = bind pars args

        match t with
        | TVar v when List.length pars = List.length args ->
            List.zip pars args
            |> List.tryPick (fun (p, a) -> if p = v then Some a else None)
            |> Option.defaultValue t
        | TList x -> TList(go x)
        | TSet x -> TSet(go x)
        | TMap x -> TMap(go x)
        | TKeyedMap(k, v) -> TKeyedMap(go k, go v)
        | TTuple xs -> TTuple(List.map go xs)
        | TRecord(n, xs) -> TRecord(n, List.map go xs)
        | TUnion(n, xs) -> TUnion(n, List.map go xs)
        | _ -> t

    /// The harm a declared value is read for: an encoding (a carried member's default is encoded when
    /// the member is not structurally at it, as the omit test does, and a keyed case writes its
    /// constants) or a value (a member left out stands for its default).
    type Reading =
        | Encoding
        | Value

    /// Whether reading `v` at `t` ends within `budget` steps: this file's own reading of the vocabulary,
    /// with a work list, independent of the declaration check and the encoder.
    let ends (idl: Idl) (reading: Reading) (budget: int) (t: IdlType) (v: IdlValue) : bool =
        let work = System.Collections.Generic.Stack<IdlType * IdlValue>([ t, v ])
        let mutable steps = 0

        let members (fields: IdlField list) (authored: (string * IdlValue) list) =
            for f in fields do
                let held =
                    authored
                    |> List.tryPick (fun (n, x) -> if n = f.Name && x <> VAbsent then Some x else None)

                match held, f.Opt, reading with
                | Some x, OmitDefault d, Encoding when x <> d -> work.Push(f.Type, d)
                | None, OmitDefault d, Value -> work.Push(f.Type, d)
                | _ -> ()

                held |> Option.iter (fun x -> work.Push(f.Type, x))

        while work.Count > 0 && steps <= budget do
            steps <- steps + 1

            let at (pars: string list) (args: IdlType list) (fields: IdlField list) =
                fields |> List.map (fun f -> { f with Type = bind pars args f.Type })

            match work.Pop() with
            | TRecord(name, args), VRecord authored ->
                idl.Records
                |> List.tryFind (fun r -> r.Name = name)
                |> Option.iter (fun r -> members (at r.Params args r.Fields) authored)
            | TUnion(name, args), VUnion(tag, authored) ->
                match idl.Unions |> List.tryFind (fun u -> u.Name = name) with
                | Some u ->
                    u.Cases
                    |> List.tryFind (fun c -> c.Tag = tag)
                    |> Option.iter (fun c -> members (at u.Params args c.Fields) authored)

                    match reading, u.KeyedCase tag with
                    | Encoding, Some keyed ->
                        for name, constant in keyed.Synthesised do
                            u.Cases
                            |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))
                            |> Option.iter (fun f -> work.Push(f.Type, constant))
                    | _ -> ()
                | None -> ()
            | TNode, VNode(_, tag, authored) ->
                idl.Kinds
                |> List.tryFind (fun k -> k.Tag = tag)
                |> Option.iter (fun k -> members k.Fields authored)
            | (TList item | TSet item), VList xs -> xs |> List.iter (fun x -> work.Push(item, x))
            | TMap value, VMap entries -> entries |> List.iter (fun (_, x) -> work.Push(value, x))
            | TTuple components, VList xs when List.length xs = List.length components ->
                List.iter2 (fun c x -> work.Push(c, x)) components xs
            | _ -> ()

        work.Count = 0

    /// Every declared value of `idl` with its path in the vocabulary document, as the check names it.
    /// A declaration generic over `pars` is read at each argument list the vocabulary applies it to.
    let declared (idl: Idl) : (PathSegment list * IdlType * IdlValue) list =
        let k = PathSegment.Key
        let i = PathSegment.Index

        let rec applied (t: IdlType) : seq<string * IdlType list> =
            seq {
                match t with
                | TRecord(n, xs)
                | TUnion(n, xs) ->
                    if not xs.IsEmpty then
                        yield n, xs

                    for x in xs do
                        yield! applied x
                | TList x
                | TSet x
                | TMap x -> yield! applied x
                | TKeyedMap(a, b) ->
                    yield! applied a
                    yield! applied b
                | TTuple xs ->
                    for x in xs do
                        yield! applied x
                | _ -> ()
            }

        let uses =
            [ for r in idl.Records do
                  for f in r.Fields -> f.Type
              for u in idl.Unions do
                  for c in u.Cases do
                      for f in c.Fields -> f.Type
              for kind in idl.Kinds do
                  for f in kind.Fields -> f.Type ]
            |> Seq.collect applied
            |> Seq.distinct
            |> List.ofSeq

        let at (name: string) (pars: string list) (t: IdlType) : IdlType list =
            match uses |> List.filter (fun (n, _) -> n = name) with
            | [] -> [ t ]
            | found -> found |> List.map (fun (_, args) -> bind pars args t)

        [ for ri, r in List.indexed idl.Records do
              for fi, f in List.indexed r.Fields do
                  match f.Opt with
                  | OmitDefault d ->
                      for t in at r.Name r.Params f.Type do
                          yield [ k "records"; i ri; k "fields"; i fi; k "optionality"; k "default" ], t, d
                  | _ -> ()
          for ui, u in List.indexed idl.Unions do
              for ci, c in List.indexed u.Cases do
                  for fi, f in List.indexed c.Fields do
                      match f.Opt with
                      | OmitDefault d ->
                          for t in at u.Name u.Params f.Type do
                              yield
                                  [ k "unions"
                                    i ui
                                    k "cases"
                                    i ci
                                    k "fields"
                                    i fi
                                    k "optionality"
                                    k "default" ],
                                  t,
                                  d
                      | _ -> ()

              match u.Discrimination with
              | UnionDiscrimination.ByPresence keyed ->
                  for r, kc in List.indexed keyed do
                      for name, v in kc.Synthesised do
                          match
                              u.Cases
                              |> List.tryPick (fun c -> c.Fields |> List.tryFind (fun f -> f.Name = name))
                          with
                          | Some f ->
                              for t in at u.Name u.Params f.Type do
                                  yield [ k "unions"; i ui; k "byPresence"; i r; k "synthesised"; k name ], t, v
                          | None -> ()
              | _ -> () ]

    [<Literal>]
    let private Budget = 20000

    /// The verdict on one vocabulary: `ok` and what the check said, or `FAIL` and why. Whatever the
    /// check says, the encoder answers each node and the vocabulary's document is read to an answer.
    let judge (idl: Idl) (nodes: IdlValue list) : string =
        let values = declared idl
        let encoded = nodes |> List.map (Encode.encode idl)
        let document = Artifact.parse (Artifact.render idl)

        match Declare.check idl with
        | Ok vocabulary ->
            let failed =
                [ for at, t, v in values do
                      if not (ends idl Encoding Budget t v) then
                          yield sprintf "accepted, but the encoding of %A never ends" at

                      if not (ends idl Value Budget t v) then
                          yield sprintf "accepted, but the value of %A never ends" at

                  for node, bytes in List.zip nodes encoded do
                      match bytes with
                      | Error m -> yield sprintf "accepted, but %A does not encode: %s" node m
                      | Ok text ->
                          match Decode.decode idl text with
                          | Error m -> yield sprintf "accepted, but %s does not decode: %s" text m
                          | Ok back ->
                              match Encode.encode idl back with
                              | Ok _ -> ()
                              | Error m -> yield sprintf "accepted, but %s does not re-encode: %s" text m

                  let kinds = idl.Kinds |> List.map _.Tag

                  Gen.fsharpModule "Drawn" vocabulary kinds |> ignore
                  Gen.typescriptModule vocabulary kinds |> ignore ]

            let failed =
                match document with
                | Ok _ -> failed
                | Error m -> failed @ [ "accepted, but its document is refused: " + m ]

            match failed with
            | [] -> "ok\taccepted"
            | f :: _ -> "FAIL\t" + f
        | Error faults ->
            let harmOf (f: VocabularyFault) =
                if f.Detail.Contains "its encoding never ends" then
                    Some Encoding
                elif f.Detail.Contains "its value never ends" then
                    Some Value
                else
                    None

            let failed =
                [ for f in faults do
                      match harmOf f, values |> List.filter (fun (at, _, _) -> at = f.At) with
                      | None, _ -> yield sprintf "refused for another reason: %s" (VocabularyFault.describe f)
                      | Some _, [] -> yield sprintf "refused at no declared value: %s" (VocabularyFault.describe f)
                      | Some reading, readings ->
                          if readings |> List.forall (fun (_, t, v) -> ends idl reading Budget t v) then
                              yield sprintf "refused, but its %A ends: %s" reading (VocabularyFault.describe f) ]

            let failed =
                match document with
                | Ok _ -> failed @ [ "refused, but its document is read" ]
                | Error _ -> failed

            let harms =
                faults
                |> List.choose harmOf
                |> List.distinct
                |> List.map (sprintf "%A")
                |> String.concat "+"

            match failed with
            | [] -> "ok\trefused " + harms
            | f :: _ -> "FAIL\t" + f

    /// The shapes pinned by name, each a vocabulary and the node values to encode.
    let named () : (string * Idl * IdlValue list) list =
        let r = TRecord("R", [])
        let k fields = [ kindK fields ]
        let node fields = VNode("1", "K", fields)

        let tree (synthesised: IdlValue) (rMembers: IdlField list) (more: IdlRecord list) =
            vocabulary
                (k [ field "x" (TUnion("Tree", [])) Required ])
                [ union
                      "Tree"
                      [ case "A" [ field "ka" TStr Required; field "z" r Required ]
                        case "B" [ field "kb" TInt Required ] ]
                      (UnionDiscrimination.ByPresence
                          [ { Case = "A"
                              Key = "ka"
                              Synthesised = [] }
                            { Case = "B"
                              Key = "kb"
                              Synthesised = [ "z", synthesised ] } ]) ]
                (record "R" rMembers :: more)

        let b1 = [ node [ "x", VUnion("B", [ "kb", VInt 1 ]) ] ]

        [ "present-list",
          vocabulary
              (k [ field "r" r Required ])
              []
              [ record "R" [ field "n" (TList r) (OmitDefault(VList [ VRecord [ "n", VList [] ] ])) ] ],
          [ node [ "r", VRecord [ "n", VList [] ] ] ]
          "absent-direct",
          vocabulary (k [ field "r" r Required ]) [] [ record "R" [ field "r" r (OmitDefault(VRecord [])) ] ],
          [ node [ "r", VRecord [] ] ]
          "absent-option",
          vocabulary
              (k [ field "r" r Required ])
              []
              [ record "R" [ field "m" (TRecord("Box", [])) (OmitDefault(VRecord [ "o", VRecord [] ])) ]
                record "Box" [ field "o" r Optional ] ],
          [ node [ "r", VRecord [ "m", VRecord [] ] ] ]
          "mixed", mixed (), mixedNodes ()
          "synthesised-holding",
          tree
              (VRecord [ "x", VUnion("B", [ "kb", VInt 9 ]); "y", VList [] ])
              [ field "x" (TUnion("Tree", [])) Optional; field "y" (TList r) Required ]
              [],
          b1
          "synthesised-absent",
          tree
              (VRecord [ "y", VList [] ])
              [ field "h" (TRecord("H", [])) (OmitDefault(VRecord [ "t", VUnion("B", [ "kb", VInt 1 ]) ]))
                field "y" (TList r) Required ]
              [ record "H" [ field "t" (TUnion("Tree", [])) Required ] ],
          b1
          "synthesised-acyclic",
          tree
              (VRecord
                  [ "x", VUnion("A", [ "ka", VStr "q"; "z", VRecord [ "y", VList [] ] ])
                    "y", VList [] ])
              [ field "x" (TUnion("Tree", [])) Optional; field "y" (TList r) Required ]
              [],
          b1
          "generic-cycle",
          vocabulary
              (k [ field "r" r Required ])
              []
              [ record "R" [ field "r" (TRecord("G", [ r ])) (OmitDefault(VRecord [])) ]
                { record "G" [ field "v" (TVar "T") (OmitDefault(VRecord [])) ] with
                    Params = [ "T" ] } ],
          [ node [ "r", VRecord [ "r", VRecord [ "v", VRecord [ "r", VRecord [] ] ] ] ] ]
          "generic-acyclic",
          vocabulary
              (k [ field "r" r Required ])
              []
              [ record "R" [ field "r" (TRecord("G", [ TRecord("Q", []) ])) (OmitDefault(VRecord [])) ]
                record "Q" [ field "n" TInt (OmitDefault(VInt 1)) ]
                { record "G" [ field "v" (TVar "T") (OmitDefault(VRecord [])) ] with
                    Params = [ "T" ] } ],
          [ node [ "r", VRecord [] ] ]
          "recursive-acyclic",
          vocabulary
              (k [ field "s" (TRecord("S", [])) Required ])
              []
              [ record
                    "Tree"
                    [ field "label" TStr Required
                      field "kids" (TList(TRecord("Tree", []))) (OmitDefault(VList [])) ]
                record
                    "S"
                    [ field "t" (TList(TRecord("Tree", []))) (OmitDefault(VList [ VRecord [ "label", VStr "x" ] ])) ] ],
          [ node [ "s", VRecord [ "t", VList [] ] ] ] ]

    /// Acyclic omit-at-default members whose declared value holds an optional member or a
    /// presence-keyed case, each with the documents it is read from: the member at its default, the
    /// member written at its default, and the member holding another value.
    let omitTests () : (string * Idl * string list) list =
        let r = TRecord("R", [])
        let k = [ kindK [ field "r" r Required ] ]

        let doc (inner: string) =
            "{\"id\":\"1\",\"kind\":{\"$type\":\"K\",\"r\":{" + inner + "}}}"

        let tree =
            union
                "Tree"
                [ case "A" [ field "ka" TStr Required ]; case "B" [ field "kb" TInt Required ] ]
                (UnionDiscrimination.ByPresence
                    [ { Case = "A"
                        Key = "ka"
                        Synthesised = [] }
                      { Case = "B"
                        Key = "kb"
                        Synthesised = [] } ])

        let keyed (opt: Optionality) (dflt: IdlValue) =
            vocabulary
                k
                [ tree ]
                [ record "R" [ field "h" (TRecord("H", [])) (OmitDefault dflt) ]
                  record "H" [ field "t" (TUnion("Tree", [])) opt ] ]

        let keyedDocs =
            [ doc ""
              doc "\"h\":{}"
              doc "\"h\":{\"ka\":\"q\"}"
              doc "\"h\":{\"kb\":1}"
              doc "\"h\":{\"kb\":2}" ]

        let b1 = VRecord [ "t", VUnion("B", [ "kb", VInt 1 ]) ]

        [ "optional-member",
          vocabulary
              k
              []
              [ record "R" [ field "m" (TRecord("Box", [])) (OmitDefault(VRecord [ "o", VRecord [ "v", VInt 1 ] ])) ]
                record "Box" [ field "o" (TRecord("Q", [])) Optional ]
                record "Q" [ field "v" TInt Required ] ],
          [ doc ""
            doc "\"m\":{}"
            doc "\"m\":{\"o\":{\"v\":1}}"
            doc "\"m\":{\"o\":{\"v\":2}}" ]
          "keyed-case", keyed Required b1, keyedDocs |> List.filter (fun d -> d <> doc "\"h\":{}")
          "optional-keyed-case", keyed Optional b1, keyedDocs
          "optional-keyed-absent", keyed Optional (VRecord []), keyedDocs
          "inline-record",
          vocabulary
              k
              []
              [ record "R" [ field "h" (TRecord("H", [])) (OmitDefault(VRecord [ "g", VRecord [ "x", VInt 1 ] ])) ]
                record "H" [ field "g" (TRecord("G", [])) Required ]
                { record "G" [ field "x" TInt Required ] with
                    Inline = true } ],
          [ doc ""; doc "\"h\":{\"x\":1}"; doc "\"h\":{\"x\":2}" ] ]

    /// Print one line for each shape pinned by name and each of `count` vocabularies drawn from `seed`:
    /// its name or number, its links and its verdict ([[judge]]).
    let report (seed: int) (count: int) : unit =
        for name, idl, nodes in named () do
            printfn "named\t%s\t-\t%s" name (judge idl nodes)

        let rng = System.Random seed

        for n in 1..count do
            let idl, links, nodes = draw rng
            printfn "drawn\t%d\t%s\t%s" n links (judge idl nodes)

/// The lines the child process prints running [[DefaultCycleDraws.report]]: (kind, name, links, verdict).
let private drawnLines (count: int) : (string * string * string * string) list =
    let reference (name: string) =
        "#r @\"" + IO.Path.Combine(AppContext.BaseDirectory, name) + "\"\n"

    let script =
        "#I @\""
        + AppContext.BaseDirectory
        + "\"\n"
        + ([ "Expecto.dll"
             "Fuaran.Core.Text.dll"
             "Fuaran.Core.Wire.dll"
             "Fuaran.Core.Tree.dll"
             "Fuaran.Core.Function.dll"
             "Fuaran.Core.Idl.dll"
             "Fuaran.Core.Idl.Codegen.dll"
             "Fuaran.Core.Tests.Fixtures.dll"
             "Fuaran.Core.Tests.dll" ]
           |> List.map reference
           |> String.concat "")
        + sprintf
            "let t = System.Threading.Thread((fun () -> Fuaran.Core.Tests.IdlCheckedVocabularyTests.DefaultCycleDraws.report 896 %d), 1024 * 1024)\nt.Start()\nt.Join()\nprintfn \"ended\"\n"
            count

    match IdlDeriveTests.Projected.runFsi script with
    | None -> skiptest "dotnet not on PATH: the child's walks are skipped"
    | Some(code, out, err) ->
        let lines =
            out.Replace("\r\n", "\n").Split('\n')
            |> Array.map (fun l -> l.TrimEnd())
            |> List.ofArray

        if code <> 0 || not (List.contains "ended" lines) then
            failtestf
                "the child ended with %d before it finished, after: %s\n%s"
                code
                (lines
                 |> List.filter (fun l -> l <> "")
                 |> List.tryLast
                 |> Option.defaultValue "no line")
                (err.Substring(0, min 2000 err.Length))

        lines
        |> List.choose (fun l ->
            match l.Split('\t') with
            | [| kind; name; links; verdict; said |] -> Some(kind, name, links, verdict + "\t" + said)
            | _ -> None)

/// The interpreter's document for each node of `idl`.
let private interpreted (idl: Idl) (nodes: IdlValue list) : string list =
    nodes
    |> List.map (fun n ->
        match Encode.encode idl n with
        | Ok b -> b
        | Error m -> failtestf "the interpreter refused %A: %s" n m)

/// What the interpreter writes after reading each of `docs`: each document beside its bytes.
let private readBack (idl: Idl) (docs: string list) : (string * string) list =
    docs
    |> List.map (fun d ->
        match Decode.decode idl d with
        | Error m -> failtestf "the interpreter refused %s: %s" d m
        | Ok v ->
            match Encode.encode idl v with
            | Ok b -> d, b
            | Error m -> failtestf "the interpreter read %s and could not write it: %s" d m)

/// The F# module generated for `idl`, run under `dotnet fsi`, reads each document of `cases` and
/// writes the bytes beside it.
let private fsharpAgrees (name: string) (idl: Idl) (cases: (string * string) list) : unit =
    let show =
        "let show (doc: string) =\n    match decodeNode doc with\n    | Ok n -> printfn \"ok %s\" (encodeNode n)\n    | Error e -> printfn \"refused %A\" e.Code\n\n"
        + (cases
           |> List.map (fun (d, _) -> "show " + SourceLit.fsString d)
           |> String.concat "\n")
        + "\n"

    match Gen.fsharpModule name (checkedOf idl) [ "K" ] with
    | Error e -> failtestf "the F# backend refused: %s" (CodegenError.describe e)
    | Ok text ->
        match IdlDeriveTests.Projected.runFsi (IdlDeriveTests.Projected.scriptOf name text show) with
        | None -> ()
        | Some(code, out, err) ->
            Expect.equal code 0 err

            Expect.equal
                (out.Replace("\r\n", "\n").Split('\n')
                 |> Array.filter (fun l -> l <> "")
                 |> List.ofArray)
                (cases |> List.map (fun (_, b) -> "ok " + b))
                "generated F#"

/// The TypeScript module generated for `idl`, run under `node`, reads each document of `cases` and
/// writes the bytes beside it.
let private typescriptAgrees (idl: Idl) (cases: (string * string) list) : unit =
    match Gen.typescriptModule (checkedOf idl) [ "K" ] with
    | Error e -> failtestf "the TypeScript backend refused: %s" (CodegenError.describe e)
    | Ok text ->
        let harness =
            "const __docs = ["
            + (cases
               |> List.map (fun (d, _) ->
                   Fuaran.Core.Canonical.write Fuaran.Core.Rendering.CrossHost (Fuaran.Core.JStr d))
               |> String.concat ", ")
            + "];\nfor (const d of __docs) { const r = decodeNode(d); console.log(r.ok ? 'ok ' + encodeNode(r.value) : 'refused ' + r.error.code); }\n"

        match IdlDeriveTests.runTsModule text harness with
        | None -> ()
        | Some lines -> Expect.equal lines (cases |> List.map (fun (_, b) -> "ok " + b)) "generated TypeScript"

[<Tests>]
let harmfulCycles =
    testList
        "Phase 896 — a declared value on a cycle that does harm is refused, by name"
        [ testCase
              "drawn vocabularies: what the check admits ends in every walk, and each refusal is a harm an independent reading confirms"
          <| fun _ ->
              let lines = drawnLines 300
              let failed = lines |> List.filter (fun (_, _, _, v) -> v.StartsWith "FAIL")
              Expect.isEmpty failed "every drawn and named vocabulary is answered as its harm says"

              let named =
                  lines
                  |> List.filter (fun (k, _, _, _) -> k = "named")
                  |> List.map (fun (_, n, _, v) -> n, v)
                  |> Map.ofList

              for name, verdict in
                  [ "present-list", "ok\trefused Encoding"
                    "absent-direct", "ok\trefused Value"
                    "absent-option", "ok\trefused Value"
                    "mixed", "ok\taccepted"
                    "synthesised-holding", "ok\trefused Encoding"
                    "synthesised-absent", "ok\taccepted"
                    "synthesised-acyclic", "ok\taccepted"
                    "generic-cycle", "ok\trefused Value"
                    "generic-acyclic", "ok\taccepted"
                    "recursive-acyclic", "ok\taccepted" ] do
                  Expect.equal (Map.tryFind name named) (Some verdict) name

              let drawn = lines |> List.filter (fun (k, _, _, _) -> k = "drawn")
              Expect.equal (List.length drawn) 300 "every drawn vocabulary was answered"

              let count (keep: string -> string -> bool) =
                  drawn |> List.filter (fun (_, _, l, v) -> keep l v) |> List.length

              // Non-vacuity: each kind of answer is drawn, the mixed ring among those accepted.
              let mixedRing (l: string) =
                  not (l.Contains "-") && l.Contains "A" && (l.Contains "P" || l.Contains "C")

              Expect.isGreaterThan (count (fun _ v -> v.Contains "refused Encoding")) 10 "encoding cycles drawn"
              Expect.isGreaterThan (count (fun _ v -> v.Contains "refused Value")) 10 "value cycles drawn"
              Expect.isGreaterThan (count (fun l v -> mixedRing l && v.EndsWith "accepted")) 10 "mixed cycles drawn"
              Expect.isGreaterThan (count (fun l v -> l.Contains "C" && v.Contains "refused")) 5 "constant cycles drawn"
              Expect.isGreaterThan (count (fun l v -> l.Contains "-" && v.EndsWith "accepted")) 10 "acyclic rings drawn"

          testCase "the refusal names the cycle member by member, and the harm, at the declared value's path"
          <| fun _ ->
              let two =
                  DefaultCycleDraws.vocabulary
                      []
                      []
                      [ { Name = "A"
                          Params = []
                          Inline = false
                          Annotations = Annotations.Empty
                          Fields =
                            [ { Name = "b"
                                Type = TList(TRecord("B", []))
                                Opt = OmitDefault(VList [ VRecord [] ])
                                Aliases = []
                                Keyed = false
                                Presence = None
                                Annotations = Annotations.Empty } ] }
                        { Name = "B"
                          Params = []
                          Inline = false
                          Annotations = Annotations.Empty
                          Fields =
                            [ { Name = "a"
                                Type = TList(TRecord("A", []))
                                Opt = OmitDefault(VList [ VRecord [] ])
                                Aliases = []
                                Keyed = false
                                Presence = None
                                Annotations = Annotations.Empty } ] } ]

              Expect.equal
                  (Declare.errors two |> List.map VocabularyFault.describe)
                  [ "$[\"records\"][0][\"fields\"][0][\"optionality\"][\"default\"]: record 'A', field 'b': the value declared there holds itself through record 'A', field 'b' -> record 'B', field 'a' -> record 'A', field 'b', each holding a value that leaves the next member out, which then stands for its default, so its value never ends; defaults must not hold one another in such a cycle"
                    "$[\"records\"][1][\"fields\"][0][\"optionality\"][\"default\"]: record 'B', field 'a': the value declared there holds itself through record 'B', field 'a' -> record 'A', field 'b' -> record 'B', field 'a', each holding a value that leaves the next member out, which then stands for its default, so its value never ends; defaults must not hold one another in such a cycle" ]
                  "each member on the cycle, at its own path, naming the cycle from itself"

          testCase
              "a vocabulary document holding either harm is refused where it is read, and its encoder answers the encoding harm"
          <| fun _ ->
              let shape name =
                  DefaultCycleDraws.named () |> List.find (fun (n, _, _) -> n = name)

              for name, harm in
                  [ "present-list", "its encoding never ends"
                    "absent-direct", "its value never ends" ] do
                  let _, idl, _ = shape name

                  match Artifact.parse (Artifact.render idl) with
                  | Ok _ -> failtestf "%s: the document was read" name
                  | Error m -> Expect.stringContains m harm (name + ": refused by the harm it does")

              // The encoder's own guard: a vocabulary the check was never asked about answers a typed
              // error, not a stack overflow, where the encoding of a default needs itself.
              let _, idl, nodes = shape "present-list"

              match Encode.encode idl (List.head nodes) with
              | Ok b -> failtestf "encoded %s" b
              | Error m -> Expect.stringContains m "its encoding never ends" "the encoder names the harm"

          testCase "the mixed cycle is accepted, and the interpreter and both generated modules write the same bytes"
          <| fun _ ->
              let idl = DefaultCycleDraws.mixed ()
              let docs = interpreted idl (DefaultCycleDraws.mixedNodes ())

              Expect.equal
                  docs
                  [ """{"id":"1","kind":{"$type":"K","s":{}}}"""
                    """{"id":"1","kind":{"$type":"K","s":{"x":{}}}}"""
                    """{"id":"1","kind":{"$type":"K","s":{}}}"""
                    """{"id":"1","kind":{"$type":"K","s":{"x":{}}}}""" ]
                  "the interpreter's bytes, as measured"

              let cases = docs |> List.map (fun d -> d, d)
              fsharpAgrees "Mixed" idl cases
              typescriptAgrees idl cases

          testCase
              "the cycle of a synthesised constant and a member left out is accepted, and the interpreter and both generated modules agree"
          <| fun _ ->
              let _, idl, nodes =
                  DefaultCycleDraws.named ()
                  |> List.find (fun (n, _, _) -> n = "synthesised-absent")

              let docs = interpreted idl nodes
              Expect.equal docs [ """{"id":"1","kind":{"$type":"K","kb":1,"z":{"y":[]}}}""" ] "as measured"

              // Case `A` reads `z` from the document, so its `h` is restored from the declared value.
              let cases =
                  readBack idl (docs @ [ """{"id":"1","kind":{"$type":"K","ka":"q","z":{"y":[]}}}""" ])

              fsharpAgrees "SynthesisedAbsent" idl cases
              typescriptAgrees idl cases ]

[<Tests>]
let typescriptOmitTest =
    testList
        "The generated TypeScript omit test reads a declared value as the decoder holds it"
        [ for name, idl, docs in DefaultCycleDraws.omitTests () do
              testCase name
              <| fun _ ->
                  let cases = readBack idl docs
                  fsharpAgrees "OmitTest" idl cases
                  typescriptAgrees idl cases

          testCase "the interpreter's bytes, as measured"
          <| fun _ ->
              let bytes name =
                  let _, idl, docs =
                      DefaultCycleDraws.omitTests () |> List.find (fun (n, _, _) -> n = name)

                  readBack idl docs |> List.map snd

              let doc (inner: string) =
                  "{\"id\":\"1\",\"kind\":{\"$type\":\"K\",\"r\":{" + inner + "}}}"

              Expect.equal
                  (bytes "optional-member")
                  [ doc ""; doc "\"m\":{}"; doc ""; doc "\"m\":{\"o\":{\"v\":2}}" ]
                  "an optional member: at its default, absent, written at its default, another value"

              Expect.equal
                  (bytes "keyed-case")
                  [ doc ""; doc "\"h\":{\"ka\":\"q\"}"; doc ""; doc "\"h\":{\"kb\":2}" ]
                  "a keyed case: at its default, another case, written at its default, another value"

              Expect.equal
                  (bytes "optional-keyed-case")
                  [ doc ""
                    doc "\"h\":{}"
                    doc "\"h\":{\"ka\":\"q\"}"
                    doc ""
                    doc "\"h\":{\"kb\":2}" ]
                  "an optional keyed case: at its default, absent, another case, written at its default, another value"

              Expect.equal
                  (bytes "optional-keyed-absent")
                  [ doc ""
                    doc ""
                    doc "\"h\":{\"ka\":\"q\"}"
                    doc "\"h\":{\"kb\":1}"
                    doc "\"h\":{\"kb\":2}" ]
                  "an optional keyed case absent: at its default, written at its default, three cases present"

              Expect.equal
                  (bytes "inline-record")
                  [ doc ""; doc ""; doc "\"h\":{\"x\":2}" ]
                  "an inline record: at its default, written at its default, another value" ]
