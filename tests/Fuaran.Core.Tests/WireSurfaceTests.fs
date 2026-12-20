module Fuaran.Core.Tests.WireSurfaceTests

// ---------------------------------------------------------------------------
// Phase 214 — a committed baseline for the WIRE surface, and the class of a canonical-encode
// change decided by a gate rather than argued in prose.
//
// `api/<package>.txt` (Phase 183) pins the MANAGED surface: what a .NET consumer links against.
// It names its own boundary — "not semantics" — and the canonical BYTES a package emits are on
// the far side of it. Phase 213 moved them (a `project` step's `cols` became `columns`; a sort
// key's `col` became `column`), which breaks every consumer that pins canonical bytes, and the
// managed gate correctly reported "0 moved". The class was argued in that phase's deviations and
// carried into STABILITY.md by hand. It was argued correctly; nothing here would have noticed if
// it had not been.
//
// So: `api/wire/<package>.txt`, one committed file per wire-bearing package, holding the
// canonical bytes of a DOCUMENT SET that reaches every member name and every discriminator the
// package emits. The gate re-encodes the set and diffs it; a changed byte fails until the
// baseline is regenerated, and the regeneration states the CLASS in the file's own header.
//
// ---- the document set is DERIVED, not authored ------------------------------------------
//
// A hand-written set would be exactly as complete as its author's attention on the day, and the
// next case added to a union would sit outside it with the gate green. So the set is built by
// reflection from each package's ROOT document types: for every union type reachable from a
// root, and every case of it, one document is built that routes through the enclosing unions to
// reach that case, with every record field populated and every option `Some`; a set of a union's
// cases, drawn there with one member, is drawn again empty and with two members, since those are
// spellings of its own. A case added tomorrow is in tomorrow's set without anyone listing it —
// and so it MOVES the baseline, which is the point. Two roots whose values are not reflectively constructible (they carry functions,
// or `obj` cells) are specimens written by hand, and say so.
//
// ---- what the baseline pins, and what it deliberately does not --------------------------
//
//   * CANONICAL ENCODE ONLY. A consumer pins what a package EMITS; what it will ACCEPT is a
//     superset by design. A decode ALIAS (Phase 213 kept `cols` as one) is therefore not in the
//     baseline, and adding one moves nothing — a test below holds that.
//   * EXACT BYTES, and structure beside them. Each document line carries the sha256 of the
//     bytes the package emitted — which is what a byte-pinning consumer compares — and the
//     document re-rendered canonically, which is what the classifier reads. Two of the emitters
//     (the IDL artifact's indented form, and the hand-assembled stream envelopes) are not
//     `Canonical.write Rendering.CrossHost`, so the hash is the only thing that sees their layout.
//   * NOT a domain's vocabulary. `Idl.Encode` renders a DOMAIN's values under the domain's own
//     vocabulary, and an op stream embeds the domain's own op encoding verbatim: those member
//     names are the domain's, and so is pinning them. What is pinned here is what THIS
//     repository names.
//
// ---- the classes -----------------------------------------------------------------------
//
// On the pattern the managed baseline uses, and as the phase states them: a new member or a new
// case is ADDITIVE; a renamed or removed member, a changed discriminator, or the same structure
// rendered to different bytes is BREAKING. A reordered member cannot occur in canonical output
// (`Canonical.write Rendering.CrossHost` sorts keys), so it is not a class of its own — in the two non-canonical
// emitters it surfaces as a byte move, which is breaking.
//
// ---- regenerating ----------------------------------------------------------------------
//
//   CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Tests
//   CORE_APPROVE_WIRE=Fuaran.Core.Query dotnet run --project tests/Fuaran.Core.Tests   (one package, or a comma list)
//
// Approval.fs reads the value (Phase 396). For each admitted package it rewrites the baseline whose
// rows moved, or whose header fails the stated-class check, and writes into that header the class of
// its move since the newest release the tree's own release ledger records (Phase 700, D270); a
// baseline whose rows did not move and whose header holds is left as it is. A clone that does not hold
// that release's tag refuses, naming `git fetch --tags`, so one tree approves to the same bytes in
// every clone. A separate test holds every stated class to a recomputation against the tag it names,
// so a baseline cannot move without a class, and the class it states cannot be wrong.
// ---------------------------------------------------------------------------

open System
open System.IO
open System.Security.Cryptography
open System.Text
open Microsoft.FSharp.Reflection
open Expecto
open Fuaran.Core

// ---- the exemplar builder -------------------------------------------------

let private isGeneric (def: Type) (t: Type) =
    t.IsGenericType && t.GetGenericTypeDefinition() = def

let private isOption = isGeneric typedefof<option<_>>
let private isList = isGeneric typedefof<list<_>>
let private isMap = isGeneric typedefof<Map<_, _>>
let private isSet = isGeneric typedefof<Set<_>>

/// A union type the document set quantifies over — an F# union that is not one of the two
/// collection unions (`option`, `list`), whose cases are structure rather than vocabulary.
let private isDocUnion (t: Type) =
    FSharpType.IsUnion(t, true) && not (isOption t) && not (isList t)

/// The type arguments a value of `t` is built from: record fields, union-case fields, tuple
/// elements and collection element types.
let private componentTypes (t: Type) : Type list =
    if t.IsArray then
        [ t.GetElementType() ]
    elif isOption t || isList t || isMap t || isSet t then
        t.GetGenericArguments() |> Array.toList
    elif FSharpType.IsTuple t then
        FSharpType.GetTupleElements t |> Array.toList
    elif FSharpType.IsRecord(t, true) then
        FSharpType.GetRecordFields(t, true) |> Array.map _.PropertyType |> Array.toList
    elif FSharpType.IsUnion(t, true) then
        FSharpType.GetUnionCases(t, true)
        |> Array.collect (fun c -> c.GetFields() |> Array.map _.PropertyType)
        |> Array.toList
    else
        []

/// Every document union reachable from `t` without passing through a type in `avoid`, `t`
/// included when it is one. Cycles are cut by the visited set, so a recursive union is reached
/// once.
let private reachableAvoiding (avoid: Type list) (t: Type) : Type list =
    let seen = Collections.Generic.HashSet<Type>(avoid)
    let found = ResizeArray<Type>()

    let rec walk (x: Type) =
        if seen.Add x then
            if isDocUnion x then
                found.Add x

            for c in componentTypes x do
                walk c

    walk t
    List.ofSeq found

let private reachableUnions (t: Type) : Type list = reachableAvoiding [] t

/// Every `Set<U>` reachable from `t` whose element `U` is a document union of two cases or more.
/// A per-case document draws such a set with ONE member, so a set-valued field's other spellings
/// (the empty set, and a set of several members) would sit outside the document set; these are the
/// sets the set-shape documents below draw again, empty and with two members.
let private reachableUnionSets (t: Type) : Type list =
    let seen = Collections.Generic.HashSet<Type>()
    let found = ResizeArray<Type>()

    let rec walk (x: Type) =
        if seen.Add x then
            if isSet x then
                let elemT = x.GetGenericArguments()[0]

                if isDocUnion elemT && FSharpType.GetUnionCases(elemT, true).Length >= 2 then
                    found.Add x

            for c in componentTypes x do
                walk c

    walk t
    List.ofSeq found

/// Does building a value of `t` reach `target` without re-entering a type in `avoid`? The route
/// must not re-enter a union already on the path: the inner occurrence is built as a leaf, so a
/// route through it never arrives.
let private reaches (avoid: Type list) (target: Type) (t: Type) =
    t = target || List.contains target (reachableAvoiding avoid t)

/// Does a union case's field list MENTION a type on the stack — directly, or as a collection's
/// element? Shallow on purpose: it picks the case that ends a recursion, and a recursion routed
/// through a record comes back to the union, where it is asked again.
let rec private mentions (stack: Type list) (t: Type) : bool =
    List.contains t stack
    || (t.IsArray && mentions stack (t.GetElementType()))
    || (t.IsGenericType && (t.GetGenericArguments() |> Array.exists (mentions stack)))

/// How a `Set` of the target union's cases is drawn. Every document draws a set with one member
/// unless it exists to exhibit the set's other shapes: none, or the target case beside the union's
/// next case.
type private SetShape =
    | OneMember
    | NoMembers
    | TwoMembers

/// The `log` entry a set-shape document records when it draws its set, so the suite can prove the
/// shape was reached exactly as it proves a case was.
let private setShapeName (shape: SetShape) =
    match shape with
    | OneMember -> "one"
    | NoMembers -> "empty"
    | TwoMembers -> "two"

/// Build one value of `t`. `target`, when given, is the (union, case) the document exists to
/// exhibit: every union met on the way chooses the first case whose fields reach the target's
/// union, the target union itself chooses the target case, and a union met INSIDE itself chooses
/// the first case that ends the recursion. `shape` says how a set of the target union's cases is
/// drawn. `log` records every (union, case) actually built — the suite reads it to prove the target
/// was reached rather than trusting the routing.
let rec private build
    (shape: SetShape)
    (target: (Type * UnionCaseInfo) option)
    (log: ResizeArray<Type * string>)
    (stack: Type list)
    (t: Type)
    : obj =
    if List.length stack > 48 then
        failwithf "exemplar recursion did not terminate at %s (stack: %A)" t.FullName (stack |> List.map _.Name)

    let recur = build shape target log (t :: stack)

    if t = typeof<string> then
        box "s"
    elif t = typeof<int> then
        box 1
    elif t = typeof<int64> then
        box 1L
    elif t = typeof<uint32> then
        box 1u
    elif t = typeof<float> then
        box 1.5
    elif t = typeof<float32> then
        box 1.5f
    elif t = typeof<decimal> then
        box 1.5M
    elif t = typeof<bool> then
        box true
    elif t = typeof<char> then
        box 'c'
    elif t = typeof<DateTime> then
        box (DateTime(2026, 9, 24, 0, 0, 0, DateTimeKind.Utc))
    elif t = typeof<DateTimeOffset> then
        box (DateTimeOffset(2026, 9, 24, 0, 0, 0, TimeSpan.Zero))
    elif t = typeof<unit> then
        null
    elif t = typeof<obj> then
        box "s"
    elif t.IsEnum then
        Enum.GetValues(t).GetValue(0)
    elif isOption t then
        let cases = FSharpType.GetUnionCases t
        FSharpValue.MakeUnion(cases[1], [| recur (t.GetGenericArguments()[0]) |])
    elif isList t then
        let cases = FSharpType.GetUnionCases t
        let empty = FSharpValue.MakeUnion(cases[0], [||])
        FSharpValue.MakeUnion(cases[1], [| recur (t.GetGenericArguments()[0]); empty |])
    elif t.IsArray then
        let arr = Array.CreateInstance(t.GetElementType(), 1)
        arr.SetValue(recur (t.GetElementType()), 0)
        box arr
    elif isGeneric typedefof<Vector<_>> t then
        // Phase 417 — a column's storage is an opaque `Vector<'T>` with no public constructor, built
        // through the public `Vector.adopt`. Two rows, so a column's values and its validity mask
        // (a `Vector<bool>`, exhibited as `[true; false]`) carry one present row and one ABSENT row:
        // the absent slot the `Cell.Null` document exhibited while `Cell` was a wire-reachable type
        // stays in every column document, under the type that now carries it.
        let elemT = t.GetGenericArguments()[0]
        let arr = Array.CreateInstance(elemT, 2)
        arr.SetValue(recur elemT, 0)
        arr.SetValue((if elemT = typeof<bool> then box false else recur elemT), 1)

        let adopt =
            typeof<Vector<int>>.Assembly.GetType("Fuaran.Core.Vector").GetMethod("adopt").MakeGenericMethod(elemT)

        adopt.Invoke(null, [| box arr |])
    elif t = typeof<UnitOfMeasure> then
        // Phase 427 — a schema field's unit. The algebra's representation is internal and a value
        // built from it by reflection would render as a symbol no parser admits, so the specimen is
        // a parsed unit: the document carries a text a host can read back.
        match Unit.parse "kg" with
        | Ok u -> box u
        | Error e -> failwithf "the unit specimen did not parse: %A" e
    elif isMap t then
        let args = t.GetGenericArguments()
        let tupleT = FSharpType.MakeTupleType args
        let arr = Array.CreateInstance(tupleT, 1)
        arr.SetValue(FSharpValue.MakeTuple([| recur args[0]; recur args[1] |], tupleT), 0)
        Activator.CreateInstance(t, [| box arr |])
    elif isSet t then
        let elemT = t.GetGenericArguments()[0]

        let members =
            match shape, target with
            | NoMembers, Some(u, _) when u = elemT ->
                log.Add(t, setShapeName shape)
                [||]
            | TwoMembers, Some(u, c) when u = elemT ->
                // The target case, and the union's first OTHER case beside it.
                let other =
                    FSharpType.GetUnionCases(u, true) |> Array.find (fun x -> x.Tag <> c.Tag)

                log.Add(t, setShapeName shape)
                [| recur elemT; build shape (Some(u, other)) log (t :: stack) elemT |]
            | _ -> [| recur elemT |]

        let arr = Array.CreateInstance(elemT, members.Length)
        members |> Array.iteri (fun i m -> arr.SetValue(m, i))
        Activator.CreateInstance(t, [| box arr |])
    elif FSharpType.IsTuple t then
        FSharpValue.MakeTuple(FSharpType.GetTupleElements t |> Array.map recur, t)
    elif FSharpType.IsRecord(t, true) then
        let fields =
            FSharpType.GetRecordFields(t, true) |> Array.map (fun p -> recur p.PropertyType)

        FSharpValue.MakeRecord(t, fields, true)
    elif FSharpType.IsUnion(t, true) then
        let cases = FSharpType.GetUnionCases(t, true)

        let fieldTypes (c: UnionCaseInfo) =
            c.GetFields() |> Array.map _.PropertyType

        let case =
            match target with
            | Some(u, c) when u = t && not (List.contains t stack) -> c
            | _ when List.contains t stack ->
                // Inside itself: the first case that ends the recursion.
                cases
                |> Array.tryFind (fun c -> not (fieldTypes c |> Array.exists (mentions (t :: stack))))
                |> Option.defaultValue cases[0]
            | Some(u, _) ->
                // On the way to the target: the first case whose fields reach it.
                cases
                |> Array.tryFind (fun c -> fieldTypes c |> Array.exists (reaches (t :: stack) u))
                |> Option.defaultValue cases[0]
            | None -> cases[0]

        log.Add(t, case.Name)
        FSharpValue.MakeUnion(case, fieldTypes case |> Array.map recur, true)
    else
        failwithf
            "no exemplar for %s — a wire root reaches a type the builder cannot construct; give that root a hand-written specimen"
            t.FullName

/// A readable name for a type: `Slot<String>` rather than ``Slot`1``.
let rec private friendly (t: Type) : string =
    if t.IsGenericType then
        let n = t.Name
        let tick = n.IndexOf '`'
        let bare = if tick < 0 then n else n.Substring(0, tick)

        bare
        + "<"
        + (t.GetGenericArguments() |> Array.map friendly |> String.concat ",")
        + ">"
    else
        t.Name

// ---- the roots ------------------------------------------------------------

/// Where a package's document set comes from.
type internal WireRoot =
    /// Built by reflection from a root type: one base document, one document per case of every
    /// union the root reaches, and two per set of a union's cases it reaches (empty, two members).
    /// `encode` answers `None` for a sample its writer cannot be handed, and `omitted` names every
    /// such document, so a document goes missing only by name (Phase 685).
    | Derived of
        package: string *
        label: string *
        rootType: Type *
        encode: (obj -> string option) *
        omitted: string list
    /// Written by hand, for a root whose values reflection cannot construct.
    | Specimens of package: string * label: string * docs: (unit -> (string * string) list)

let internal packageOf (r: WireRoot) =
    match r with
    | Derived(p, _, _, _, _)
    | Specimens(p, _, _) -> p

/// A witness whose op encoding is a JSON string, so the stream envelopes embed a known payload.
let private stringStream: StreamWitness<string, unit, string> =
    { Apply = fun _ s -> Ok s
      Encode = fun s -> Canonical.write Rendering.CrossHost (JStr s)
      Decode = fun _ -> Error "not decoded here" }

let private derived<'T> (package: string) (label: string) (encode: 'T -> string) =
    Derived(package, label, typeof<'T>, (fun o -> Some(encode (unbox<'T> o))), [])

/// Phase 685 (DECISIONS.md D264.8 point 6) — a sampled declaration as the admission gate admits it,
/// reaching the discriminator it was sampled for: the declaration's writer takes only an admitted
/// declaration. A comparison's literal and its column are made to agree — an integer literal (the
/// sampler's default) takes the column's type, any other literal is put in canonical form and its
/// column takes the literal's type — and `contains` is made to read a string column. A `Null` literal
/// has no type a column could take, so no admitted declaration carries one: `None`. Since Phase 688 an
/// embedded table the column layer refuses is restated as one its schema entry carries (`carried`).
let private admittedSample (q: Query) : AdmittedQuery option =
    let sampleOf (t: ColumnType) : Cell =
        match t with
        | IntType -> Int 1
        | FloatType -> Float 1.5
        | BoolType -> Bool true
        | StringType -> Str "s"
        | DecimalType -> Decimal "1.5"
        | Int64Type -> Int64 9007199254740993L
        | DateType -> Date "1970-01-01"
        | TimestampType _ -> Timestamp "1970-01-01T00:00:01Z"

    let canonical (c: Cell) : Cell =
        match c with
        | Date _
        | Timestamp _
        | Decimal _ -> sampleOf (Cell.typeOf c |> Option.get)
        | other -> other

    let typeOf (column: string) =
        q.ResultSchema |> List.tryFind (fun f -> f.Name = column) |> Option.map _.Type

    let retype (column: string) (t: ColumnType) (schema: Schema) =
        schema |> List.map (fun f -> if f.Name = column then Field.withType t f else f)

    let agree (schema: Schema) (column: string) (v: Cell) : (Schema * Cell) option =
        match v, typeOf column with
        | Null, _ -> None
        | Int _, Some t when t <> IntType -> Some(schema, sampleOf t)
        | other, _ ->
            let lit = canonical other
            Some(retype column (Cell.typeOf lit |> Option.get) schema, lit)

    let step (acc: (Schema * ColumnPredicate list) option) (p: ColumnPredicate) =
        acc
        |> Option.bind (fun (schema, ps) ->
            let compared (make: string * Cell -> ColumnPredicate) (column, v) =
                agree schema column v
                |> Option.map (fun (schema', lit) -> schema', ps @ [ make (column, lit) ])

            match p with
            | ColumnPredicate.EqualTo(c, v) -> compared ColumnPredicate.EqualTo (c, v)
            | ColumnPredicate.GreaterThan(c, v) -> compared ColumnPredicate.GreaterThan (c, v)
            | ColumnPredicate.AtLeast(c, v) -> compared ColumnPredicate.AtLeast (c, v)
            | ColumnPredicate.LessThan(c, v) -> compared ColumnPredicate.LessThan (c, v)
            | ColumnPredicate.AtMost(c, v) -> compared ColumnPredicate.AtMost (c, v)
            | ColumnPredicate.Contains(c, _) -> Some(retype c StringType schema, ps @ [ p ])
            | ColumnPredicate.IsNull _
            | ColumnPredicate.IsNotNull _ -> Some(schema, ps @ [ p ]))

    // Phase 688 (DECISIONS.md D266.10 point 4) — the gate reads the source, so a sampled embedded table
    // the column layer refuses is restated as one its schema entry carries: an entry of the sampler's
    // default type, `int`, takes its column's type, so a `ColumnData` discriminator keeps its storage;
    // and a column its entry still cannot carry is rebuilt at the entry's type, two present rows of a
    // value that type carries, so a `ColumnType` or `TimeUnit` discriminator keeps its entry. A table
    // the column layer accepts is not moved.
    let carried (src: DataSource) : DataSource =
        match src with
        | Embedded t when Result.isError (Table.validate t) ->
            let schema =
                t.Schema
                |> List.map (fun f ->
                    match t.Columns |> List.tryFind (fun c -> c.Name = f.Name) with
                    | Some c when f.Type = IntType -> Field.withType c.Type f
                    | _ -> f)

            let columns =
                t.Columns
                |> List.map (fun c ->
                    match schema |> List.tryFind (fun f -> f.Name = c.Name) with
                    | Some f when Result.isError (Table.validate { Schema = [ f ]; Columns = [ c ] }) ->
                        match Column.ofCells c.Name f.Type [ sampleOf f.Type; sampleOf f.Type ] with
                        | Ok rebuilt -> rebuilt
                        | Error e -> failwithf "a sampled column could not be rebuilt at %A: %A" f.Type e
                    | _ -> c)

            Embedded { Schema = schema; Columns = columns }
        | other -> other

    q.Where
    |> List.fold step (Some(q.ResultSchema, []))
    |> Option.map (fun (schema, where) ->
        match
            QueryRegistry.admit
                { q with
                    ResultSchema = schema
                    Where = where
                    Source = carried q.Source }
        with
        | Ok a -> a
        | Error e -> failwithf "a sampled declaration restated for the gate is still refused: %A" e)

/// Every root of the wire surface, per package. Adding a wire-bearing package means adding its
/// roots here; the roster test below refuses a packable package that is neither here nor in
/// `notWire`, so the choice cannot be skipped.
let internal roots: WireRoot list =
    [ derived<DataSource> "Fuaran.Core.Column" "dataSource" ColumnCodec.encode
      Derived(
          "Fuaran.Core.Query",
          "query",
          typeof<Query>,
          (fun o -> unbox<Query> o |> admittedSample |> Option.map QueryCodec.encode),
          [ "query / Cell.Null" ]
      )
      derived<QueryResult> "Fuaran.Core.Query" "queryResult" QueryCodec.encodeResult
      derived<Deferred<QueryResult>> "Fuaran.Core.Query" "deferredQueryResult" QueryCodec.encodeDeferredResult
      derived<Capability> "Fuaran.Core.Function" "capability" CapabilityCodec.encode
      derived<string * (string * string) list> "Fuaran.Core.Function" "invocation" (fun (id, args) ->
          CapabilityCodec.encodeInvocation id args)
      derived<Deferred<string>> "Fuaran.Core.Function" "deferred" (CapabilityCodec.encodeDeferred JStr)
      derived<CapabilityPipeline> "Fuaran.Core.Function" "capabilityPipeline" CapabilityPipeline.encode
      derived<InvokeError> "Fuaran.Core.Function" "invokeError" CapabilityCodec.encodeInvokeError
      derived<QueryError> "Fuaran.Core.Query" "queryError" QueryCodec.encodeQueryError
      derived<Actor> "Fuaran.Core.OpStream" "actor" Actor.encode
      derived<OpRecord<string> list> "Fuaran.Core.OpStream" "records" (Jsonl.write stringStream)
      derived<Attributed<string>> "Fuaran.Core.OpStream" "attributed" (Attributed.encodeEnvelope stringStream.Encode)
      derived<Dag.T<string>> "Fuaran.Core.OpStream.Dag" "dag" (Dag.toJsonl stringStream.Encode)
      derived<JVal> "Fuaran.Core.Wire" "jval" (Canonical.write Rendering.CrossHost)
      derived<Versioning.Envelope> "Fuaran.Core.Wire" "envelope" Versioning.render
      derived<Fuaran.Core.Idl.Idl> "Fuaran.Core.Idl" "artifact" Fuaran.Core.Idl.Artifact.render
      derived<Fuaran.Core.Idl.SupportDocument>
          "Fuaran.Core.Idl.Codegen"
          "supportArtifact"
          Fuaran.Core.Idl.SupportArtifact.render
      Specimens(
          "Fuaran.Core.AiSurface",
          "catalogue",
          fun () ->
              // The witness carries functions, so the catalogue is rendered from this suite's own
              // reference witness: every member the catalogue names is reached by one tool, one
              // op kind and one pattern.
              [ "catalogue", AiSurface.catalogueJson AiSurfaceTests.witness ]
      ) ]

/// Packable packages that emit no wire document of their own, each with the reason. A package
/// here that stops being packable, or that gains a root above, fails the roster test.
let internal notWire: (string * string) list =
    [ "Fuaran.Core.Tree", "generic over a domain's node witness; emits no document"
      "Fuaran.Core.Ops", "the op algebra is generic over the domain's nodes; ops are encoded by the domain"
      "Fuaran.Core.Propagation", "an evaluator over a dependency map; emits no document"
      "Fuaran.Core.Relation", "questions over a relation, answered as in-process values; emits no document"
      "Fuaran.Core.Observer", "an in-process observer seam; emits no document"
      "Fuaran.Core.Validator", "validation results are in-process values; emits no document"
      "Fuaran.Core.Projection", "renders TEXT for a model to read, not a wire document"
      "Fuaran.Core.Conformance",
      "a law kit; the law corpus it exports is pinned by its own emission test (`render laws`)"
      "Fuaran.Core.Idl.Cli", "a command-line host over Fuaran.Core.Idl; it emits through it"
      "Fuaran.Core.ContentAddress", "a digest of a document's canonical text; emits no document of its own"
      "Fuaran.Core.Unit", "a unit's canonical text is a string another package's document carries; emits no document"
      "Fuaran.Core.Text",
      "the text kernel: an escaped string, a hash and a digest are fragments other packages' documents carry; emits no document"
      "Fuaran.Core.Column.Arrow",
      "an Apache Arrow IPC binary stream codec over Fuaran.Core.Column (pinned under conformance/arrow/); emits binary frames, not a Wire JSON document" ]

/// Build every document of one root: `(name, emitted bytes)`, plus the construction logs for the
/// per-case documents so the suite can prove each reached its case.
let internal documentsOf (r: WireRoot) : (string * string) list * (string * Type * string * (Type * string) list) list =
    match r with
    | Specimens(_, _, docs) -> docs (), []
    | Derived(_, label, rootType, encode, omitted) ->
        let emit (name: string) (v: obj) : string option =
            let written =
                try
                    encode v
                with e ->
                    failwithf "wire root %s: encoding document `%s` threw — %s" label name e.Message

            match written, List.contains name omitted with
            | Some _, false
            | None, true -> written
            | None, false ->
                failwithf "wire root %s: document `%s` was not written, and is not named omitted" label name
            | Some _, true -> failwithf "wire root %s: document `%s` is named omitted, and was written" label name

        let baseLog = ResizeArray()

        let baseDoc =
            match emit label (build OneMember None baseLog [] rootType) with
            | Some text -> label, text
            | None -> failwithf "wire root %s: its base document was not written" label

        let perCase =
            [ for u in reachableUnions rootType |> List.sortBy friendly do
                  for c in FSharpType.GetUnionCases(u, true) do
                      let log = ResizeArray()
                      let v = build OneMember (Some(u, c)) log [] rootType
                      let name = sprintf "%s / %s.%s" label (friendly u) c.Name

                      match emit name v with
                      | Some text -> yield (name, text), (name, u, c.Name, List.ofSeq log)
                      | None -> () ]

        // A per-case document draws a set of union cases with one member; a set's empty and
        // several-member spellings are documents of their own (for `DeterminismSource`, the
        // `deterministic` tag and a `+`-joined one), routed as the set's first case is.
        let perSetShape =
            [ for st in
                  reachableUnionSets rootType
                  |> List.sortBy (fun st -> friendly (st.GetGenericArguments()[0])) do
                  let u = st.GetGenericArguments()[0]
                  let first = FSharpType.GetUnionCases(u, true)[0]

                  for shape in [ NoMembers; TwoMembers ] do
                      let log = ResizeArray()
                      let v = build shape (Some(u, first)) log [] rootType
                      let name = sprintf "%s / Set<%s>.%s" label (friendly u) (setShapeName shape)

                      match emit name v with
                      | Some text -> yield (name, text), (name, st, setShapeName shape, List.ofSeq log)
                      | None -> () ]

        let perDoc = perCase @ perSetShape
        baseDoc :: (perDoc |> List.map fst), perDoc |> List.map snd

// ---- the baseline ---------------------------------------------------------

/// One document of a baseline: its name, the sha256 of the bytes the package emitted, and the
/// document re-rendered canonically (or `!unparsed` where the emission is not JSON at all).
type internal WireDoc =
    { Name: string
      Hash: string
      Canonical: string }

let private sha256 (s: string) =
    use h = SHA256.Create()

    "sha256:"
    + (h.ComputeHash(Encoding.UTF8.GetBytes s)
       |> Array.map (fun b -> b.ToString "x2")
       |> String.concat "")

let internal toDoc (name: string, emitted: string) : WireDoc =
    { Name = name
      Hash = sha256 emitted
      Canonical =
        match Json.parse emitted with
        | Ok v -> Canonical.write Rendering.CrossHost v
        | Error _ -> "!unparsed" }

/// Render one package's documents, in the ordinal order of their names.
let internal renderPackage (package: string) : WireDoc list =
    roots
    |> List.filter (fun r -> packageOf r = package)
    |> List.collect (documentsOf >> fst)
    |> List.map toDoc
    |> List.sortWith (fun a b -> String.CompareOrdinal(a.Name, b.Name))

let internal wirePackages () : string list =
    roots |> List.map packageOf |> List.distinct |> List.sort


let internal wireDir () : string =
    Snapshots.repoFile (Path.Combine("api", "wire"))

let internal wirePath (package: string) : string =
    Path.Combine(wireDir (), package + ".txt")

[<Literal>]
let private statedPrefix = "# class since "

let internal renderBaseline (package: string) (stated: string) (docs: WireDoc list) : string =
    let header =
        [ sprintf "# Wire-surface baseline for %s (Phase 214) — GENERATED, do not edit." package
          "# The canonical bytes of a document set reaching every member and discriminator this package emits:"
          "# one line per document — name, sha256 of the emitted bytes, the document rendered canonically."
          "# Regenerate with:"
          "#   CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Tests"
          statedPrefix + stated ]

    let lines =
        docs |> List.map (fun d -> sprintf "doc\t%s\t%s\t%s" d.Name d.Hash d.Canonical)

    String.concat "\n" (header @ lines) + "\n"

let internal parseDocs (text: string) : WireDoc list =
    text.Replace("\r\n", "\n").Split('\n')
    |> Array.toList
    |> List.choose (fun l ->
        match l.Split('\t') with
        | [| "doc"; name; hash; canonical |] ->
            Some
                { Name = name
                  Hash = hash
                  Canonical = canonical }
        | _ -> None)

/// The `(tag, class)` a baseline's header states, or `None` where it states none.
let internal parseStated (text: string) : (string * string) option =
    text.Replace("\r\n", "\n").Split('\n')
    |> Array.tryFind (fun l -> l.StartsWith(statedPrefix, StringComparison.Ordinal))
    |> Option.bind (fun l ->
        let rest = l.Substring statedPrefix.Length
        let colon = rest.IndexOf ": "

        if colon <= 0 then
            None
        else
            Some(rest.Substring(0, colon), rest.Substring(colon + 2)))

// ---- the classifier -------------------------------------------------------

type internal WireClass =
    | Additive
    | Breaking

let internal wireClassName (c: WireClass) =
    match c with
    | Additive -> "additive"
    | Breaking -> "breaking"

type internal WireMove =
    { Class: WireClass
      Doc: string
      What: string }

/// The structural tokens of a canonical document. A member is named by its PATH, and a path
/// passes through every `$type` it meets, so `{project}.columns` and `{project}.cols` are
/// different members and a rename reads as one removed and one added. Scalars carry their
/// rendering, so the same structure rendered to different bytes is visible too.
let internal tokensOf (canonical: string) : Set<string> =
    let acc = Collections.Generic.HashSet<string>()

    let rec walk (path: string) (v: JVal) =
        match v with
        | JObj members ->
            let here =
                match members |> List.tryFind (fun (k, _) -> k = "$type") with
                | Some(_, JStr tag) ->
                    acc.Add(sprintf "tag %s %s" path tag) |> ignore
                    path + "{" + tag + "}"
                | _ -> path

            for k, child in members do
                if k <> "$type" then
                    acc.Add(sprintf "member %s.%s" here k) |> ignore
                    walk (here + "." + k) child
        | JArr items ->
            for x in items do
                walk (path + "[]") x
        | scalar ->
            acc.Add(sprintf "value %s %s" path (Canonical.write Rendering.CrossHost scalar))
            |> ignore

    match Json.parse canonical with
    | Ok v -> walk "$" v
    | Error _ -> acc.Add("unparsed") |> ignore

    Set.ofSeq acc

/// Classify one document that exists on both sides.
let internal classifyDoc (before: WireDoc) (after: WireDoc) : WireMove list =
    if before.Hash = after.Hash && before.Canonical = after.Canonical then
        []
    else
        let b = tokensOf before.Canonical
        let a = tokensOf after.Canonical
        let removed = Set.difference b a
        let added = Set.difference a b

        let structural (t: string) =
            t.StartsWith "member " || t.StartsWith "tag "

        let move cls what =
            { Class = cls
              Doc = after.Name
              What = what }

        let removedStructure = removed |> Set.filter structural |> Set.toList
        let addedStructure = added |> Set.filter structural |> Set.toList

        let valueMoved =
            removed |> Set.exists (structural >> not)
            || added |> Set.exists (structural >> not)

        [ for t in removedStructure do
              yield
                  move
                      Breaking
                      (if t.StartsWith "tag " then
                           "discriminator changed: " + t.Substring 4
                       else
                           "member removed or renamed: " + t.Substring 7)
          for t in addedStructure do
              yield
                  move
                      Additive
                      (if t.StartsWith "tag " then
                           "discriminator added: " + t.Substring 4
                       else
                           "member added: " + t.Substring 7)
          // A scalar re-rendered, where the structure did NOT explain it. A member that merely
          // appeared brings its own value token, which is not a second move.
          if valueMoved && List.isEmpty removedStructure then
              let unexplained = removed |> Set.filter (structural >> not) |> Set.toList

              if not (List.isEmpty unexplained) then
                  yield move Breaking ("a value renders differently: " + String.concat "; " unexplained)
          if List.isEmpty removedStructure && List.isEmpty addedStructure && not valueMoved then
              yield move Breaking "the same structure is emitted as different bytes" ]

/// Classify a package's drift from `before` to `after`.
///
/// A document present on one side only is a case added or removed — unless a document with the
/// SAME bytes sits on the other side under another name, which is an F# case renamed with its
/// wire spelling untouched: the managed gate's business, and not a wire move at all.
let internal classifyPackage (before: WireDoc list) (after: WireDoc list) : WireMove list =
    let byName (ds: WireDoc list) =
        ds |> List.map (fun d -> d.Name, d) |> Map.ofList

    let b = byName before
    let a = byName after

    let bytesOf (ds: WireDoc list) = ds |> List.map _.Hash |> Set.ofList

    let onlyBefore = before |> List.filter (fun d -> not (a.ContainsKey d.Name))
    let onlyAfter = after |> List.filter (fun d -> not (b.ContainsKey d.Name))
    let afterBytes = bytesOf onlyAfter
    let beforeBytes = bytesOf onlyBefore

    [ for d in before do
          match a.TryFind d.Name with
          | Some d' -> yield! classifyDoc d d'
          | None -> ()
      for d in onlyBefore do
          if not (afterBytes.Contains d.Hash) then
              yield
                  { Class = Breaking
                    Doc = d.Name
                    What = "document removed — a case the package no longer emits" }
      for d in onlyAfter do
          if not (beforeBytes.Contains d.Hash) then
              yield
                  { Class = Additive
                    Doc = d.Name
                    What = "document added — a case the package now emits" } ]

let internal headline (moves: WireMove list) : WireClass option =
    if moves |> List.exists (fun m -> m.Class = Breaking) then
        Some Breaking
    elif List.isEmpty moves then
        None
    else
        Some Additive

let internal describe (m: WireMove) =
    sprintf "%-9s %s — %s" (wireClassName m.Class) m.Doc m.What

// ---- the release a header states its class since (Phase 700, D270) ------------------------
//
// A header names a release and the class of the baseline's move since it. The release is read from
// the TREE, the newest slot its own release ledger heads `released <date> as v<v>`, never from the
// clone's tags, so one tree approves to the same bytes in every clone. The clone is asked only for
// what the tree cannot hold: the baseline as of a release, at that release's tag. A clone without the
// tag a header or the ledger names says so, naming `git fetch --tags`, rather than answering for it.

let private repoRoot () : string = Snapshots.repoFile ""

/// What a header is stated against: the release named as the newest, and the clone's release tags in
/// HEAD's history.
type internal Basis = { Newest: string; Tags: Set<string> }

/// The newest release the tree's release ledger records: the highest slot headed `released … as v<v>`.
let internal ledgerNewest (slots: Ledger.Slot list) : string option =
    slots
    |> List.filter (fun s ->
        match s.State with
        | Ledger.Released _ -> true
        | _ -> false)
    |> List.sortBy (fun s -> Ledger.versionTriple s.Version)
    |> List.tryLast
    |> Option.map (fun s -> "v" + s.Version)

/// Why this clone cannot read the release `tag`, naming the remedy.
let internal tagAbsent (tag: string) : string =
    sprintf
        "this clone does not hold the release tag `%s` in HEAD's history; fetch it with `git fetch --tags` and re-run"
        tag

/// The basis a header is stated against, or why this clone cannot state one: it holds no release tag at
/// all (D168's sentence), the tree's ledger records no release, or the clone lacks the tag of the newest
/// release the ledger records.
let internal basisFrom (ledgerNewest: string option) (released: Result<Set<string>, string>) : Result<Basis, string> =
    match released, ledgerNewest with
    | Error why, _ -> Error why
    | Ok _, None ->
        Error
            "the release ledger (docs/releases/) heads no slot released, so there is no release to state a class since"
    | Ok tags, Some t when not (Set.contains t tags) -> Error(tagAbsent t)
    | Ok tags, Some t -> Ok { Newest = t; Tags = tags }

/// The class of `docs` against the package's baseline as of `tag`, in the words a header states.
/// `baselineAt tag package` is that baseline's text, `None` where the release holds none for the package
/// (`first snapshot`). A tag outside `tags` is refused by name, never read as a first snapshot.
let internal statedClassIn
    (tags: Set<string>)
    (baselineAt: string -> string -> string option)
    (tag: string)
    (package: string)
    (docs: WireDoc list)
    : Result<string, string> =
    if not (Set.contains tag tags) then
        Error(tagAbsent tag)
    else
        match baselineAt tag package with
        | None -> Ok "first snapshot"
        | Some text ->
            match headline (classifyPackage (parseDocs text) docs) with
            | None -> Ok "unchanged"
            | Some c -> Ok(wireClassName c)

/// Why the header of the committed baseline `text` fails the stated-class check, `None` when it holds,
/// or why this clone cannot tell: no class stated, the stated class wrong at the tag it names, or the
/// package moved since the newest release while the header names an older one. The check and the
/// approval both ask THIS, so they cannot disagree about a header; a header naming an older release
/// stays valid while the package is unchanged since the newest, so cutting a release stales nothing.
let internal headerFault
    (b: Basis)
    (baselineAt: string -> string -> string option)
    (package: string)
    (text: string)
    : Result<string option, string> =
    let docs = parseDocs text

    match parseStated text with
    | None -> Ok(Some(sprintf "%s states no class" package))
    | Some(tag, stated) ->
        statedClassIn b.Tags baselineAt tag package docs
        |> Result.bind (fun actual ->
            if actual <> stated then
                Ok(
                    Some(
                        sprintf "%s states `%s` since %s, and the move since %s is `%s`" package stated tag tag actual
                    )
                )
            elif tag <> b.Newest then
                statedClassIn b.Tags baselineAt b.Newest package docs
                |> Result.map (fun sinceNewest ->
                    if sinceNewest <> "unchanged" then
                        Some(sprintf "%s has moved since %s but states its class only since %s" package b.Newest tag)
                    else
                        None)
            else
                Ok None)

/// What the approval writes for one admitted package. It rewrites the baseline when its rows differ from
/// the committed file's, or when the committed header fails the stated-class check; a rewritten header is
/// stated since the ledger's newest release. Otherwise it keeps the committed file, header and all, so an
/// approval after a release does not restate headers no row moved under. `Ok None` keeps the file,
/// `Ok(Some text)` is the file to write, `Error` why this clone cannot write it.
let internal approvedText
    (b: Basis)
    (baselineAt: string -> string -> string option)
    (package: string)
    (committed: string option)
    (docs: WireDoc list)
    : Result<string option, string> =
    let restate () =
        statedClassIn b.Tags baselineAt b.Newest package docs
        |> Result.map (fun stated -> Some(renderBaseline package (b.Newest + ": " + stated) docs))

    match committed with
    | Some text when parseDocs text = docs ->
        headerFault b baselineAt package text
        |> Result.bind (fun fault ->
            match fault with
            | None -> Ok None
            | Some _ -> restate ())
    | _ -> restate ()

/// The wire packages the stated-class check reads, given what the approval switch `admits`: every one it
/// does NOT admit. In an approval run the check would otherwise read headers the approval is rewriting in
/// the same run, in no fixed order; the approval holds an admitted header to the same check before it
/// keeps it, so nothing goes unchecked.
let internal checkedUnder (admits: string -> bool) (packages: string list) : string list =
    packages |> List.filter (admits >> not)

/// This clone's basis: the tree's release ledger and the clone's release tags.
let private basis () : Result<Basis, string> =
    basisFrom (Ledger.read (repoRoot ()) |> fst |> ledgerNewest) (ChildProcess.Tags.released (repoRoot ()))

/// The baseline as of `tag`, read from the clone's history.
let private gitBaselineAt (tag: string) (package: string) : string option =
    match ChildProcess.git (repoRoot ()) (sprintf "show %s:api/wire/%s.txt" tag package) with
    | Ok text -> Some text
    | Error _ -> None

// ---- the suite ------------------------------------------------------------

let private documentsFor (package: string) =
    roots |> List.filter (fun r -> packageOf r = package)

[<Tests>]
let tests =
    testList
        "Wire surface"
        [ test "every packable package is a wire root or says why it is not" {
              let packable = Roster.derive (repoRoot ()) |> List.map _.PackageId

              Expect.isNonEmpty packable "at least one packable project was found under src/"
              let wire = wirePackages ()
              let declared = notWire |> List.map fst

              let unaccounted =
                  packable
                  |> List.filter (fun p -> not (List.contains p wire) && not (List.contains p declared))

              let both = wire |> List.filter (fun p -> List.contains p declared)

              let stale =
                  (wire @ declared) |> List.filter (fun p -> not (List.contains p packable))

              Expect.isEmpty
                  unaccounted
                  "these packable packages neither declare wire roots nor say why they emit no document — add roots to WireSurfaceTests.roots, or a reason to notWire"

              Expect.isEmpty both "a package cannot be a wire root and declare that it emits nothing"
              Expect.isEmpty stale "these entries name no packable package"
          }

          test "every per-case document reaches the case it is named for" {
              // The routing through enclosing unions is what makes a nested case reachable at all
              // (a window function exists only inside a `window` step). A route that silently
              // fell back to a default would name a document after a case it does not contain,
              // and the set would look complete while missing it.
              let misses =
                  [ for r in roots do
                        for name, u, case, log in snd (documentsOf r) do
                            if not (log |> List.exists (fun (t, c) -> t = u && c = case)) then
                                yield name ]

              if not (List.isEmpty misses) then
                  failtestf
                      "these documents never built the case they are named for:\n  %s"
                      (String.concat "\n  " misses)

              let perCase = roots |> List.sumBy (fun r -> List.length (snd (documentsOf r)))
              Expect.isGreaterThan perCase 100 "the derived set is not vacuous"
          }

          test "every wire baseline is what the encoders emit today" {
              let packages = wirePackages ()

              // A filter naming no package with wire roots is red by name, never a quiet no-op.
              if Approval.requested Approval.Wire then
                  Approval.requireMatched Approval.Wire packages

              let selected = packages |> List.filter (Approval.admits Approval.Wire)

              if not (List.isEmpty selected) then
                  Directory.CreateDirectory(wireDir ()) |> ignore

                  let b =
                      match basis () with
                      | Ok b -> b
                      | Error why ->
                          failtestf
                              "CORE_APPROVE_WIRE: a baseline states its class since the newest release, and this clone cannot state one (%s)"
                              why

                  printfn ""
                  printfn "==== wire surface: approving; a rewritten header states its class since %s" b.Newest

                  let refusals =
                      [ for p in selected do
                            let docs = renderPackage p
                            let path = wirePath p

                            let committed =
                                if File.Exists path then
                                    Some(File.ReadAllText path)
                                else
                                    None

                            match approvedText b gitBaselineAt p committed docs with
                            | Error why -> yield sprintf "  %s: %s" p why
                            | Ok None -> printfn "  %-28s kept: its rows are today's and its header holds" p
                            | Ok(Some text) ->
                                let stated = parseStated text |> Option.map snd |> Option.defaultValue ""

                                if Approval.write Approval.Wire p path text then
                                    printfn "  %-28s %-16s (%d documents)  rewritten" p stated docs.Length
                                else
                                    printfn "  %-28s %-16s (%d documents)" p stated docs.Length ]

                  if not (List.isEmpty refusals) then
                      failtestf
                          "CORE_APPROVE_WIRE: these baselines cannot be approved in this clone:\n%s"
                          (String.concat "\n" refusals)

                  printfn "==== stage the wire baselines you meant to move BY NAME, and state the class in the commit"

              // Every package the switch did not admit is held to its baseline as usual, so a
              // filter never hides the drift of the baselines it left alone.
              let failures =
                  [ for p in packages do
                        if not (List.contains p selected) then
                            let path = wirePath p

                            if not (File.Exists path) then
                                yield sprintf "  %s: no baseline at api/wire/%s.txt" p p
                            else
                                let moves = classifyPackage (parseDocs (File.ReadAllText path)) (renderPackage p)

                                match headline moves with
                                | None -> ()
                                | Some c ->
                                    yield sprintf "  %-28s %s, %d move(s)" p (wireClassName c) moves.Length

                                    for m in moves |> List.truncate 12 do
                                        yield "      " + describe m

                                    if moves.Length > 12 then
                                        yield sprintf "      ... and %d more" (moves.Length - 12) ]

              if not (List.isEmpty failures) then
                  failtestf
                      "the canonical bytes moved and their wire baseline did not:\n%s\n       Remedy: if the move is intended, regenerate with `CORE_APPROVE_WIRE=1 dotnet run --project tests/Fuaran.Core.Tests` (or `CORE_APPROVE_WIRE=<package id>` for one), which writes the class into the baseline's header; stage the baselines BY NAME and state that class in the commit (STABILITY.md, \"The wire surface\")."
                      (String.concat "\n" failures)

              let orphans =
                  if Directory.Exists(wireDir ()) then
                      Directory.GetFiles(wireDir (), "*.txt")
                      |> Array.map Path.GetFileNameWithoutExtension
                      |> Array.filter (fun f -> not (List.contains f packages))
                      |> Array.toList
                  else
                      []

              Expect.isEmpty orphans "these wire baselines name no package with wire roots"
          }

          test "every wire baseline states its class, and the class it states is true" {
              // "A baseline cannot move without a stated class", made checkable: the header names
              // a tag and a class, and the class is recomputed against that tag's own copy. The
              // statement is anchored to the tag it NAMES rather than to the newest one, so cutting
              // a release stales nothing — but a baseline that has moved SINCE the newest tag must
              // state its class since that tag, or a move could hide under an older statement.
              match ChildProcess.Tags.released (repoRoot ()) with
              | Error why ->
                  printfn "WireSurface stated-class check SKIPPED: %s" why
                  skiptestf "stated-class check skipped — %s" why
              | Ok _ ->
                  let b =
                      match basis () with
                      | Ok b -> b
                      | Error why -> failtestf "a wire baseline's stated class cannot be checked in this clone: %s" why

                  let packages = wirePackages ()
                  let checkedHere = checkedUnder (Approval.admits Approval.Wire) packages

                  if checkedHere.Length < packages.Length then
                      printfn
                          "WireSurface stated-class check: %d package(s) this approval run admits are held by the approval, not read here"
                          (packages.Length - checkedHere.Length)

                  let problems =
                      [ for p in checkedHere do
                            let path = wirePath p

                            if File.Exists path then
                                match headerFault b gitBaselineAt p (File.ReadAllText path) with
                                | Ok None -> ()
                                | Ok(Some why) -> yield why
                                | Error why -> yield sprintf "%s: %s" p why ]

                  if not (List.isEmpty problems) then
                      failtestf
                          "a wire baseline's stated class is missing, stale or wrong:\n  %s\n       Remedy: regenerate with CORE_APPROVE_WIRE=1, which states the class it computes."
                          (String.concat "\n  " problems)
          }

          // ---- Phase 700 (D270): one tree approves to one header, and an approval writes only what moved ----

          test
              "the approval writes the same header whether or not the clone holds the newest release tag, or refuses naming `git fetch --tags`" {
              // The perturbation the reproduction used — the newest release tag absent from the clone — applied
              // to the tag SET the header is computed from, so no repository's tags move.
              let root = repoRoot ()

              match ChildProcess.Tags.released root with
              | Error why ->
                  printfn "WireSurface header-basis check SKIPPED: %s" why
                  skiptestf "header-basis check skipped — %s" why
              | Ok tags ->
                  let ledger = Ledger.read root |> fst |> ledgerNewest

                  let newest =
                      match ChildProcess.Tags.newest tags with
                      | Some t -> t
                      | None -> failtest "HEAD's history holds no release tag, and the clone holds some"

                  let without = Set.remove newest tags

                  let header (released: Result<Set<string>, string>) (p: string) =
                      basisFrom ledger released
                      |> Result.bind (fun b -> approvedText b gitBaselineAt p None (renderPackage p))
                      |> Result.map (Option.bind parseStated)

                  let faults =
                      [ for p in wirePackages () do
                            match header (Ok tags) p, header (Ok without) p with
                            | Ok a, Ok b when a = b -> ()
                            | Ok _, Error why when why.Contains newest && why.Contains "git fetch --tags" -> ()
                            | a, b -> yield sprintf "%s: with every tag %A; without %s %A" p a newest b ]

                  if not (List.isEmpty faults) then
                      failtestf
                          "one tree approves to different headers in two clones:\n  %s"
                          (String.concat "\n  " faults)

                  Expect.equal
                      (basisFrom ledger (Ok tags) |> Result.map _.Newest)
                      (match ledger with
                       | Some t -> Ok t
                       | None -> Error "the release ledger records no release")
                      "with every tag, a header is stated since the newest release the tree's ledger records"

                  Expect.equal
                      (basisFrom ledger (Error ChildProcess.Tags.NoReleaseTag))
                      (Error ChildProcess.Tags.NoReleaseTag)
                      "a clone holding no release tag refuses with D168's sentence"
          }

          test
              "an approval writes nothing for a baseline whose rows did not move and whose header holds, whatever release is newest" {
              // On this tree first: every committed header holds, so an approval admitting every package writes
              // nothing (the reproduction's run A wrote nine header lines and moved no row). An approval run
              // is rewriting the packages it admits, so only the others are read here, as the check reads them.
              let written =
                  match basis () with
                  | Error why ->
                      printfn "WireSurface no-op approval check on this tree SKIPPED: %s" why
                      []
                  | Ok b ->
                      [ for p in checkedUnder (Approval.admits Approval.Wire) (wirePackages ()) do
                            let path = wirePath p

                            if File.Exists path then
                                match
                                    approvedText b gitBaselineAt p (Some(File.ReadAllText path)) (renderPackage p)
                                with
                                | Ok None -> ()
                                | other -> yield sprintf "%s: %A" p (other |> Result.map (Option.bind parseStated)) ]

              if not (List.isEmpty written) then
                  failtestf
                      "an approval on this tree writes baselines whose rows did not move:\n  %s"
                      (String.concat "\n  " written)

              let docs =
                  [ { Name = "a"
                      Hash = "sha256:1"
                      Canonical = """{"$type":"x"}""" } ]

              let at _ p =
                  Some(renderBaseline p "v1.0.0: first snapshot" docs)

              let b =
                  { Newest = "v2.0.0"
                    Tags = set [ "v1.0.0"; "v2.0.0" ] }

              Expect.equal
                  (approvedText b at "P" (Some(renderBaseline "P" "v1.0.0: unchanged" docs)) docs)
                  (Ok None)
                  "a header true at the older release it names, the package unchanged since the newest, is kept"
          }

          test "an approval rewrites a baseline whose rows did not move when its header fails the check" {
              let docs =
                  [ { Name = "a"
                      Hash = "sha256:1"
                      Canonical = """{"$type":"x"}""" } ]

              let b =
                  { Newest = "v2.0.0"
                    Tags = set [ "v1.0.0"; "v2.0.0" ] }

              let unmoved _ p =
                  Some(renderBaseline p "v1.0.0: first snapshot" docs)

              let restated = Ok(Some(renderBaseline "P" "v2.0.0: unchanged" docs))

              Expect.equal
                  (approvedText b unmoved "P" (Some(renderBaseline "P" "v2.0.0: additive" docs)) docs)
                  restated
                  "a class that is wrong at the release it names is restated"

              let noClass =
                  (renderBaseline "P" "v2.0.0: unchanged" docs).Replace("# class since v2.0.0: unchanged\n", "")

              Expect.equal
                  (approvedText b unmoved "P" (Some noClass) docs)
                  restated
                  "a header stating no class is restated"

              // The rows moved AFTER the newest release, and the header still names the older one.
              let before =
                  [ { Name = "a"
                      Hash = "sha256:0"
                      Canonical = """{"$type":"w"}""" } ]

              let movedSince _ p =
                  Some(renderBaseline p "v1.0.0: first snapshot" before)

              Expect.equal
                  (approvedText b movedSince "P" (Some(renderBaseline "P" "v1.0.0: breaking" docs)) docs)
                  (Ok(Some(renderBaseline "P" "v2.0.0: breaking" docs)))
                  "a package that moved since the newest release, its header naming an older one, is restated since the newest"
          }

          test
              "a header naming a release tag the clone does not hold is refused by name, never read as a first snapshot" {
              let docs =
                  [ { Name = "a"
                      Hash = "sha256:1"
                      Canonical = """{"$type":"x"}""" } ]

              // `git show` of a tag the clone does not hold answers nothing, exactly as a release without the file.
              let at tag p =
                  if tag = "v1.0.0" then
                      Some(renderBaseline p "v1.0.0: first snapshot" docs)
                  else
                      None

              let tags = set [ "v1.0.0" ]

              let refused (what: string) (r: Result<'a, string>) =
                  match r with
                  | Error why ->
                      Expect.stringContains why "v9.9.9" (what + ": the refusal names the absent tag")
                      Expect.stringContains why "git fetch --tags" (what + ": and the remedy")
                  | Ok v -> failtestf "%s answered %A for v9.9.9, a tag this clone does not hold" what v

              refused "statedClassIn" (statedClassIn tags at "v9.9.9" "P" docs)

              refused
                  "headerFault"
                  (headerFault { Newest = "v1.0.0"; Tags = tags } at "P" (renderBaseline "P" "v9.9.9: unchanged" docs))

              refused "basisFrom" (basisFrom (Some "v9.9.9") (Ok tags))
          }

          test "in an approval run the stated-class check reads only the packages the approval does not admit" {
              let packages = [ "Fuaran.Core.Query"; "Fuaran.Core.Wire" ]

              let under request =
                  checkedUnder (Approval.admitsFor request Approval.Wire) packages

              Expect.equal (under Approval.NotRequested) packages "no approval: every package is checked"

              Expect.equal
                  (under (Approval.Only [ "Fuaran.Core.Query" ]))
                  [ "Fuaran.Core.Wire" ]
                  "a filtered approval: the check reads the packages it leaves alone"

              Expect.equal
                  (under Approval.Everything)
                  []
                  "approving every package: the check reads no header the run is rewriting"
          }

          // ---- the classifier, pinned on the shapes the phase names ----

          test "go-red: Phase 213's rename, replayed against the pre-213 bytes, is BREAKING and named" {
              // The two moves 213 made, spelled as they were before it and as they are after.
              let pre =
                  [ { Name = "pipeline / Transform.Project"
                      Hash = "sha256:pre"
                      Canonical = """[{"$type":"project","cols":[{"as":"s","column":"s"}]}]""" }
                    { Name = "pipeline / Transform.Sort"
                      Hash = "sha256:pre-sort"
                      Canonical = """[{"$type":"sort","by":[{"col":"s","dir":"asc"}]}]""" } ]

              let post =
                  [ { Name = "pipeline / Transform.Project"
                      Hash = "sha256:post"
                      Canonical = """[{"$type":"project","columns":[{"as":"s","column":"s"}]}]""" }
                    { Name = "pipeline / Transform.Sort"
                      Hash = "sha256:post-sort"
                      Canonical = """[{"$type":"sort","by":[{"column":"s","dir":"asc"}]}]""" } ]

              let moves = classifyPackage pre post
              Expect.equal (headline moves) (Some Breaking) "a renamed member is breaking"

              let said = moves |> List.map describe |> String.concat "\n"
              Expect.stringContains said "$[]{project}.cols" "and the report names the project member that was renamed"
              Expect.stringContains said "$[]{sort}.by[].col" "and the sort key's"
          }

          test "an added optional member reads ADDITIVE" {
              let before =
                  [ { Name = "d"
                      Hash = "sha256:a"
                      Canonical = """{"$type":"limit","n":1}""" } ]

              let after =
                  [ { Name = "d"
                      Hash = "sha256:b"
                      Canonical = """{"$type":"limit","n":1,"offset":1}""" } ]

              let moves = classifyPackage before after
              Expect.equal (headline moves) (Some Additive) "a new member is additive"
              Expect.equal moves.Length 1 "one move — the new member's value is not a second one"
          }

          test "a new case reads ADDITIVE, a changed discriminator BREAKING, a re-rendered value BREAKING" {
              let d name canonical =
                  { Name = name
                    Hash = "sha256:" + canonical
                    Canonical = canonical }

              Expect.equal
                  (headline (
                      classifyPackage
                          [ d "a" """{"$type":"x"}""" ]
                          [ d "a" """{"$type":"x"}"""; d "b" """{"$type":"y"}""" ]
                  ))
                  (Some Additive)
                  "a document added is a case added"

              Expect.equal
                  (headline (classifyPackage [ d "a" """{"$type":"x"}""" ] [ d "a" """{"$type":"z"}""" ]))
                  (Some Breaking)
                  "a discriminator that changed is breaking"

              Expect.equal
                  (headline (classifyPackage [ d "a" """{"n":1.5}""" ] [ d "a" """{"n":1.50}""" ]))
                  (Some Breaking)
                  "the same member rendered to different bytes is breaking"

              Expect.equal
                  (classifyPackage [ d "old name" """{"$type":"x"}""" ] [ d "new name" """{"$type":"x"}""" ])
                  []
                  "an F# case renamed with its wire bytes untouched is not a wire move"

              Expect.equal
                  (headline (
                      classifyPackage
                          [ { Name = "a"
                              Hash = "sha256:1"
                              Canonical = "{}" } ]
                          [ { Name = "a"
                              Hash = "sha256:2"
                              Canonical = "{}" } ]
                  ))
                  (Some Breaking)
                  "identical structure emitted as different bytes is breaking — the hash sees what canonical form hides"
          } ]

// ---- Phase 299 — the parser held to the JSON grammar, and one integer reader ----------------------
//
// These are READ-side facts, so no wire baseline above sees them: the baselines pin what the
// packages EMIT. The grammar, the surrogate refusal and the invariant integer reader are pinned here,
// and — as vectors a host codec twin certifies against — in `conformance/refusals/`.

/// Run `f` with the current culture set to `name`, restoring the previous one however `f` ends.
let private underCulture (name: string) (f: unit -> 'a) : 'a =
    let saved = Globalization.CultureInfo.CurrentCulture
    Globalization.CultureInfo.CurrentCulture <- Globalization.CultureInfo name

    try
        f ()
    finally
        Globalization.CultureInfo.CurrentCulture <- saved

let private parseKind (text: string) : Result<JVal, JsonErrorKind> =
    match Json.read ReadOptions.strict text with
    | Ok v -> Ok v
    | Error(JsonRefusal.Malformed e) -> Error e.Kind
    | Error(JsonRefusal.LimitExceeded _) -> Error MaxDepthExceeded

[<Tests>]
let grammarTests =
    testList
        "Wire.parser grammar (Phase 299)"
        [ testCase "isJsonNumber is exactly the JSON number grammar"
          <| fun _ ->
              for tok in
                  [ "0"
                    "-0"
                    "7"
                    "-7"
                    "10"
                    "0.5"
                    "-0.5"
                    "1e5"
                    "1E+5"
                    "1e-5"
                    "1.25e10"
                    "9007199254740993" ] do
                  Expect.isTrue (Json.isJsonNumber tok) (sprintf "%s is a JSON number" tok)

              for tok in
                  [ ""
                    "-"
                    "01"
                    "-01"
                    "00"
                    "1."
                    ".5"
                    "-.5"
                    "1.e5"
                    "1e"
                    "1e+"
                    "+1"
                    "1e5.0"
                    "0x1"
                    "1_0" ] do
                  Expect.isFalse (Json.isJsonNumber tok) (sprintf "%s is not a JSON number" tok)

          testCase "the parser refuses a token outside the grammar as MalformedNumber, naming the token"
          <| fun _ ->
              for text in [ "01"; "-01"; "[00]"; "1."; "-.5"; "1.e5"; "{\"a\":01}" ] do
                  Expect.equal (parseKind text) (Error MalformedNumber) (sprintf "%s is refused" text)

              match Json.read ReadOptions.strict "01" with
              | Error(JsonRefusal.Malformed e) ->
                  Expect.equal e.Message "malformed number: 01" "the token, in the message it always had"
                  Expect.equal e.Position 2 "at the token's end"
              | other -> failtestf "01 answered %A" other

              Expect.equal (Json.parse "-0") (Ok(JInt 0)) "a lone zero, signed, is a number"
              Expect.equal (Json.parse "0.5") (Ok(JFloat 0.5)) "a zero before the point is a number"

          testCase "a lone or ill-ordered surrogate is refused as BadEscape, raw or escaped"
          <| fun _ ->
              let high = string (char 0xD83D)
              let low = string (char 0xDE00)
              let quoted (s: string) = "\"" + s + "\""

              for text in
                  [ quoted high
                    quoted low
                    quoted (low + high)
                    quoted (high + "z")
                    quoted (high + high)
                    quoted "\\uD800"
                    quoted "\\uDFFF"
                    quoted "\\uDE00\\uD83D"
                    quoted ("\\uD83D" + "\\n")
                    "{" + quoted high + ":1}" ] do
                  Expect.equal (parseKind text) (Error BadEscape) (sprintf "%A is refused" text)

              let pair = high + low
              Expect.equal (Json.parse (quoted pair)) (Ok(JStr pair)) "a raw pair is a character"
              Expect.equal (Json.parse (quoted "\\uD83D\\uDE00")) (Ok(JStr pair)) "an escaped pair is the same one"
              Expect.equal (Json.parse (quoted (high + "\\uDE00"))) (Ok(JStr pair)) "and a mixed one"

          // The go-red a culture probe needs: if neither culture moved the host reader, the probes
          // below would pass without measuring anything.
          testCase "the integer reader is the invariant one: -5 is JInt -5 under fa-IR and he-IL"
          <| fun _ ->
              let cultures = [ "fa-IR"; "he-IL" ]

              let hostReaderMoved =
                  cultures
                  |> List.exists (fun c -> underCulture c (fun () -> not (fst (Int32.TryParse "-5"))))

              Expect.isTrue hostReaderMoved "at least one culture reads -5 differently through the ambient reader"

              let documents =
                  [ "-5"
                    "[-1,-2147483648,2147483647,-2147483649,3000000000,-0]"
                    "{\"a\":-12,\"b\":[1,-2.5,-3e2]}" ]

              for c in cultures do
                  for d in documents do
                      Expect.equal
                          (underCulture c (fun () -> Json.parse d))
                          (Json.parse d)
                          (sprintf "%s parses the same under %s" d c)

                  Expect.equal (underCulture c (fun () -> Json.parse "-5")) (Ok(JInt -5)) (sprintf "-5 under %s" c)

                  Expect.equal
                      (underCulture c (fun () -> Versioning.Capability.tryParse "core@1.2"))
                      (Ok { Name = "core"; Major = 1; Minor = 2 })
                      (sprintf "a profile under %s" c)

              Expect.isError (Versioning.Capability.tryParse "core@ 1.2") "no white space in a profile's integers"
              Expect.equal (Json.readInt32 "-5") (Some -5) "the reader takes a sign"
              Expect.equal (Json.readInt32 "+5") (Some 5) "AllowLeadingSign, as the phase states it"
              Expect.equal (Json.readInt32 " 5") None "and nothing else"

          testCase "fuzzRoundTrip draws every surrogate class and both renderers, and holds"
          <| fun _ ->
              match Corpus.fuzzRoundTrip 299 3000 4 with
              | Ok() -> ()
              | Error m -> failtest m

          testCase "kindName, nonFiniteToken and firstNonFinite are one public definition each"
          <| fun _ ->
              Expect.equal
                  ([ JStr ""; JInt 0; JBool true; JFloat 0.5; JArr []; JObj [] ]
                   |> List.map JVal.kindName)
                  [ "string"; "int"; "bool"; "float"; "array"; "object" ]
                  "the kinds"

              Expect.equal
                  ([ nan; infinity; -infinity; 1.0 ] |> List.map JVal.nonFiniteToken)
                  [ Some "NaN"; Some "Infinity"; Some "-Infinity"; None ]
                  "the one spelling"

              Expect.equal
                  (Json.firstNonFinite (JObj [ "a", JArr [ JFloat 1.0; JFloat -infinity ]; "b", JFloat nan ]))
                  (Some("$[\"a\"][1]", "-Infinity"))
                  "the first, in document order, with its path"

              Expect.equal (FloatLayout.canonical nan) "\"NaN\"" "the canonical layout quotes the same token"

          // Phase 519 deleted the string-error twin (`Decode`) and its `Fault`; the typed layer's
          // string form spells the two structural faults in the words the twin's did.
          testCase "the typed layer's string form spells the structural faults"
          <| fun _ ->
              Expect.equal
                  (Decoder.describing (Decoder.field "x" Decoder.json) (JObj []))
                  (Error "missing property: x")
                  "the string form keeps its words"

              Expect.equal (Decoder.describing Decoder.str (JInt 1)) (Error "expected string, got int") "…all of them"

              Expect.equal (Decoder.describing Decoder.items (JInt 1)) (Error "expected array, got int") "a wrong kind"

              Expect.equal
                  (Decoder.describing (Decoder.field "x" Decoder.json) (JInt 1))
                  (Error "expected object, got int")
                  "a member read from a non-object" ]
