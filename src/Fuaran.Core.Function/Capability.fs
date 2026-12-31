namespace Fuaran.Core

// ============================================================================
//  Invocable capability (Phase 30) — `Fuaran.Core.Function` generalised from "a
//  signature you can project to a tool schema" into a *registrable, invocable
//  runtime capability* with a typed registry an agent can enumerate. This is how
//  arbitrary compute (model inference, scipy, custom numerics, any host body)
//  enters a Fuaran app without code on the wire: the wire carries a typed
//  declaration + invocation; the host provides the body, placed where it must run.
//  A non-`Deterministic` invocation's realized value is journaled through the
//  Phase 27 determinism-capture seam for exact replay. (Compute Layer spec §3–§5.)
// ============================================================================

/// Where a capability's body runs (spec §5) — a typed, portable placement contract, not a
/// deploy-time accident. A `ClientIsland` carries its sub-kind.
type IslandKind =
    /// Python in the browser; wire tag `pyodide`.
    | Pyodide
    /// F# compiled to JavaScript; wire tag `fable`.
    | Fable
    /// Plain JavaScript; wire tag `js`.
    | Js

/// Where the host runs a capability's body. The core only carries and round-trips it — no
/// operation here reads it — so routing by it is the host's.
type Placement =
    /// Run when the app is built, not on request; wire tag `buildTime`.
    | BuildTime
    /// Run on a server, so the body may answer `Pending`; wire tag `server`.
    | Server
    /// Run in the client without a code island; wire tag `clientDeclarative`.
    | ClientDeclarative
    /// Run in the client inside a code island of the given kind, so the body may answer `Pending`;
    /// wire tag `clientIsland` with the kind as `island`.
    | ClientIsland of IslandKind
    /// Served from a result computed ahead of time; wire tag `precomputed`.
    | Precomputed

/// What a capability answers (Phase 642, DECISIONS.md D253): a value in a space, or nothing. It is
/// stated in the one vocabulary a hole is (`ValueSpace`), so a result that is a tree of a kind is
/// `Value(SlotTree(Some kind))`. "Returns nothing" has this one spelling, `Nothing`, and on the wire
/// one document, `{"$type":"nothing"}`.
[<RequireQualifiedAccess>]
type Returns =
    /// The capability answers no value: a call made for its effect.
    | Nothing
    /// The capability answers a value in this space; the registries hold the space to the
    /// well-formedness a hole's is held to (`EmptyResult`, `NonFiniteResult`).
    | Value of space: ValueSpace

/// A registrable, invocable runtime capability. `Signature` (incl. its `Effect`) is reused
/// verbatim from the artifact-function surface; `Result` says what it answers; `Placement` routes
/// the host body. The wire carries this declaration + a typed invocation, never the body.
type Capability =
    {
        /// The registry key; a second registration under the same id is refused `DuplicateCapability`.
        Id: string
        /// The arguments it takes and the effect it declares; registration refuses a non-total one.
        Signature: Signature
        /// What it answers (Phase 642) — the one statement of it in Core: a function registry entry's
        /// result kind is derived from it, and a pipeline call's declared output is checked against it.
        Result: Returns
        /// Where its body runs; carried, never acted on, by the core.
        Placement: Placement
    }

    /// The capture-keying axis: the signature's effect determinism, DERIVED (Phase 295). It was a
    /// field the smart constructor filled, so a hand-built record could disagree with its own
    /// signature — journalled under one label, re-decoded under another, and refused by its own
    /// codec. A member cannot disagree.
    member c.Determinism: DeterminismSource = c.Signature.Effect.Determinism

/// Why a typed invocation (or a registration) was refused — total, names the failure and, where a
/// closed set is expected, enumerates the alternatives (GP5). Default-deny by shape: only a
/// registered id with in-space args dispatches.
type InvokeError =
    /// Dispatch named an id the registry does not hold; `known` lists every registered id, by id.
    | NoSuchCapability of id: string * known: string list
    /// Registration under an id the registry already holds; the registry is left unchanged.
    | DuplicateCapability of id: string
    /// An argument names no hole of the signature; `declared` lists every hole's qualified name
    /// (Phase 712, D281).
    | UnknownArg of name: string * declared: string list
    /// An argument's value `got` is not in its hole's `space`; for a slot, a tree of the wrong kind.
    | ArgOutOfSpace of name: string * space: ValueSpace * got: string
    /// These required holes, by qualified name, received no argument, in declaration order.
    | RequiredArgsUnbound of names: string list
    /// The hole cannot take a caller's value at all: an action hole, or a slot sent something that
    /// is not a `"kind"`-tagged object.
    | UninvocableArg of name: string
    /// The arguments validated and the body ran, answering `Failed reason`.
    | BodyFailed of reason: string
    /// A registration refused because the capability's signature is not total (Phase 295): the
    /// repeat holes it names, by qualified name, range over an unbounded count space, or an entry
    /// projects to no hole kind. Declared last, so every earlier case keeps its tag.
    | NonTotalCapability of id: string * names: string list
    /// A registration refused because the capability's signature is not a well-formed declaration
    /// (Phase 307): `Signature.validate`'s first fault — an ill-formed or repeated qualified name,
    /// two holes at one address, or an empty or non-finite space.
    | IllFormedCapability of id: string * fault: DeclarationFault
    /// An invocation binds this qualified name twice (Phase 307; by name since Phase 712). Refused
    /// before anything else is read of the second binding: one name takes one value, so which one
    /// was meant is not a question the seam answers, and a capture key over the list would depend
    /// on its order.
    | DuplicateArg of name: string
    /// The registry's policy DENIED the invocation (Phase 318): the gate named `policy` refused it,
    /// with `reason` and the `allowed` alternatives its guidance enumerates. Raised after the
    /// arguments validated and before the body: no body ran, and nothing was captured.
    | PolicyRefused of policy: string * reason: string * allowed: string list
    /// The registry's policy answered `NeedsApproval` for the invocation (Phase 318): the gate named
    /// `policy` will not let it run until an approval is given. Raised where `PolicyRefused` is, and
    /// with the same guarantee — no body ran.
    | ApprovalRequired of policy: string

/// What a model reads when an invocation is refused (Phase 251). The union names the failure and
/// carries the alternatives in its fields; `describe` turns a case into one plain sentence that
/// keeps both — every case that refuses against a closed set (`NoSuchCapability`, `UnknownArg`,
/// `ArgOutOfSpace`, `RequiredArgsUnbound`) names the members of that set, so the next attempt has
/// something to aim at. The wire form of the same value is `CapabilitySeamCodec.encodeInvokeError`.
module InvokeError =

    /// One sentence a model can act on, naming the failure and what would be accepted.
    let describe (e: InvokeError) : string =
        match e with
        | NoSuchCapability(id, []) ->
            "Refused: there is no tool '"
            + id
            + "' you may call. There are no tools you may call."
        | NoSuchCapability(id, known) ->
            "Refused: there is no tool '"
            + id
            + "' you may call. The tools you may call are "
            + SeamCodec.quoteAll known
            + "."
        | DuplicateCapability id -> "Refused: the tool '" + id + "' is registered twice."
        | UnknownArg(name, []) ->
            "Refused: '"
            + name
            + "' is not an argument of this tool. It takes no arguments."
        | UnknownArg(name, declared) ->
            "Refused: '"
            + name
            + "' is not an argument of this tool. Its arguments are "
            + SeamCodec.quoteAll declared
            + "."
        | ArgOutOfSpace(name, space, got) ->
            "Refused: argument '"
            + name
            + "' must be "
            + Space.describe space
            + "; you sent '"
            + got
            + "'."
        | RequiredArgsUnbound names -> "Refused: required arguments missing: " + SeamCodec.quoteAll names + "."
        | UninvocableArg name ->
            "Refused: argument '"
            + name
            + "' cannot take the value sent. A tree argument takes a JSON object with a \"kind\"; an action is bound by the host and never by a caller."
        | BodyFailed reason -> "Refused: the tool ran and failed: " + reason + "."
        | NonTotalCapability(id, names) ->
            "Refused: the tool '"
            + id
            + "' cannot be registered, because it is not total: "
            + SeamCodec.quoteAll names
            + " must each be a repeat over a bounded count, or a declared hole."
        | IllFormedCapability(id, fault) ->
            "Refused: the tool '"
            + id
            + "' cannot be registered, because its declaration is ill-formed: "
            + DeclarationFault.describe fault
            + "."
        | DuplicateArg name ->
            "Refused: argument '"
            + name
            + "' is given more than once. Give each argument once."
        | PolicyRefused(policy, reason, []) ->
            "Refused: the policy '" + policy + "' does not allow this: " + reason + "."
        | PolicyRefused(policy, reason, allowed) ->
            "Refused: the policy '"
            + policy
            + "' does not allow this: "
            + reason
            + ". What it allows instead: "
            + SeamCodec.quoteAll allowed
            + "."
        | ApprovalRequired policy ->
            "Refused: the policy '"
            + policy
            + "' requires an approval before this tool runs."

    /// A body's answer in the seam's outcome (Phase 388: the one projection every invoking path —
    /// `Capability.invoke`, `invokeTyped`, the registry's dispatch and `FunctionRegistry.dispatch` —
    /// settles through): `Ready` and `Pending` ride out unchanged, and `Failed m` is the typed
    /// `BodyFailed m`, so `Ok(Failed _)` is unreachable.
    let internal settle (d: Deferred<'v>) : Result<Deferred<'v>, InvokeError> =
        match d with
        | Ready v -> Ok(Ready v)
        | Pending -> Ok Pending
        | Failed m -> Error(BodyFailed m)

    /// The refusal a registry's policy makes, in this seam's error (Phase 318): a `Deny`'s guidance
    /// becomes `PolicyRefused` naming the gate, its message and its alternatives.
    let internal policyRefused (policy: string) (g: RejectionGuidance) : InvokeError =
        PolicyRefused(policy, g.Message, g.Alternatives)

    /// Every refusal, one sentence per line, in the order given — the reading of
    /// `Capability.validateArgsAll`'s answer, so a call with two bad arguments is answered once.
    let describeAll (es: InvokeError list) : string =
        es |> List.map describe |> String.concat "\n"

/// A validated argument, TYPED by the value space it was checked against (Phase 251) — what
/// `Capability.invokeWithArgs` hands a body, so the body reads the value `validateArgs` already
/// accepted instead of parsing the string again. `IntRange` arguments arrive as `IntValue`,
/// `FloatRange` as `FloatValue`, `StringLen` / `Enum` / `AnyString` as `TextValue`, and a
/// `SlotTree` argument as `TreeValue`, the parsed wire document (decoding it into the domain's node
/// stays the host's, per the witness pattern), and a `Document` argument as `DocumentValue`, the
/// parsed JSON document (decoding it into its type stays the type's owner's).
type ArgValue =
    /// An `IntRange` argument, within its bounds.
    | IntValue of int
    /// A `FloatRange` argument, finite and within its bounds.
    | FloatValue of float
    /// A `StringLen`, `Enum` or `AnyString` argument, exactly as sent.
    | TextValue of string
    /// A `SlotTree` argument, parsed but not decoded into any domain node.
    | TreeValue of JVal
    /// A `Document` argument (Phase 644), parsed but not decoded into any type.
    | DocumentValue of JVal

/// The invocable-capability surface: the typed registry (populate + enumerate + dispatch), the
/// arg-validation contract, the Phase 27 capture keying, and the wire codec. Additive over the
/// `Function` surface; FSharp.Core-only, Fable-clean.
module Capability =

    /// Build a capability. Its `Determinism` is the signature's effect determinism, by derivation
    /// (Phase 295), so the two cannot disagree. The result is declared (Phase 642): there is no
    /// capability without one, and `Returns.Nothing` is how one that answers no value says so.
    let create (id: string) (sg: Signature) (placement: Placement) (result: Returns) : Capability =
        { Id = id
          Signature = sg
          Result = result
          Placement = placement }

    /// The entries that make a signature non-total (Phase 295): a repeat over an unbounded count
    /// space, or an entry that projects to no hole kind, by qualified name (Phase 712). Empty exactly
    /// when `Function.isTotal`.
    let internal nonTotalNames (sg: Signature) : string list =
        sg.Holes
        |> List.filter (fun e -> not (Function.isTotalEntry e))
        |> List.map _.Name

    /// Why a declared result is not well-formed (Phase 642): a value space `Space.wellFormed`
    /// refuses, named as the hole faults are; `Returns.Nothing` is always well-formed.
    let internal resultFault (result: Returns) : DeclarationFault option =
        match result with
        | Returns.Nothing -> None
        | Returns.Value space ->
            match Space.wellFormed space with
            | Ok() -> None
            | Error SpaceFault.Empty -> Some(EmptyResult space)
            | Error SpaceFault.NonFinite -> Some NonFiniteResult

    /// THE admission gate (Phase 307; one function since Phase 385, D111): totality first
    /// (`NonTotalCapability`, naming the non-total entries), then well-formedness
    /// (`Signature.validate`, then the declared result's space — Phase 642 — each refused
    /// `IllFormedCapability`), for a declaration under `id`. `None` admits. Both registries run it
    /// through `admissionFault`, and `CapabilityCodec`'s capability reader runs it over the signature
    /// and result it has just read, so a reader never admits what a registry refuses and refuses it
    /// with the registry's own error.
    let internal admissionOf (id: string) (sg: Signature) (result: Returns) : InvokeError option =
        match nonTotalNames sg with
        | _ :: _ as names -> Some(NonTotalCapability(id, names))
        | [] ->
            match Signature.validate sg with
            | Error fault -> Some(IllFormedCapability(id, fault))
            | Ok() -> resultFault result |> Option.map (fun fault -> IllFormedCapability(id, fault))

    /// `admissionOf`'s signature half: what the capability reader runs before it reads the result,
    /// so a signature fault is answered before a result's (Phase 642). `Returns.Nothing` has no
    /// fault, so this is exactly the gate over the signature alone.
    let internal signatureAdmissionOf (id: string) (sg: Signature) : InvokeError option =
        admissionOf id sg Returns.Nothing

    /// `admissionOf` over a built capability — what both registries run at `register` / `replace`.
    let internal admissionFault (c: Capability) : InvokeError option = admissionOf c.Id c.Signature c.Result

    /// The space an argument for this entry is checked against: its own, or — for a slot entry built
    /// by hand before Phase 229, which carries none — the `SlotTree` of its constraint, so the
    /// spaceless slot is invocable exactly as a derived one is (Phase 307). An action entry has none.
    let private argSpace (h: SigEntry) : ValueSpace option = h.Space

    /// The entry an argument binds: the one whose qualified name it carries (Phase 712, D281).
    let private entryNamed (c: Capability) (name: string) : SigEntry option =
        c.Signature.Holes |> List.tryFind (fun h -> h.Name = name)

    /// Every name an argument list binds more than once, at each repeat, in list order (Phase 307;
    /// `repeatedAddrs` until Phase 712, when the capability seam's arguments became keyed by qualified
    /// name) — empty exactly when the names are distinct. The one duplicate check both seams and the
    /// pipeline run (`DuplicateArg`, `DuplicateParam`).
    let repeatedNames (args: (string * 'v) list) : string list =
        args
        |> List.fold
            (fun (seen: Set<string>, acc) (name, _) ->
                if seen.Contains name then
                    seen, name :: acc
                else
                    seen.Add name, acc)
            (Set.empty, [])
        |> snd
        |> List.rev

    /// The fields of an invocation's canonical pre-image: two per binding (the hole's qualified
    /// name, then the value's canonical spelling in its hole's space where it has one — Phase 295),
    /// name sorted. The capability grammar (D173), with no shape prefix; `invocationKey` hashes them
    /// and `invocationPreimage` keeps them.
    let private bindingFields (c: Capability) (args: (string * string) list) : string list =
        let spelled (n: string, v: string) =
            match entryNamed c n |> Option.bind _.Space with
            | Some space -> n, (Space.canonical space v |> Option.defaultValue v)
            | None -> n, v

        args
        |> List.map spelled
        |> List.sortBy fst
        |> List.collect (fun (n, v) -> [ n; v ])

    /// The Phase 27 determinism label this capability keys its captures on: `Effect.determinismTag` of its
    /// determinism set — `"deterministic"` for the empty set, else its factors joined by `+` in canonical
    /// order (`"clock"`, `"clock+random"`, …; Phase 319).
    let determinismTag (c: Capability) : string = Effect.determinismTag c.Determinism

    /// The effect-identity key the Phase 27 capture seam journals a non-deterministic invocation
    /// under: the capability id + a hash of the canonical (name-sorted) pre-image, built by
    /// `Hash.keyedBy` (Phase 510) — two fields per binding (the hole's qualified name, the value).
    /// So two invocations with the same args replay the same captured value, and the pre-image is
    /// INJECTIVE (Phase 225, `invocation_key_injective` in `proofs/Capability.fst`): distinct
    /// argument sets never share one, whatever their values contain. That two distinct pre-images
    /// hash apart is a property of `Hash.fnv1a` and is not claimed: the key FINDS a capture, and what
    /// decides whose it is is `invocationPreimage` (Phase 825), which the keyed journal binds an attempt
    /// to and which a consumer of the positional journal threads as `EffectCapture.captureEffect`'s `eff`.
    ///
    /// Since Phase 295 each argument is keyed by its CANONICAL spelling in its hole's space
    /// (`Space.canonical`) where it has one — `05` and `5` for an integer hole, `1.50` and `1.5`
    /// for a number hole, are one value and one key — and by its own spelling otherwise, so
    /// injectivity holds over the canonical argument lists.
    let invocationKey (c: Capability) (args: (string * string) list) : string =
        Hash.keyedBy c.Id (bindingFields c args)

    /// The IDENTITY of one invocation (Phase 638) — what a `Grant` is for: the capability id, then
    /// the fields `invocationKey` hashes (each binding's qualified name and canonical spelling, name
    /// sorted), as one canonical pre-image (`Hash.canonicalFields`). No hash is taken, so it is
    /// INJECTIVE outright: two invocations share an identity only when they name one capability id
    /// and carry the same canonical bindings (`invocation_identity_injective` in
    /// `proofs/Capability.fst`). `invocationKey` ends in a 32-bit cache hash a second pre-image of
    /// which is cheap to find, so an approval is never bound to it.
    let invocationPreimage (c: Capability) (args: (string * string) list) : string =
        Hash.canonicalFields (c.Id :: bindingFields c args)

    /// The grant for exactly this invocation of `c` (Phase 638): `Grant.ofInvocation` of its
    /// `invocationPreimage`. What a host mints when an approval is given for a previewed invocation.
    let grant (c: Capability) (args: (string * string) list) : Grant =
        Grant.ofInvocation (invocationPreimage c args)

    /// Validate typed `args` (qualified name → string value; Phase 712, D281) against the
    /// capability's signature *before* dispatch: every arg must name a declared data hole, once
    /// (`DuplicateArg` otherwise, Phase 307 — so the argument list `invocationKey` keys is one with
    /// distinct names, the hypothesis its determinism rests on), and lie in its space; every
    /// required hole must be bound. A slot hole is invocable since Phase 229: its space is
    /// `SlotTree`, so its argument is a wire document (a `"kind"`-tagged object) whose kind
    /// satisfies the constraint — a tree of the wrong kind is `ArgOutOfSpace` naming the hole and
    /// the `SlotTree` constraint, and an argument that is no tree at all (a scalar, a malformed
    /// document) is `UninvocableArg`. A hole in a `Document` space (Phase 644) has no such second
    /// refusal: a string that is no document is `ArgOutOfSpace` carrying the space, whose
    /// description says what would be accepted. A spaceless entry (an action hole) stays
    /// `UninvocableArg` for every argument. The host validates this before running any body
    /// (default-deny by shape, FGP 3). `Required` is checked as the hole's PRESENCE among the args,
    /// which here is presence of a value: an arg is a string checked against its space, and a value
    /// space has no absent marker, so a required hole cannot be bound to "no value" the way a
    /// `Query` param bound to `Null` could before Phase 226.
    let validateArgs (c: Capability) (args: (string * string) list) : Result<unit, InvokeError> =
        let holes = c.Signature.Holes
        let declared = holes |> List.map _.Name
        let argMap = Map.ofList args

        // 0. every name is bound once (Phase 307): the first repeated name, at its second
        //    occurrence, is `DuplicateArg`, before any value is read.
        // 1. every arg names a declared hole, and that hole takes a scalar value in-space.
        let rec checkArgs =
            function
            | [] -> Ok()
            | (name, value) :: rest ->
                match entryNamed c name with
                | None -> Error(UnknownArg(name, declared))
                | Some h ->
                    match argSpace h with
                    | None -> Error(UninvocableArg name) // a spaceless (action) hole
                    | Some(SlotTree _) when (Space.slotKindOf value).IsNone -> Error(UninvocableArg name) // no tree
                    | Some space ->
                        if Space.validate space value then
                            checkArgs rest
                        else
                            Error(ArgOutOfSpace(name, space, value))

        match repeatedNames args with
        | dup :: _ -> Error(DuplicateArg dup)
        | [] -> checkArgs args
        |> Result.bind (fun () ->
            // 2. every required hole is bound.
            let unbound =
                holes
                |> List.filter (fun h -> h.Required && not (Map.containsKey h.Name argMap))
                |> List.map _.Name

            if List.isEmpty unbound then
                Ok()
            else
                Error(RequiredArgsUnbound unbound))

    /// Invoke a capability: validate the args, then run the host `body`. Deterministic capabilities
    /// re-evaluate freely; for a non-`Deterministic` capability the caller journals the realized
    /// value via `EffectCapture.captureEffect` under `invocationPreimage` + `determinismTag` (Phase 27),
    /// so the invocation replays exactly. A body failure is a named `BodyFailed`, never a throw.
    ///
    /// **The body must be TOTAL (Phase 307).** The seam does not wrap it: a body that throws
    /// propagates the exception to the caller, unconverted, because catching every exception would
    /// also catch the ones a host means to escape (cancellation, its own fatal faults). A body
    /// reports failure by answering `Failed reason`, which is `BodyFailed reason` here. The proved
    /// model's body is `Tot`, and this obligation is the assumption that ties the two
    /// (`proofs.json`, `capability-body-total`).
    ///
    /// Since Phase 210 the body answers in the `Deferred` envelope declared above — a body placed on
    /// a `Server` or in a `ClientIsland` cannot settle synchronously, and `Deferred` was put in this
    /// package for exactly that. A synchronous body wraps its value in `Ready`. The ASYNC axis rides
    /// the envelope; the ERROR axis stays typed on the outer `Result`, with a body's `Failed m`
    /// projected into the enumerated `BodyFailed m`. So an invocation has exactly three outcomes —
    /// SETTLED (`Ok(Ready v)`), PENDING (`Ok Pending`) and REFUSED (`Error e`, typed) — and
    /// `Ok(Failed _)` is unreachable by construction, which `capabilityLaws` certifies and
    /// `proofs/Capability.fst`'s `invoke_never_ok_failed` proves rather than this comment asserting.
    /// The same shape `Query.invoke` carries (Phase 198): one async shape across both seams.
    let invoke
        (c: Capability)
        (args: (string * string) list)
        (body: unit -> Deferred<'v>)
        : Result<Deferred<'v>, InvokeError> =
        validateArgs c args |> Result.bind (fun () -> InvokeError.settle (body ()))

    // ---- every refusal at once, and the validated arguments handed on (Phase 251) ----

    /// The refusal one argument earns on its own, by the rules `validateArgs` applies to it.
    let internal argFault (c: Capability) (declared: string list) (name: string, value: string) : InvokeError option =
        match entryNamed c name with
        | None -> Some(UnknownArg(name, declared))
        | Some h ->
            match argSpace h with
            | None -> Some(UninvocableArg name)
            | Some(SlotTree _) when (Space.slotKindOf value).IsNone -> Some(UninvocableArg name)
            | Some space ->
                if Space.validate space value then
                    None
                else
                    Some(ArgOutOfSpace(name, space, value))

    /// Validate as `validateArgs` does, but answer with EVERY refusal rather than the first: a
    /// `DuplicateArg` per repeated name (Phase 307), then one per refused argument, in argument
    /// order, then `RequiredArgsUnbound` naming every required
    /// hole left out. So a call with two bad arguments is refused naming both, and a model needs one
    /// round trip, not two. The first-failure form is kept, and the two agree by construction of
    /// their order: the head of this list is exactly `validateArgs`'s refusal, and `Ok ()` here is
    /// `Ok ()` there.
    let validateArgsAll (c: Capability) (args: (string * string) list) : Result<unit, InvokeError list> =
        let holes = c.Signature.Holes
        let declared = holes |> List.map _.Name
        let argMap = Map.ofList args

        // Every repeated name first (Phase 307), as `validateArgs` checks it first; then one
        // refusal per argument, in order.
        let faults =
            (repeatedNames args |> List.map DuplicateArg)
            @ (args |> List.choose (argFault c declared))

        let unbound =
            holes
            |> List.filter (fun h -> h.Required && not (Map.containsKey h.Name argMap))
            |> List.map _.Name

        let all =
            if List.isEmpty unbound then
                faults
            else
                faults @ [ RequiredArgsUnbound unbound ]

        if List.isEmpty all then Ok() else Error all

    /// One argument as the value its space admits, or `None` where the string is not in it.
    let private typedValue (space: ValueSpace option) (value: string) : ArgValue option =
        match space with
        | Some(IntRange _) -> Space.readInt value |> Option.map IntValue
        | Some(FloatRange _) -> Space.readFloat value |> Option.map FloatValue
        | Some(StringLen _)
        | Some(Enum _)
        | Some AnyString -> Some(TextValue value)
        | Some(SlotTree _) ->
            match Json.parse value with
            | Ok el -> Some(TreeValue el)
            | Error _ -> None
        | Some(Document _) ->
            match Json.parse value with
            | Ok el -> Some(DocumentValue el)
            | Error _ -> None
        | None -> None

    /// Validate `args` (`validateArgs`), then type each one by the space it was checked against —
    /// the list `invokeWithArgs` hands a body, in argument order, each keyed by the qualified name
    /// it was sent under. The parses are the ones `Space.validate` made, so an argument that
    /// validated always types; were one ever not to, it is refused as `ArgOutOfSpace` rather than
    /// handed on untyped.
    let typeArgs (c: Capability) (args: (string * string) list) : Result<(string * ArgValue) list, InvokeError> =
        validateArgs c args
        |> Result.bind (fun () ->
            let rec go (acc: (string * ArgValue) list) =
                function
                | [] -> Ok(List.rev acc)
                | (name, value) :: rest ->
                    let space = entryNamed c name |> Option.bind argSpace

                    match typedValue space value with
                    | Some v -> go ((name, v) :: acc) rest
                    | None ->
                        match space with
                        | Some sp -> Error(ArgOutOfSpace(name, sp, value))
                        | None -> Error(UninvocableArg name)

            go [] args)

    /// `invoke`, with the body handed the validated arguments, typed (`typeArgs`) — so the body
    /// reads the values validation accepted instead of closing over the caller's list and parsing it
    /// again, and the list it reads is the list that was checked. Additive beside `invoke`; the same
    /// three outcomes, and a body's `Failed m` is projected into `BodyFailed m` exactly as there.
    let invokeWithArgs
        (c: Capability)
        (args: (string * string) list)
        (body: (string * ArgValue) list -> Deferred<'v>)
        : Result<Deferred<'v>, InvokeError> =
        typeArgs c args |> Result.bind (fun typed -> InvokeError.settle (body typed))

/// A typed capability registry — the discovery surface an agent enumerates (the compute analogue of
/// node-introspection): "what compute may I invoke, with what typed args". Default-deny by shape on
/// dispatch — only a registered id resolves.
///
/// OPAQUE since `0.37.0` (Phase 386), with `FunctionRegistry`'s shape (Phase 316): the map and the
/// policy are reachable only through this module's verbs, so `register` — and its admission gate —
/// is the only way a capability gets in. While the record was public, `{ r with Capabilities =
/// Map.add id c r.Capabilities }` admitted a capability no gate had seen, which is the default-deny
/// promise broken by construction. Since Phase 509 it is a `Seam` over `Capability`, in this seam's
/// vocabulary (`CapabilityRegistry.vocabulary`), and every verb below forwards to it.
type CapabilityRegistry<'Ctx> =
    private
        {
            /// The capabilities keyed by `Capability.Id` — each admitted by `register`, so each is
            /// total — and the gates every dispatch runs after validation and before the body, with
            /// the observers a refusal reaches (Phase 318).
            Seam: Seam<'Ctx, Capability, (string * string) list, InvokeError>
        }

/// Populate / enumerate / dispatch the capability registry (named `Registry` until Phase 295; the
/// obsolete alias left at `0.37.0`). `ModuleSuffix`, so the module and the type share a name, as
/// `FunctionRegistry` does.
[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module CapabilityRegistry =

    /// The capability seam's vocabulary (Phase 509): `NoSuchCapability` / `DuplicateCapability`,
    /// `Capability.admissionFault` as the registration gate, `Capability.validateArgs` before the
    /// policy, and `PolicyRefused` / `ApprovalRequired` for its gates. `FunctionRegistry` answers in
    /// it too.
    let internal vocabulary: SeamVocabulary<Capability, (string * string) list, InvokeError> =
        { Id = _.Id
          NoSuch = fun id known -> NoSuchCapability(id, known)
          Duplicate = DuplicateCapability
          Admission = Capability.admissionFault
          Validate = Capability.validateArgs
          Refused = InvokeError.policyRefused
          Approval = ApprovalRequired
          Invocation = Capability.invocationPreimage
          Describe = InvokeError.describe }

    /// How the capability seam journals (Phase 318): under `Capability.determinismTag` and
    /// `Capability.invocationKey`, bound to `Capability.invocationPreimage` (Phase 825), a body's
    /// `Failed m` recorded as `m` and replayed as `BodyFailed m`.
    /// A body's answer settles through `InvokeError.settle`, whose only refusal is `BodyFailed`, so
    /// `Record` reads no other case; one it were handed is recorded as its sentence.
    let internal capture: SeamCapture<Capability, (string * string) list, InvokeError> =
        { Label = Capability.determinismTag
          Key = Capability.invocationKey
          Identity = Capability.invocationPreimage
          Record =
            function
            | BodyFailed m -> m
            | e -> InvokeError.describe e
          Read = BodyFailed }

    /// The registry with no capabilities: every dispatch through it is `NoSuchCapability` with an
    /// empty `known` list.
    let empty<'Ctx> : CapabilityRegistry<'Ctx> = { Seam = Seam.create vocabulary }

    let private lift (r: Result<Seam<'Ctx, Capability, (string * string) list, InvokeError>, InvokeError>) =
        r |> Result.map (fun s -> { Seam = s })

    /// Register a capability — additive, no silent overwrite (a duplicate id is a named error), and
    /// only a TOTAL one (Phase 295): a capability whose signature carries a repeat over no count
    /// space is refused `NonTotalCapability`, naming the holes, rather than dispatched. And only a
    /// WELL-FORMED one (Phase 307): a signature `Signature.validate` refuses — an empty or
    /// non-finite space, an ill-formed or repeated qualified name, two holes at one address — is
    /// `IllFormedCapability`.
    let register (c: Capability) (r: CapabilityRegistry<'Ctx>) : Result<CapabilityRegistry<'Ctx>, InvokeError> =
        Seam.register c r.Seam |> lift

    // ---- the policy gate (Phase 318) ----

    /// `r` with `gate` added to the gates every dispatch runs (`RegistryPolicy.withGate`). A gate runs
    /// after the arguments validate and before the body, and the decision is the join over every
    /// gate — so adding one can only refuse more: an invocation `r` refused under a context, the
    /// result refuses under it. A gate that reads no context is `PolicyGate.ignoringContext`.
    let withGate
        (gate: PolicyGate<'Ctx, Capability, (string * string) list>)
        (r: CapabilityRegistry<'Ctx>)
        : CapabilityRegistry<'Ctx> =
        { Seam = Seam.withGate gate r.Seam }

    /// `r` with `observe` told of every invocation its policy refuses — a `Deny` or a
    /// `NeedsApproval` — before the refusal is returned. A refusal for any other reason (an unknown
    /// id, an argument out of space) is not a policy refusal and reaches no observer.
    let onDenied
        (observe: PolicyDenial<'Ctx, (string * string) list> -> unit)
        (r: CapabilityRegistry<'Ctx>)
        : CapabilityRegistry<'Ctx> =
        { Seam = Seam.onDenied observe r.Seam }

    /// `r` as the one context `ctx` sees it (Phase 638): the same capabilities, every gate deciding
    /// as it does under `ctx`. The result takes the `unit` context and decides and dispatches
    /// exactly as `r` does under `ctx` — the registry a conformance witness is handed, and the view
    /// a host gives a caller that must not choose its own context.
    let under (ctx: 'Ctx) (r: CapabilityRegistry<'Ctx>) : CapabilityRegistry<unit> = { Seam = Seam.under ctx r.Seam }

    /// What the registry would decide for an invocation, without dispatching it (Phase 318) — the
    /// meeting point of default-deny by shape and the policy gate: an id the
    /// registry does not hold is a `Deny` whose guidance is `NoSuchCapability`'s sentence with the
    /// registered ids as its alternatives; an invocation whose arguments do not validate is a
    /// `Deny` with the validation refusal's sentence; otherwise the gates' join under `ctx`, with a
    /// `NeedsApproval` lifted to `Allow` when `grant` is for exactly this invocation (Phase 638:
    /// `Capability.grant`). A `Deny` is lifted by no grant and an `Allow` is changed by none. No
    /// observer is told. The decision is a total function of the capability, the arguments, the
    /// context and the grant, and reads nothing else.
    let decide
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        : PolicyDecision =
        Seam.decide r.Seam ctx grant id args

    /// The registry's NAMED decision for an invocation, read without dispatching it (Phase 650): `Ok`
    /// of the name of the gate that made the decision and the decision `decide` answers — the first
    /// gate of the most restrictive rank, `""` when every gate allows — or, where no gate decided, the
    /// refusal `dispatch` gives: `NoSuchCapability` naming the registered ids for an unregistered
    /// id, the validation refusal for arguments that do not validate. It reads `grant` as `decide`
    /// does: a `NeedsApproval` `grant` is for exactly this invocation is lifted to `Allow`, and its
    /// name is kept. No observer is told.
    ///
    /// **Advisory.** It answers what a dispatch made now would decide, from the one function a
    /// dispatch judges by, so `dispatch` refuses `PolicyRefused(name, guidance)` for
    /// `Ok(name, Deny guidance)` and `ApprovalRequired name` for `Ok(name, NeedsApproval)`, and runs
    /// the body for `Ok(_, Allow)`. But `dispatch` decides again and is authoritative: a host never
    /// admits a call on this read alone.
    let decideNamed
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        : Result<string * PolicyDecision, InvokeError> =
        Seam.decideNamed r.Seam ctx grant id args

    /// The capability registered under exactly `id` (ordinal, case-sensitive), or `None`.
    let tryFind (id: string) (r: CapabilityRegistry<'Ctx>) : Capability option = Seam.tryFind id r.Seam

    /// Enumerate the registry in a stable order (by id) — the discovery surface; stability is part
    /// of the contract (`capabilityLaws` certifies it).
    let enumerate (r: CapabilityRegistry<'Ctx>) : Capability list = Seam.enumerate r.Seam

    /// Dispatch an invocation through the registry: resolve the id (default-deny — an unregistered
    /// id is `NoSuchCapability`, whatever is presented), validate the arguments, run the policy's
    /// gates under `ctx` (Phase 318 — a `Deny` is `PolicyRefused`, whatever is presented; a
    /// `NeedsApproval` is `ApprovalRequired` unless `grant` is for exactly this invocation, Phase
    /// 638; a refusal reaches every `onDenied` observer), and only then the body. With no gate this
    /// is `Capability.invoke` exactly, under every context and grant. The host body is supplied by the caller per the resolved capability's placement, and
    /// answers in the `Deferred` envelope (Phase 210 — the same three outcomes `Capability.invoke`
    /// documents).
    let dispatch
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        (body: Capability -> unit -> Deferred<'v>)
        : Result<Deferred<'v>, InvokeError> =
        Seam.dispatch r.Seam ctx grant id args (fun c -> InvokeError.settle (body c ()))

    /// `dispatch`, with the body handed the resolved capability and the validated arguments, typed
    /// (`Capability.typeArgs`, Phase 251). Additive beside `dispatch`; default-deny and gated the
    /// same (Phase 318: the gate runs after the arguments validate, before the body). The arguments
    /// are typed after the gate; an argument that validated always types (`Capability.typeArgs`).
    let dispatchWithArgs
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        (body: Capability -> (string * ArgValue) list -> Deferred<'v>)
        : Result<Deferred<'v>, InvokeError> =
        Seam.dispatch r.Seam ctx grant id args (fun c ->
            Capability.typeArgs c args
            |> Result.bind (fun typed -> InvokeError.settle (body c typed)))

    // ---- invocation-keyed capture (Phase 318) ----

    /// `dispatch`, journalling the invocation in the KEYED capture journal (Phase 318) under
    /// `Capability.invocationKey` and the capability's `determinismTag`: the attempt is journalled
    /// after the id resolved, the arguments validated and the policy admitted the invocation, and
    /// before the body runs; the body's answer settles it — `Ready v` as `Completed` (`encode v`),
    /// `Failed m` as `Refused m` — and a `Pending` answer leaves the attempt open, with the returned
    /// `Ticket` (`key`, occurrence) the one `KeyedCapture.settleEffectKeyed` settles it with later. A
    /// refusal before the body journals nothing, so a policy refusal leaves no capture; a
    /// deterministic capability journals nothing either (`Ticket = None`). The `Outcome` is exactly
    /// `dispatch`'s; a `CapturedDispatch` since Phase 391.
    ///
    /// The journal is chained under `cfg`, the config the caller's journal is written and verified under
    /// (Phase 762, DECISIONS.md D300).
    let dispatchCapturedIn
        (cfg: StreamConfig)
        (hashFn: HashFn)
        (encode: 'v -> string)
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        (body: Capability -> unit -> Deferred<'v>)
        (journal: KeyedCapture list)
        : CapturedDispatch<'v, InvokeError> =
        Seam.dispatchCapturedIn
            cfg
            hashFn
            encode
            capture
            r.Seam
            ctx
            grant
            id
            args
            (fun c -> InvokeError.settle (body c ()))
            journal

    /// `dispatchCapturedIn` under `StreamConfig.canonical`: the journal this entry has written since
    /// Phase 318.
    let dispatchCaptured
        (hashFn: HashFn)
        (encode: 'v -> string)
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        (body: Capability -> unit -> Deferred<'v>)
        (journal: KeyedCapture list)
        : CapturedDispatch<'v, InvokeError> =
        dispatchCapturedIn StreamConfig.canonical hashFn encode r ctx grant id args body journal

    /// REPLAY an invocation from the keyed capture journal instead of running its body (Phase 318) —
    /// so a `Network` capability's replay is exact. The id resolves, the arguments validate and the
    /// policy runs exactly as `dispatch` (a refusal there is answered as `dispatch` answers it, and
    /// consults no journal); then a non-deterministic capability is answered from the journal by its
    /// invocation key: a completion as `Ready`, a recorded refusal as the same `BodyFailed`, an attempt
    /// that never settled as `Pending`. A deterministic capability runs `body` live, as a reproducible
    /// effect may. A journal that cannot answer is `ReplayFailure.Unanswered` with the
    /// `KeyedCaptureFault` — `NoCapture` for an invocation never captured, `Exhausted` past the
    /// recorded ones, `IdentityMismatch` for a capture of another invocation with the same key (Phase
    /// 825) — never a live call; every refusal of the seam, live or recorded, is
    /// `ReplayFailure.Refused`. A `ReplayedDispatch` since Phase 391: one `Result`, and the cursor
    /// beside it whatever the outcome.
    let dispatchReplayed
        (decode: string -> Result<'v, string>)
        (r: CapabilityRegistry<'Ctx>)
        (ctx: 'Ctx)
        (grant: Grant option)
        (id: string)
        (args: (string * string) list)
        (body: Capability -> unit -> Deferred<'v>)
        (cursor: Map<string, int>)
        (journal: KeyedCapture list)
        : ReplayedDispatch<'v, InvokeError> =
        Seam.dispatchReplayed
            decode
            capture
            r.Seam
            ctx
            grant
            id
            args
            (fun c -> InvokeError.settle (body c ()))
            cursor
            journal

    // ---- the lifecycle (Phase 316): a registry is a lattice, not an append log ----

    /// Remove the capability registered under `id` — refused `NoSuchCapability(id, known)` when the
    /// registry does not hold it, naming every id it does hold. Removing a capability just
    /// registered gives back the registry it was registered into.
    let unregister (id: string) (r: CapabilityRegistry<'Ctx>) : Result<CapabilityRegistry<'Ctx>, InvokeError> =
        Seam.unregister id r.Seam |> lift

    /// Swap the capability registered under `c.Id` for `c` — the hot-reload verb. Refused
    /// `NoSuchCapability` when the id is not registered, and held to the admission gate `register`
    /// runs (`NonTotalCapability`, `IllFormedCapability`), so a replacement can admit nothing a
    /// registration would refuse. On a refusal the registry is unchanged.
    let replace (c: Capability) (r: CapabilityRegistry<'Ctx>) : Result<CapabilityRegistry<'Ctx>, InvokeError> =
        Seam.replace c r.Seam |> lift

    /// The registry narrowed to the ids in `keep` — a session- or actor-scoped default-deny is a
    /// `restrict` of the host's registry. An id in `keep` the registry does not hold is ignored, so
    /// the result enumerates a subset of what `r` enumerates and dispatches nothing `r` would refuse.
    let restrict (keep: Set<string>) (r: CapabilityRegistry<'Ctx>) : CapabilityRegistry<'Ctx> =
        { Seam = Seam.restrict keep r.Seam }

    /// The join of two registries whose ids are disjoint — refused `DuplicateCapability` naming the
    /// first id, in id order, that both hold (no silent overwrite, as `register`). Associative. The
    /// union runs BOTH registries' gates and tells both registries' observers (Phase 318,
    /// `RegistryPolicy.combine`), so it refuses every invocation either registry's policy refused.
    let union
        (a: CapabilityRegistry<'Ctx>)
        (b: CapabilityRegistry<'Ctx>)
        : Result<CapabilityRegistry<'Ctx>, InvokeError> =
        Seam.union a.Seam b.Seam |> lift

/// How a seam codec treats a member it does not know (Phase 251). `Lenient` — the default, and
/// what every decoder without a policy argument does — ignores it, so a reader tolerates a writer
/// one version ahead. `Strict` refuses it, naming the member and the members that WOULD be read:
/// for input from a model, an ignored member is a claim that silently went unread (an `"actor"`
/// beside an invocation, say), and the refusal is what tells the model so.
[<RequireQualifiedAccess>]
type ReadPolicy =
    /// Read past members the decoder does not know; the policy of every reader without a policy argument.
    | Lenient
    /// Refuse the first unknown member, naming it and the members that would have been read.
    | Strict
