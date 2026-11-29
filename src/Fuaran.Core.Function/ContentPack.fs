namespace Fuaran.Core

// ============================================================================
//  Content-pack packaging contract (Phase 57) — a content pack distributes as a
//  set of CURRIED artifact-functions (`FunctionRegistry.narrow`, Phase
//  24/50 — the content-pack formalism) plus a manifest, loading into the
//  signature-typed registry through ONE mechanism across domains (music Artist
//  Packs, legal house-style, CAD manufacturability, a future Model domain's
//  regulatory packs, …) rather than a per-domain bespoke format.
//
//  The contract carries NO pack CONTENT (FGP 6, open-core boundary): a
//  `PackedFunction` names a base function by id, the holes it binds (by qualified
//  name, as the capability seam names them — Phase 712), and the base signature
//  VERSION it was curried against. The curried bodies + rules + payload stay
//  registry-side / domain-side — none of it rides on the manifest, which is just
//  ids, hole names, and version tags. The
//  abstractions package therefore depends on no domain payload.
//
//  A pack pins the base signature's FINGERPRINT (its canonical tool-schema shape).
//  Loading recomputes the live fingerprint and refuses a mismatch, so a pack
//  authored against a base signature that has since changed shape fails the load
//  LOUDLY rather than binding against holes that no longer mean what the pack
//  assumed ("never a silent stale binding" — the Fork-2 hygiene contract at the
//  distribution boundary).
//
//  The fingerprint is a hash of RENDERED bytes, so a pin names the encoding
//  profile it was computed under (D294) and loading recomputes under that one.
//  A pin therefore moves when the signature's SHAPE does, and never because the
//  spine's rendering moved on: until D294 the fingerprint named `Json.render`,
//  the live rendering, and a published pack whose base signature held a string
//  the next rendering spelled differently would have stopped loading unasked.
//
//  Additive over the FROZEN registry (GP1/GP7): loading is `FunctionRegistry.narrow` +
//  `register`, the registry's existing default-deny posture, no new dispatch path.
//  FSharp.Core only, Fable-clean. Totality (GP4): a typed `PackLoadError`, never an
//  exception.
// ============================================================================

/// One curried artifact-function in a content pack: curry the base function `BaseId` (a registered
/// `FunctionEntry`) by binding `BoundNames` (qualified names, Phase 712), registering the narrowed
/// result under `NewId` (its nominal tag in the catalogue). `BaseSignatureVersion` is the fingerprint of
/// the base signature the pack was authored against (canonically `ContentPack.signatureFingerprint`
/// under `BaseSignatureProfile`); loading recomputes the live fingerprint under that same profile and
/// refuses a mismatch. Carries NO node / body — content-free (FGP 6): it is the typed DECLARATION of a
/// partial application, not the curried tree itself.
type PackedFunction =
    {
        /// The id the narrowed function registers under; a collision refuses the load `PackRegisterFailed`.
        NewId: string
        /// The function curried: any id in the registry when this entry loads, including one an earlier
        /// entry of the same pack registered.
        BaseId: string
        /// The base signature's fingerprint at authoring time; it must equal the live one at load.
        BaseSignatureVersion: string
        /// The data holes bound away, by qualified name (Phase 712, D281; `BoundAddrs` before); an
        /// action hole or an undeclared name refuses the load.
        BoundNames: Set<string>
        /// The encoding profile `BaseSignatureVersion` was computed under (D294): the rendering of the
        /// signature's schema that the fingerprint hashes. `load` recomputes under THIS profile, so a
        /// pin does not move when `EncodingProfile.current` does. A pack written before the field
        /// existed was pinned under `EncodingProfile.V2`, the rendering the fingerprint hashed from
        /// `0.33.0` until it took a profile, and names that.
        BaseSignatureProfile: EncodingProfile
    }

/// A content-pack manifest (Phase 57): a set of curried artifact-functions + metadata (`Domain`,
/// `PackId`, `PackVersion`). The whole distribution surface a domain ships — and it carries no pack
/// CONTENT (FGP 6): only ids, hole names, version tags. Loadable into any `FunctionRegistry` that holds
/// the pack's base functions, through one mechanism shared across every domain.
type PackManifest =
    {
        /// The pack's identity, named in every `PackLoadError` the load returns.
        PackId: string
        /// The domain the pack targets; metadata only, never checked by `load`.
        Domain: string
        /// The pack's own release number; metadata only, never compared by `load`.
        PackVersion: int
        /// The curried functions, loaded in list order; the first refusal stops the load.
        Functions: PackedFunction list
    }

/// Why a content pack was refused at load time (or, since Phase 316, at unload time) — total, and (per the envelope discipline, GP5) it names
/// the failure and enumerates the alternatives where a closed set is expected. Default-deny by shape:
/// only a known base + a matching signature version + a non-duplicate id loads.
type PackLoadError =
    /// The base id is not registered; `known` lists the ids registered at that point of the load,
    /// earlier entries of this pack included.
    | UnknownBaseFunction of packId: string * baseId: string * known: string list
    /// The base's live signature fingerprint `actual` differs from the pack's `declared` one: the
    /// base changed shape since the pack was authored.
    | SignatureVersionMismatch of packId: string * baseId: string * declared: string * actual: string
    /// Currying or registering `newId` failed with the registry's own refusal — typically a
    /// `DuplicateCapability`, or a `NonTotalCapability` inherited from the base.
    | PackRegisterFailed of packId: string * newId: string * reason: InvokeError
    /// A `BoundNames` entry that is not a bindable hole of the base (Phase 295) — a name the
    /// base does not declare, or an action hole — naming the pack, the curried id, the name and
    /// the base's bindable holes, by qualified name (`UnknownBoundAddr` before Phase 712). Until
    /// Phase 295 such a hole was ignored and the pack registered an UN-narrowed signature under its
    /// new id: the silent stale binding this contract exists to refuse.
    | UnknownBoundName of packId: string * newId: string * name: string * declared: string list
    /// An unload refused (Phase 316): the pack's function `newId` is not registered, so the pack is
    /// not (or no longer wholly) loaded; `known` lists the ids the registry holds. Declared last, so
    /// every earlier case keeps its tag.
    | PackNotLoaded of packId: string * newId: string * known: string list

/// Build / fingerprint / load content packs over the Phase-50 signature-typed registry. Additive over
/// `FunctionRegistry`; FSharp.Core-only, Fable-clean.
module ContentPack =

    /// A stable fingerprint of a signature's SHAPE under `profile` — the canonical "signature version"
    /// a pack pins. Derived from the canonical tool-schema projection (`Function.toSchema`, rendered by
    /// `Json.renderWith profile`) hashed with the substrate's portable FNV-1a, so an unchanged name /
    /// holes / value-spaces / effect always gives the same fingerprint under one profile, and a change
    /// to any of them shifts it except on a 32-bit hash collision (the hash is not collision-resistant,
    /// so equal fingerprints are evidence, not proof, of an equal shape). A pack curried against an old
    /// shape therefore fails the load-time version check (a renamed / re-typed / dropped hole shifts the
    /// fingerprint) rather than binding against holes that no longer mean what the pack assumed.
    /// Deterministic + Fable-clean (the same FNV-1a arithmetic class as the rest of the substrate's
    /// portable hashing).
    ///
    /// **The profile is the caller's (D294).** `EncodingProfile.V2` gives the fingerprint this function
    /// gave before it took a profile: it rendered through `Json.render`, which has been `V2` since
    /// `0.33.0`. `EncodingProfile.V1` renders the same schema as `0.30.0` through `0.32.0` spelled it.
    /// The two differ exactly where the schema holds a string the profiles spell differently (a
    /// signature name, a hole's address or name, an enum's case), and a profile's bytes never move, so
    /// a fingerprint under a named profile does not move with the spine's rendering. There is no rehash across profiles and none is needed: a pin that
    /// keeps naming its profile keeps loading, and a pack moves to another profile by being packed
    /// again (`pack`), which is a new pin.
    let signatureFingerprint (profile: EncodingProfile) (sg: Signature) : string =
        Function.toSchema sg |> Json.renderWith profile |> Hash.fnv1a

    /// Build a `PackedFunction` against a base ENTRY, fingerprinting its current signature under
    /// `profile` and recording the profile beside the pin — the authoring helper, so a pack pins the
    /// live shape it was actually curried from (the honest path; a hand-written `BaseSignatureVersion`
    /// is still accepted by the `PackedFunction` literal, and a wrong one is exactly what the load-time
    /// check catches). `EncodingProfile.V2` pins what `pack` pinned before it took a profile.
    let pack
        (profile: EncodingProfile)
        (newId: string)
        (boundNames: Set<string>)
        (baseEntry: FunctionEntry)
        : PackedFunction =
        { NewId = newId
          BaseId = baseEntry.Capability.Id
          BaseSignatureVersion = signatureFingerprint profile baseEntry.Capability.Signature
          BoundNames = boundNames
          BaseSignatureProfile = profile }

    /// Load a content pack into a signature-typed registry (Phase 57). Each `PackedFunction` curries its
    /// base function (`FunctionRegistry.narrow` — the content-pack formalism) and registers the
    /// narrowed entry under its `NewId`, through the registry's existing default-deny posture (no new
    /// dispatch path). Four guards, default-deny by shape:
    ///   1. the base function must be registered (an unknown base is `UnknownBaseFunction`, enumerating
    ///      the known ids) — a pack cannot conjure a function the host did not register;
    ///   2. the pack's declared base signature version must equal the registry's LIVE fingerprint for
    ///      that base, recomputed under the profile the entry names (`BaseSignatureProfile`, D294; a
    ///      mismatch is `SignatureVersionMismatch`, naming both declared + actual) — a pack authored
    ///      against a since-changed signature fails loudly, never binds stale;
    ///   3. every bound name must be a bindable hole of the base (`UnknownBoundName`, naming the
    ///      bindable holes — Phase 295);
    ///   4. the narrowed entry must register without collision (a duplicate `NewId` surfaces the
    ///      registry's own `DuplicateCapability` wrapped as `PackRegisterFailed`).
    /// Total — returns the extended registry or the FIRST `PackLoadError`; the registry threads by value
    /// (no global state, GP2). All-or-nothing: a failing entry returns the error WITHOUT handing back a
    /// partially-extended registry, so a rejected pack never half-loads (the caller keeps its original).
    let load (manifest: PackManifest) (reg: FunctionRegistry<'Ctx>) : Result<FunctionRegistry<'Ctx>, PackLoadError> =
        let rec go (acc: FunctionRegistry<'Ctx>) =
            function
            | [] -> Ok acc
            | (pf: PackedFunction) :: rest ->
                match FunctionRegistry.tryFind pf.BaseId acc with
                | None -> Error(UnknownBaseFunction(manifest.PackId, pf.BaseId, FunctionRegistry.ids acc))
                | Some baseEntry ->
                    let actual =
                        signatureFingerprint pf.BaseSignatureProfile baseEntry.Capability.Signature

                    if actual <> pf.BaseSignatureVersion then
                        Error(SignatureVersionMismatch(manifest.PackId, pf.BaseId, pf.BaseSignatureVersion, actual))
                    else
                        match FunctionRegistry.narrow pf.NewId pf.BoundNames baseEntry with
                        | Error(UnknownArg(name, declared)) ->
                            Error(UnknownBoundName(manifest.PackId, pf.NewId, name, declared))
                        | Error e -> Error(PackRegisterFailed(manifest.PackId, pf.NewId, e))
                        | Ok curried ->
                            match FunctionRegistry.register curried acc with
                            | Ok acc' -> go acc' rest
                            | Error e -> Error(PackRegisterFailed(manifest.PackId, pf.NewId, e))

        go reg manifest.Functions

    /// Unload a content pack (Phase 316) — the inverse of `load`: every function the manifest
    /// registers (each `NewId`) is removed through `FunctionRegistry.unregister`, so the result
    /// index drops them with the entries. All-or-nothing, like `load`: the first `NewId` the registry
    /// does not hold refuses the whole unload `PackNotLoaded`, naming it and the ids the registry
    /// holds, and the caller keeps its registry. `unload m` undoes a successful `load m`: over the
    /// registry `load m reg` returned it gives back `reg`. The base functions the pack curried are
    /// not the pack's and stay registered.
    let unload (manifest: PackManifest) (reg: FunctionRegistry<'Ctx>) : Result<FunctionRegistry<'Ctx>, PackLoadError> =
        let rec go (acc: FunctionRegistry<'Ctx>) =
            function
            | [] -> Ok acc
            | (pf: PackedFunction) :: rest ->
                match FunctionRegistry.unregister pf.NewId acc with
                | Ok acc' -> go acc' rest
                | Error _ -> Error(PackNotLoaded(manifest.PackId, pf.NewId, FunctionRegistry.ids acc))

        go reg manifest.Functions
