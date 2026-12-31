(*
   Chain — an F* model of Fuaran.Core's two integrity walkers, with tamper detection as a
   machine-checked theorem under one named hash assumption (fuaran-core Phase 136).

   WHAT IS MODELLED. Both shapes the downstream ledgers rest on, side by side:

     - the CONTENT-ADDRESSED DAG of `Fuaran.Core.OpStream.Dag` — a node is (parents, actor, op),
       its id is `Dag.nodeHash` of the SORTED parents and the encoded actor-and-op, and
       `Dag.firstBreak` / `Dag.verifyDag` recompute that id per node and check that every named
       parent is present;
     - the LINEAR hash chain of `Fuaran.Core.OpStream` — a record is (seq, actor, op, prevHash,
       hash), and `OpStream.firstChainBreak` / `verifyChain` walk it checking the sequence, the
       prev-link, and the record's own recomputed hash.

   WHAT IS PROVED, AND WHAT IS NOT. The ladder states both, once: the rows of `../proofs.json`
   whose `evidence.model` is this file, each with its `statement` and its `boundary`. `README.md`
   renders them in this model's section.

   THE ASSUMPTIONS, and narrowing them is the point of Phase 145. Both detection theorems take
   their injectivity **as an explicit parameter** — a lemma the caller supplies, not an `assume`
   (`--report_assumes error` is on and this module carries no `assume`, no `admit`, no
   `assume val`). What the DAG's parameter said, before Phase 145, was: two contents that hash to
   one id ARE the same content. That is the collision-resistance assumption every content-addressed
   store makes; what is unusual is only that it is written down beside the code that needs it.

   Three things about that parameter are worth reading twice.

   1. **It is stated MODULO THE PARENT SORT**, because production sorts a node's parents before
      hashing (Phase 64.1, so `merge(A,B)` and `merge(B,A)` converge to one id). So the strongest
      true statement is "same id implies the same actor, the same op, and the same parents UP TO
      ORDER" — and `parent_reorder_undetected` below states the consequence as a theorem rather
      than leaving it to prose: **re-ordering a node's parents is not a detectable tamper.** It is
      not meant to be. `merge_id_parent_order_independent` proves the convergence that buys.
   2. **It bundled more than the hash, and Phase 145 UNBUNDLED it.** `nodeHash` is
      `hashFn (join "," sortedParents) (actor ^ "|" ^ encodedOp)`, so "the id determines the
      content" needs the hash injective AND the two splices unambiguous AND the op codec injective.
      Section 1b names all four, proves the two splices for the alphabets production uses, and
      composes them back into the premise the theorems take (`node_injective_derived`). What is
      still ASSUMED about the DAG's content id is exactly `hash_injective` — the cryptographic
      one — and `op_codec_injective`, which is the domain's own promise and has a conformance law
      in the kit for a domain's witness to certify by sampling. The LINEAR side's premise was
      left bundled by Phase 145 — its pre-image is a four-way JSON envelope rather than
      `nodeHash`'s two splices — and Phase 197 unbundled it the same way (section 6b): the
      envelope is PARSED, three splits each forced by the leading comma of the separator that
      follows, and `rec_injective_on` is built by `rec_injective_derived` from the hash's
      injectivity, the op codec's, the reading, the numeral code and the actor code. What is
      assumed about the record hash is now exactly what is assumed about the content id.
   3. **The chain's SEQUENCE and PREV-LINK breaks need none of it.** `chain_tamper_seq_detected`
      and `chain_tamper_prev_detected` are proved with no hypothesis at all: those two checks
      compare stored data against the walk's own running values and never consult the hash. Only
      the third check — the record's recomputed hash — rests on the premise. That split is the
      sharpest thing the mechanisation says about the linear walker.

   WHAT IS NOT MODELLED. A REWRITE — a tamper that also re-mints every descendant's id — is outside
   every WALKER theorem here, deliberately: it produces a perfectly intact structure, and what
   catches it is a signed head, not a walker. Since Phase 193 that composition is section 8, for
   the LINEAR chain: the signature is two parameters and one named premise, and nothing about an
   algorithm, a key or a keyring is modelled. The DAG's heads are not signed here. Cycles: that
   every id recomputes and every parent is held does NOT rule one out, whatever the hash is
   assumed to be. A node that is its own parent is a fixed point of the hash, not a collision, and
   `clean_walk_admits_a_cycle` (section 2) exhibits one under a hash that is injective. So
   production does not leave it to the hash: since Phase 824 `Dag.firstBreak` ends with a third
   check, that every node drains, and that check is not modelled here. And the `StreamConfig` migration path (`legacyActorConfig`, `rehash`) — the model carries the canonical
   payload only, with the payload's shape a parameter so a second config is a second instantiation
   rather than a second model.

   HOW TO READ IT. Every definition names its F# counterpart in the comment above it:
     - `DagOpStream.fs` — `DagNode`, `Dag.T`, `Dag.nodeHash`, `Dag.append`, `Dag.merge`,
                          `Dag.firstBreak`, `Dag.verifyDag`, `DagBreak`
     - `Chain.fs`       — `OpRecord`, `StreamConfig`, `OpStream.append`,
                          `OpStream.firstChainBreak`, `verifyChain`, `ChainBreak`,
                          `ChainBreakReason` (the types, and since Phase 332 the members'
                          bodies; `OpStream.fs` holds their forwards)
   The reasons a break carries are reproduced VERBATIM rather than classified, as the decode model
   beside this one reproduces its messages: naming which check failed is most of what a localising
   verifier is for, and a differential that compared only the class would not notice a walker
   reporting the wrong one.

   Two encodings are forced by the extraction and are stated where they are made, both of them
   findings the model beside this one recorded first (`proofs/README.md`, findings 2 and 4): a
   locally-spelled `found` where F# has `option`, and a Peano `pos` where F# has `int`, so that
   the extracted oracle needs nothing of `Prims` beyond the five names the shim supplies.

   Apache-2.0, like everything beside it.
*)
module Chain

open Twin
open ListAlgebra

(* ======================================================================================
   0. The Prims-only idiom.

   Self-contained, exactly as the two models beside this one are, so the extracted oracle depends
   on `oracle/Prims.fs` and the shared `ListAlgebra` alone — which supplies five names: `list`, `string`, `bool`, `op_Equals`
   and `strcat`. Nothing here reaches for `FStar.List.Tot`, for `option`, or for integers.
   ====================================================================================== *)

(* F#: `'a option`, as `Map.tryFind` and `List.tryPick` return it. Spelled LOCALLY rather than
   taken from `FStar.Pervasives.Native`: F*'s F# backend extracts that one as
   `FStar_Pervasives_Native.Some` and the release ships no F# runtime for it, so the oracle would
   not compile (README, finding 2 — the same reason section 11 of `DagFold.fst` spells its own). *)
type found (a: Type) =
  | Missing : found a
  | Found : a -> found a

(* ======================================================================================
   1. The content id (F#: `Dag.nodeHash`, DagOpStream.fs).

       let private nodeHash hashFn encode parents actor op =
           let sorted = parents |> List.sortWith (fun a b -> String.CompareOrdinal(a, b))
           hashFn (String.concat "," sorted) (Actor.encode actor + "|" + encode op)

   Three parameters stand in for three seams production already has: `h` is the pluggable
   `HashFn`; `enc_op` is `StreamWitness.Encode`; and `le` is the ordinal comparison, standing for
   `String.CompareOrdinal(a, b) <= 0`. The ACTOR is carried as a string throughout this model,
   because the string `Actor.encode` produces is the only thing the pre-image ever sees of it —
   modelling the `Human | Agent` shape would add a case split that no walker branches on.
   ====================================================================================== *)

(* F#: `List.sortWith (fun a b -> String.CompareOrdinal(a, b))`. Insertion sort, and stable —
   though stability is unobservable here, since two strings that tie under an ordinal comparison
   ARE the same string (`total_order` below says exactly that, as antisymmetry). *)
let rec insert (le: string -> string -> bool) (x: string) (l: list string) : Tot (list string) =
  match l with
  | [] -> [x]
  | y :: t -> if le x y then x :: y :: t else y :: insert le x t

let rec isort (le: string -> string -> bool) (l: list string) : Tot (list string) =
  match l with
  | [] -> []
  | x :: t -> insert le x (isort le t)

(* What `le` is assumed to be: a total order. Both halves hold of `CompareOrdinal(a,b) <= 0` —
   any two strings compare, and two that compare both ways are equal. Only
   `merge_id_parent_order_independent` needs it; the detection theorems do not. *)
let total_order (le: string -> string -> bool) : prop =
  (forall (x: string) (y: string). le x y \/ le y x) /\
  (forall (x: string) (y: string). (le x y /\ le y x) ==> x == y)

(* F#: `String.concat ","`. Empty list to the empty string, a singleton to itself — the same
   three clauses, so the joined pre-image is the one production hashes. *)
let rec join_comma (l: list string) : Tot string =
  match l with
  | [] -> ""
  | [x] -> x
  | x :: t -> x ^ "," ^ join_comma t

(* F#: `Dag.nodeHash`, clause for clause. *)
let node_hash
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (parents: list string)
  (actor: string)
  (o: op)
  : Tot string =
  h (join_comma (isort le parents)) (actor ^ "|" ^ enc_op o)

(* ======================================================================================
   1b. The pre-image, decomposed (Phase 145).

   Phase 136 took ONE premise — the content id determines the content — and said in its own comment
   that the premise bundled more than the hash. It does. `nodeHash` hashes two SPLICED strings: the
   parent ids joined by `,`, and the actor encoding joined to the op encoding by `|`. So "the id
   determines the content" is four claims at once, and only two of them are assumptions:

     1. `hash_injective` — the hash is injective on the (key, value) PAIRS it is handed. The one
        genuinely cryptographic claim, and it stays a lemma-valued PARAMETER.
     2. `parent_splice_unambiguous` — the comma-join is injective on lists of parent ids. PROVED
        below, for ids that carry no comma and are not empty. Both conditions are load-bearing:
        without the first `["a,b"]` and `["a"; "b"]` join to one string, and without the second
        `[]` and `[""]` do (`String.concat ","` maps both to `""`).
     3. `actor_op_splice_unambiguous` — the `|` splice recovers the actor encoding and the op
        encoding. PROVED below, for an actor code no member of which is a proper prefix of
        another.
     4. `op_codec_injective` — the op codec is injective. The DOMAIN'S, not this library's, so it
        stays a parameter; `Conformance.codecInjectivityLaws` is the kit law a domain's witness
        certifies it with, the same shape `FoldConfluence.laneFoldLaws` gives the fold theorem's
        `independence_diamond`.

   `node_injective_derived` composes the four back into `node_injective_on`, which is what the
   tamper theorems take. So the composite is a THEOREM now, and what is assumed about the DAG's
   content id is exactly (1) and (4).

   HOW A STRING IS READ, and why it is a hypothesis rather than a parameter. F*'s `string` is
   primitive and `^` is opaque, so no splice argument is possible without a reading of a string as
   its symbols. `symbols_faithful reveal` is that reading, and it says two things that are true of
   `System.String` by construction: concatenation is symbol-list append, and two strings with the
   same symbols are the same string. It sits in the `requires` of the lemmas that need it, exactly
   as `total_order le` does below — not in their argument lists, because it is a fact about the
   string type rather than about anything this model or production chose. (F*'s own `FStar.String`
   states both as `val`s under the comment "admitted for now as we don't have a model". Naming
   them here says the same thing with the assumption visible in the signature, rather than
   inherited from a module `--report_assumes` does not quantify over.)

   WHAT THE PRODUCTION CHECK FOUND — a correction to Phase 136's README, not a confirmation of it.
   That document says the `|` splice is unambiguous because "`Actor.encode` emits a JSON object
   that never contains one". It can contain one. `Actor.encode`'s escaper handles `"`, `\` and the
   C0 controls; `|` is none of those, so a `Human` whose id is `a|b` encodes to
   `{"kind":"human","id":"a|b"}`. SEPARATOR FREEDOM IS FALSE OF PRODUCTION. What is true is
   stronger, and is what lemma 3 asks for: a JSON object whose string literals are self-delimiting
   is a PREFIX-FREE code — the closing quote is the first unescaped one, the two cases diverge at
   `{"kind":"h` against `{"kind":"a`, and the skeleton between the literals is fixed — so no
   encoding is a proper prefix of another and the split point is forced. `ProofOracleTests`
   measures both halves over an adversarial actor population: the refutation, and the property
   that saves it.
   ====================================================================================== *)

(* ---- the alphabet level, at which a splice argument can be made at all ---- *)

[@@ noextract_to "FSharp"]
let nonempty (#a: Type) (l: list a) : Tot bool =
  match l with
  | [] -> false
  | _ -> true

(* No occurrence of the separator. *)
[@@ noextract_to "FSharp"]
let rec sym_free (#sym: eqtype) (c: sym) (l: list sym) : Tot bool =
  match l with
  | [] -> true
  | x :: t -> not (x = c) && sym_free c t

(* `x` is a PROPER prefix of `y` — strictly shorter, and agreeing everywhere it is defined. *)
[@@ noextract_to "FSharp"]
let rec proper_prefix (#sym: eqtype) (x: list sym) (y: list sym) : Tot bool =
  match x, y with
  | [], [] -> false
  | [], _ :: _ -> true
  | _ :: _, [] -> false
  | p :: xt, q :: yt -> p = q && proper_prefix xt yt

(* `String.concat ","` at the symbol level — the same three clauses as `join_comma`. *)
[@@ noextract_to "FSharp"]
let rec joined (#sym: eqtype) (c: sym) (l: list (list sym)) : Tot (list sym) =
  match l with
  | [] -> []
  | [x] -> x
  | x :: t -> app x (c :: joined c t)

[@@ noextract_to "FSharp"]
let rec all_ids (#sym: eqtype) (c: sym) (l: list (list sym)) : Tot bool =
  match l with
  | [] -> true
  | x :: t -> nonempty x && sym_free c x && all_ids c t

(* ---- the two splice arguments, at the symbol level ---- *)

let app_cons_nonempty (#a: Type) (y: list a) (h: a) (r: list a)
  : Lemma (ensures nonempty (app y (h :: r))) =
  match y with
  | [] -> ()
  | _ :: _ -> ()

(* Splicing the separator in puts one there — the fact both arguments turn on. *)
let rec app_has_sep (#sym: eqtype) (c: sym) (y: list sym) (r: list sym)
  : Lemma (ensures sym_free c (app y (c :: r)) == false) =
  match y with
  | [] -> ()
  | _ :: t -> app_has_sep c t r

(* Two separator-free prefixes spliced by the separator: the split point is forced, because the
   first occurrence of the separator is at the end of each prefix. *)
let rec app_sep_split
  (#sym: eqtype)
  (c: sym)
  (x: list sym)
  (r1: list sym)
  (y: list sym)
  (r2: list sym)
  : Lemma
    (requires sym_free c x /\ sym_free c y /\ app x (c :: r1) == app y (c :: r2))
    (ensures x == y /\ r1 == r2) =
  match x, y with
  | [], [] -> ()
  | [], _ :: _ -> ()
  | _ :: _, [] -> ()
  | _ :: xt, _ :: yt -> app_sep_split c xt r1 yt r2

(* THE PARENT SPLICE, at the symbol level. *)
let rec joined_injective (#sym: eqtype) (c: sym) (l1: list (list sym)) (l2: list (list sym))
  : Lemma (requires all_ids c l1 /\ all_ids c l2 /\ joined c l1 == joined c l2) (ensures l1 == l2) =
  match l1, l2 with
  | [], [] -> ()
  | [], [_] -> ()
  | [], y :: z :: r -> app_cons_nonempty y c (joined c (z :: r))
  | [_], [] -> ()
  | x :: w :: q, [] -> app_cons_nonempty x c (joined c (w :: q))
  | [_], [_] -> ()
  | [_], y :: z :: r -> app_has_sep c y (joined c (z :: r))
  | x :: w :: q, [_] -> app_has_sep c x (joined c (w :: q))
  | x :: w :: q, y :: z :: r ->
    app_sep_split c x (joined c (w :: q)) y (joined c (z :: r));
    joined_injective c (w :: q) (z :: r)

(* THE ACTOR/OP SPLICE, at the symbol level. Separator freedom would also force the split and is
   the condition Phase 136's README named; production does not satisfy it (see the section
   header), and this weaker one it does. *)
let rec splice_split
  (#sym: eqtype)
  (b: sym)
  (x: list sym)
  (v1: list sym)
  (y: list sym)
  (v2: list sym)
  : Lemma
    (requires
      app x (b :: v1) == app y (b :: v2) /\ not (proper_prefix x y) /\ not (proper_prefix y x))
    (ensures x == y /\ v1 == v2) =
  match x, y with
  | [], [] -> ()
  | [], _ :: _ -> ()
  | _ :: _, [] -> ()
  | _ :: xt, _ :: yt -> splice_split b xt v1 yt v2

(* ---- lifting the alphabet level to the strings production actually splices ---- *)

(* The reading of a string as its symbols — a HYPOTHESIS about `string`, in the same style as
   `total_order le`, not a parameter. Both clauses are true of `System.String`. *)
[@@ noextract_to "FSharp"]
let symbols_faithful (#sym: eqtype) (reveal: string -> list sym) : prop =
  (forall (s: string) (t: string). reveal (s ^ t) == app (reveal s) (reveal t)) /\
  (forall (s: string) (t: string). reveal s == reveal t ==> s == t)

let faithful_cat (#sym: eqtype) (reveal: string -> list sym) (s: string) (t: string)
  : Lemma
    (requires symbols_faithful reveal)
    (ensures reveal (s ^ t) == app (reveal s) (reveal t)) = ()

let faithful_det (#sym: eqtype) (reveal: string -> list sym) (s: string) (t: string)
  : Lemma (requires symbols_faithful reveal /\ reveal s == reveal t) (ensures s == t) = ()

[@@ noextract_to "FSharp"]
let rec symbols (#sym: eqtype) (reveal: string -> list sym) (l: list string)
  : Tot (list (list sym)) =
  match l with
  | [] -> []
  | x :: t -> reveal x :: symbols reveal t

(* "Every parent id in this list is one" — the predicate abstract, so the theorems below say what
   they need of an id without this model deciding what an id looks like. *)
[@@ noextract_to "FSharp"]
let rec ids_all (id_ok: string -> bool) (l: list string) : Tot bool =
  match l with
  | [] -> true
  | x :: t -> id_ok x && ids_all id_ok t

let rec ids_all_symbols
  (#sym: eqtype)
  (reveal: string -> list sym)
  (comma: sym)
  (id_ok: string -> bool)
  (l: list string)
  : Lemma
    (requires
      ids_all id_ok l /\
      (forall (s: string). id_ok s ==> nonempty (reveal s) /\ sym_free comma (reveal s)))
    (ensures all_ids comma (symbols reveal l)) =
  match l with
  | [] -> ()
  | _ :: t -> ids_all_symbols reveal comma id_ok t

let rec symbols_injective
  (#sym: eqtype)
  (reveal: string -> list sym)
  (l1: list string)
  (l2: list string)
  : Lemma
    (requires symbols_faithful reveal /\ symbols reveal l1 == symbols reveal l2)
    (ensures l1 == l2) =
  match l1, l2 with
  | [], [] -> ()
  | [], _ :: _ -> ()
  | _ :: _, [] -> ()
  | x :: t1, y :: t2 ->
    faithful_det reveal x y;
    symbols_injective reveal t1 t2

let rec reveal_join (#sym: eqtype) (reveal: string -> list sym) (comma: sym) (l: list string)
  : Lemma
    (requires symbols_faithful reveal /\ reveal "" == [] /\ reveal "," == [comma])
    (ensures reveal (join_comma l) == joined comma (symbols reveal l)) =
  match l with
  | [] -> ()
  | [_] -> ()
  | x :: y :: r ->
    let rest = join_comma (y :: r) in
    faithful_cat reveal "," rest;
    faithful_cat reveal x ("," ^ rest);
    reveal_join reveal comma (y :: r)

(* THEOREM (premise 2). `String.concat ","` is injective on lists of parent ids, given that an id
   carries no comma and is not empty. Proved, not assumed. *)
let parent_splice_unambiguous
  (#sym: eqtype)
  (reveal: string -> list sym)
  (comma: sym)
  (id_ok: string -> bool)
  (p1: list string)
  (p2: list string)
  : Lemma
    (requires
      symbols_faithful reveal /\ reveal "" == [] /\ reveal "," == [comma] /\
      (forall (s: string). id_ok s ==> nonempty (reveal s) /\ sym_free comma (reveal s)) /\
      ids_all id_ok p1 /\ ids_all id_ok p2 /\ join_comma p1 == join_comma p2)
    (ensures p1 == p2) =
  reveal_join reveal comma p1;
  reveal_join reveal comma p2;
  ids_all_symbols reveal comma id_ok p1;
  ids_all_symbols reveal comma id_ok p2;
  joined_injective comma (symbols reveal p1) (symbols reveal p2);
  symbols_injective reveal p1 p2

(* THEOREM (premise 3). `actor ^ "|" ^ encodedOp` recovers both halves, given that neither actor
   encoding is a proper prefix of the other — which is what a self-delimiting JSON object buys,
   and is NOT the separator-freedom Phase 136 claimed. Proved, not assumed. *)
let actor_op_splice_unambiguous
  (#sym: eqtype)
  (reveal: string -> list sym)
  (bar: sym)
  (a1: string)
  (v1: string)
  (a2: string)
  (v2: string)
  : Lemma
    (requires
      symbols_faithful reveal /\ reveal "|" == [bar] /\
      not (proper_prefix (reveal a1) (reveal a2)) /\
      not (proper_prefix (reveal a2) (reveal a1)) /\ a1 ^ "|" ^ v1 == a2 ^ "|" ^ v2)
    (ensures a1 == a2 /\ v1 == v2) =
  faithful_cat reveal "|" v1;
  faithful_cat reveal "|" v2;
  faithful_cat reveal a1 ("|" ^ v1);
  faithful_cat reveal a2 ("|" ^ v2);
  splice_split bar (reveal a1) (reveal v1) (reveal a2) (reveal v2);
  faithful_det reveal a1 a2;
  faithful_det reveal v1 v2

(* ---- the two premises that stay premises ---- *)

(* PREMISE 1 — THE CRYPTOGRAPHIC ONE, and after Phase 145 the only claim about the hash itself: two
   (key, value) pairs that mint one digest ARE the same pair. An explicit parameter rather than an
   `assume`, so every theorem that spends it says so in its signature and every theorem that does
   not, does not.

   What it does not give is acyclicity. It says that no two pairs share a digest; a node that is its
   own parent is ONE pair whose digest is its own key, `h k v == k`, and an injective hash may have
   such a pair (`clean_walk_admits_a_cycle`, section 2). Nor is the premise true of production's
   default, a 32-bit FNV-1a, under which such a pair is found in under a second. That nobody can
   compute a cycle under SHA-256 is the usual expectation of that hash; it is neither this premise
   nor a theorem here, and since Phase 824 no answer of `Dag.firstBreak` rests on it. *)
[@@ noextract_to "FSharp"]
let hash_injective (h: string -> string -> string) : Type =
  k1: string -> v1: string -> k2: string -> v2: string ->
  Lemma (requires h k1 v1 == h k2 v2) (ensures k1 == k2 /\ v1 == v2)

(* PREMISE 4 — THE DOMAIN'S. `StreamWitness.Encode` belongs to whoever brings the op type, so this
   library cannot prove it and should not pretend to. It is a parameter here and a sampled
   conformance law in the kit (`Conformance.codecInjectivityLaws`), which is the same division the
   fold theorem's `independence_diamond` already runs on. *)
[@@ noextract_to "FSharp"]
let op_codec_injective (op: eqtype) (enc_op: op -> string) : Type =
  o1: op -> o2: op -> Lemma (requires enc_op o1 == enc_op o2) (ensures o1 == o2)

(* The composite the tamper theorems take. It is Phase 136's `node_injective`, RESTRICTED to
   pre-images whose parents are ids and whose actor string is one the actor code emits — because
   that is what the two splice lemmas need, and it is what production supplies: a stored parent is
   a key of the map (a hash output) or the walk's second clause reports it, and a stored actor is
   an `Actor` the walker re-encodes with `Actor.encode`.

   `isort le p1 == isort le p2` rather than `p1 == p2` is not a weakening for convenience: it is
   the strongest statement that is TRUE of production, which sorts before hashing so that a merge
   node's identity does not depend on which head the reconciler happened to call left. *)
[@@ noextract_to "FSharp"]
let node_injective_on
  (op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  : Type =
  p1: list string -> a1: string -> o1: op -> p2: list string -> a2: string -> o2: op ->
  Lemma
    (requires
      ids_all id_ok p1 /\ ids_all id_ok p2 /\ actor_ok a1 /\ actor_ok a2 /\
      node_hash h enc_op le p1 a1 o1 == node_hash h enc_op le p2 a2 o2)
    (ensures isort le p1 == isort le p2 /\ a1 == a2 /\ o1 == o2)

(* Sorting permutes, so a list of ids stays a list of ids. *)
let rec insert_ids_all
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (x: string)
  (l: list string)
  : Lemma (requires id_ok x /\ ids_all id_ok l) (ensures ids_all id_ok (insert le x l)) =
  match l with
  | [] -> ()
  | y :: t -> if le x y then () else insert_ids_all le id_ok x t

let rec isort_ids_all (le: string -> string -> bool) (id_ok: string -> bool) (l: list string)
  : Lemma (requires ids_all id_ok l) (ensures ids_all id_ok (isort le l)) =
  match l with
  | [] -> ()
  | x :: t ->
    isort_ids_all le id_ok t;
    insert_ids_all le id_ok x (isort le t)

(* THE DECOMPOSITION ITSELF, as a theorem rather than a paragraph: the composite premise every
   tamper theorem below takes is BUILT from the four named ones. Nothing about the id is bundled
   any more — a reader who wants to know what tamper detection rests on reads the two parameters
   this takes, and the two lemmas it calls are proved above. *)
let node_injective_derived
  (#sym: eqtype)
  (op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (reveal: string -> list sym)
  (comma: sym)
  (bar: sym)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (hinj: hash_injective h)
  (oinj: op_codec_injective op enc_op)
  (reading:
    squash (
      symbols_faithful reveal /\ reveal "" == [] /\ reveal "," == [comma] /\ reveal "|" == [bar]))
  (ids: squash (forall (s: string). id_ok s ==> nonempty (reveal s) /\ sym_free comma (reveal s)))
  (code:
    squash (
      forall (x: string) (y: string).
        actor_ok x /\ actor_ok y ==> not (proper_prefix (reveal x) (reveal y))))
  : node_injective_on op h enc_op le id_ok actor_ok =
  fun p1 a1 o1 p2 a2 o2 ->
    hinj
      (join_comma (isort le p1))
      (a1 ^ "|" ^ enc_op o1)
      (join_comma (isort le p2))
      (a2 ^ "|" ^ enc_op o2);
    isort_ids_all le id_ok p1;
    isort_ids_all le id_ok p2;
    parent_splice_unambiguous reveal comma id_ok (isort le p1) (isort le p2);
    actor_op_splice_unambiguous reveal bar a1 (enc_op o1) a2 (enc_op o2);
    oinj o1 o2

(* ======================================================================================
   2. The DAG (F#: `DagNode<'Op>` and `Dag.T<'Op>`).

   Production keys nodes by a `Map<string, DagNode<'Op>>`, and `firstBreak` recomputes each
   node's id and compares it against the MAP KEY — never against the node's own `Id` field, which
   the walk does not read. The model therefore carries the key beside the node as an `entry`, and
   an `entry` list stands in for the map: membership is the meaning, as in the models beside this
   one. Production walks the whole DAG's drain — parents first, the smallest key among the ready
   nodes — and then any node on or below a cycle in ascending key order (Phase 311; it walked
   `Map.toList` until then); the model walks its list in the order it is given, and the differential
   host hands it exactly the order production walks, so the order under test is production's own.

   The model carries the two checks that walk makes of each node. Production's third (Phase 824) is
   made once, after a walk that found nothing: a node the drain left is the break `cyclic history`.
   It is not modelled: `DagClosure.fst` section 13 proves that a drain places every node exactly when
   the set is acyclic, and the join of the two is production's.
   ====================================================================================== *)

type dnode (op: eqtype) = { dparents: list string; dactor: string; dop: op }

type entry (op: eqtype) = { ekey: string; enode: dnode op }

let rec keys_of (#op: eqtype) (es: list (entry op)) : Tot (list string) =
  match es with
  | [] -> []
  | e :: t -> e.ekey :: keys_of t

(* F#: `Map.tryFind id dag.Nodes`. *)
let rec lookup_node (#op: eqtype) (es: list (entry op)) (k: string) : Tot (found (dnode op)) =
  match es with
  | [] -> Missing
  | e :: t -> if e.ekey = k then Found e.enode else lookup_node t k

(* F#: `n.Parents |> List.tryFind (fun p -> not (dag.Nodes.ContainsKey p))` — the first parent, in
   STORED order (the sort is the hash pre-image's, not the stored list's), that the DAG lacks. *)
let rec first_absent (keys: list string) (ps: list string) : Tot (found string) =
  match ps with
  | [] -> Missing
  | p :: t -> if mem p keys then first_absent keys t else Found p

(* F#: `DagBreak`. *)
type dbreak = { bnode: string; breason: string; bexpected: string; bgot: string }

let break_content (key: string) (recomputed: string) : Tot dbreak =
  { bnode = key;
    breason = "content-id mismatch (tampered node)";
    bexpected = recomputed;
    bgot = key }

let break_parent (key: string) (missing: string) : Tot dbreak =
  { bnode = key; breason = "missing parent"; bexpected = ""; bgot = missing }

(* F#: `Dag.firstBreak`'s walk, clause for clause — the id check first, the parent check second, so
   a node that is both mis-keyed and dangling reports the id mismatch, exactly as production does.
   `keys` is the WHOLE DAG's key list, computed once and carried down the walk, because that is
   what `dag.Nodes.ContainsKey` consults at every step. *)
let rec first_break_from
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (keys: list string)
  (es: list (entry op))
  : Tot (found dbreak) =
  match es with
  | [] -> Missing
  | e :: t ->
    let recomputed = node_hash h enc_op le e.enode.dparents e.enode.dactor e.enode.dop in
    if not (e.ekey = recomputed)
    then Found (break_content e.ekey recomputed)
    else
      match first_absent keys e.enode.dparents with
      | Found p -> Found (break_parent e.ekey p)
      | Missing -> first_break_from h enc_op le keys t

let first_break
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  : Tot (found dbreak) =
  first_break_from h enc_op le (keys_of es) es

(* F#: `Dag.verifyDag` — `firstBreak … |> Option.isNone`, on a DAG that drains. One definition of
   integrity, localising or boolean, exactly as production has it. *)
let verify_dag
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  : Tot bool =
  match first_break h enc_op le es with
  | Missing -> true
  | Found _ -> false

(* ---- what "no break" means, as two predicates the walk is equivalent to ---- *)

let entry_ok
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (e: entry op)
  : Tot bool =
  e.ekey = node_hash h enc_op le e.enode.dparents e.enode.dactor e.enode.dop

let rec all_ok
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  : Tot bool =
  match es with
  | [] -> true
  | e :: t -> entry_ok h enc_op le e && all_ok h enc_op le t

let rec parents_present (#op: eqtype) (keys: list string) (es: list (entry op)) : Tot bool =
  match es with
  | [] -> true
  | e :: t ->
    match first_absent keys e.enode.dparents with
    | Found _ -> false
    | Missing -> parents_present keys t

(* The characterisation: the walk finds nothing EXACTLY when every entry's key is its content
   hash and every named parent is present. Both theorems below are corollaries of it, which is
   what keeps them statements about the walker rather than about a re-description of it. *)
let rec break_none_iff_from
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (keys: list string)
  (es: list (entry op))
  : Lemma
    (ensures
      (match first_break_from h enc_op le keys es with
       | Missing -> true
       | Found _ -> false) ==
      (all_ok h enc_op le es && parents_present keys es)) =
  match es with
  | [] -> ()
  | _ :: t -> break_none_iff_from h enc_op le keys t

let break_none_iff
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  : Lemma
    (ensures
      verify_dag h enc_op le es == (all_ok h enc_op le es && parents_present (keys_of es) es)) =
  break_none_iff_from h enc_op le (keys_of es) es

(* ---- what "no break" does not mean: that the DAG is acyclic (Phase 824) ---- *)

(* `h`, except that the one pair (`x`, `v`) is sent to `x`. *)
[@@ noextract_to "FSharp"]
let with_fixed_point (h: string -> string -> string) (x: string) (v: string) (k': string) (v': string)
  : Tot string =
  if k' = x && v' = v then x else h k' v'

(* It is injective whenever `h` is and `h` never mints `x`. Applied to its first five arguments this
   is a `hash_injective (with_fixed_point h x v)`. *)
[@@ noextract_to "FSharp"]
let with_fixed_point_injective
  (h: string -> string -> string)
  (hinj: hash_injective h)
  (x: string)
  (v: string)
  (fresh: (k: string -> v': string -> Lemma (~(h k v' == x))))
  (k1: string)
  (v1: string)
  (k2: string)
  (v2: string)
  : Lemma
    (requires with_fixed_point h x v k1 v1 == with_fixed_point h x v k2 v2)
    (ensures k1 == k2 /\ v1 == v2) =
  if k1 = x && v1 = v
  then (if k2 = x && v2 = v then () else fresh k2 v2)
  else if k2 = x && v2 = v then fresh k1 v1 else hinj k1 v1 k2 v2

(* THEOREM. Under that hash a node that is its own parent passes both checks: its id recomputes, and
   its one parent is held. So a walk that finds nothing says nothing about cycles, and the premise
   `hash_injective` does not change that. *)
let clean_walk_admits_a_cycle
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (x: string)
  (actor: string)
  (o: op)
  : Lemma
    (ensures
      verify_dag (with_fixed_point h x (actor ^ "|" ^ enc_op o)) enc_op le
        [{ ekey = x; enode = { dparents = [x]; dactor = actor; dop = o } }]) =
  let h' = with_fixed_point h x (actor ^ "|" ^ enc_op o) in
  assert (isort le [x] == [x]);
  assert (node_hash h' enc_op le [x] actor o == x)

(* ======================================================================================
   3. Intactness — a DAG grown by `append` and `merge` alone has no break.

   The id half is free: `append` mints the id from the content it is storing, so it cannot be
   wrong. The PARENT half is not free, and saying why is half the value of stating this theorem.
   `Dag.append` does not check that `parentId` names a node the DAG holds — it takes the string
   and stores it — so "every parent is present" is a precondition on HOW A DAG WAS GROWN, not a
   property of the constructor. `steps_well_parented` is that precondition, and it is checked
   against the DAG as it stood when each step ran.
   ====================================================================================== *)

(* F#: an `append` (`""` for genesis, so `parents = []`) or a two-parent `merge`. *)
type step (op: eqtype) =
  | SAppend : parent: string -> actor: string -> o: op -> step op
  | SMerge : left: string -> right: string -> actor: string -> o: op -> step op

let step_parents (#op: eqtype) (s: step op) : Tot (list string) =
  match s with
  | SAppend p _ _ -> if p = "" then [] else [p]
  | SMerge l r _ _ -> [l; r]

let step_actor (#op: eqtype) (s: step op) : Tot string =
  match s with
  | SAppend _ a _ -> a
  | SMerge _ _ a _ -> a

let step_op (#op: eqtype) (s: step op) : Tot op =
  match s with
  | SAppend _ _ o -> o
  | SMerge _ _ _ o -> o

(* F#: `Map.add id node` — replace under an existing key, else add. Two appends of the same
   (parent, actor, op) mint the same id and are ONE node, which is the convergence content
   addressing is for; the model must not carry them as two entries. *)
let rec upsert (#op: eqtype) (es: list (entry op)) (e: entry op) : Tot (list (entry op)) =
  match es with
  | [] -> [e]
  | x :: t -> if x.ekey = e.ekey then e :: t else x :: upsert t e

let apply_step
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (s: step op)
  : Tot (list (entry op)) =
  let ps = step_parents s in
  let a = step_actor s in
  let o = step_op s in
  upsert es
    ({ ekey = node_hash h enc_op le ps a o; enode = { dparents = ps; dactor = a; dop = o } })

let rec build
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (ss: list (step op))
  : Tot (list (entry op)) (decreases ss) =
  match ss with
  | [] -> es
  | s :: t -> build h enc_op le (apply_step h enc_op le es s) t

let rec steps_well_parented
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (ss: list (step op))
  : Tot bool (decreases ss) =
  match ss with
  | [] -> true
  | s :: t ->
    match first_absent (keys_of es) (step_parents s) with
    | Found _ -> false
    | Missing -> steps_well_parented h enc_op le (apply_step h enc_op le es s) t

(* ---- the invariants `upsert` keeps ---- *)

let rec upsert_all_ok
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (e: entry op)
  : Lemma
    (requires all_ok h enc_op le es /\ entry_ok h enc_op le e)
    (ensures all_ok h enc_op le (upsert es e)) =
  match es with
  | [] -> ()
  | x :: t -> if x.ekey = e.ekey then () else upsert_all_ok h enc_op le t e

let rec upsert_keys_mono (#op: eqtype) (es: list (entry op)) (e: entry op) (k: string)
  : Lemma (requires mem k (keys_of es)) (ensures mem k (keys_of (upsert es e))) =
  match es with
  | [] -> ()
  | x :: t -> if x.ekey = e.ekey then () else if k = x.ekey then () else upsert_keys_mono t e k

let rec first_absent_mono (keys: list string) (keys': list string) (ps: list string)
  : Lemma
    (requires
      first_absent keys ps == Missing /\ (forall (k: string). mem k keys ==> mem k keys'))
    (ensures first_absent keys' ps == Missing) =
  match ps with
  | [] -> ()
  | _ :: t -> first_absent_mono keys keys' t

let rec parents_present_mono
  (#op: eqtype)
  (keys: list string)
  (keys': list string)
  (es: list (entry op))
  : Lemma
    (requires parents_present keys es /\ (forall (k: string). mem k keys ==> mem k keys'))
    (ensures parents_present keys' es) =
  match es with
  | [] -> ()
  | e :: t ->
    first_absent_mono keys keys' e.enode.dparents;
    parents_present_mono keys keys' t

let rec upsert_parents_present
  (#op: eqtype)
  (keys: list string)
  (es: list (entry op))
  (e: entry op)
  : Lemma
    (requires parents_present keys es /\ first_absent keys e.enode.dparents == Missing)
    (ensures parents_present keys (upsert es e)) =
  match es with
  | [] -> ()
  | x :: t -> if x.ekey = e.ekey then () else upsert_parents_present keys t e

let step_keeps_the_invariants
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (s: step op)
  : Lemma
    (requires
      all_ok h enc_op le es /\ parents_present (keys_of es) es /\
      first_absent (keys_of es) (step_parents s) == Missing)
    (ensures
      all_ok h enc_op le (apply_step h enc_op le es s) /\
      parents_present (keys_of (apply_step h enc_op le es s)) (apply_step h enc_op le es s)) =
  let ps = step_parents s in
  let a = step_actor s in
  let o = step_op s in
  let e: entry op =
    { ekey = node_hash h enc_op le ps a o; enode = { dparents = ps; dactor = a; dop = o } }
  in
  upsert_all_ok h enc_op le es e;
  upsert_parents_present (keys_of es) es e;
  let mono (k: string) : Lemma (mem k (keys_of es) ==> mem k (keys_of (upsert es e))) =
    if mem k (keys_of es) then upsert_keys_mono es e k else ()
  in
  FStar.Classical.forall_intro mono;
  parents_present_mono (keys_of es) (keys_of (upsert es e)) (upsert es e)

let rec intact_verifies_from
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (ss: list (step op))
  : Lemma
    (requires
      all_ok h enc_op le es /\ parents_present (keys_of es) es /\
      steps_well_parented h enc_op le es ss)
    (ensures verify_dag h enc_op le (build h enc_op le es ss))
    (decreases ss) =
  match ss with
  | [] -> break_none_iff h enc_op le es
  | s :: t ->
    step_keeps_the_invariants h enc_op le es s;
    intact_verifies_from h enc_op le (apply_step h enc_op le es s) t

(* THEOREM. A DAG grown from nothing by `append` and `merge`, each naming parents the DAG already
   held, verifies: `Dag.firstBreak` finds neither a content-id mismatch nor a missing parent. *)
let intact_verifies
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (ss: list (step op))
  : Lemma
    (requires steps_well_parented h enc_op le [] ss)
    (ensures verify_dag h enc_op le (build h enc_op le [] ss)) =
  intact_verifies_from h enc_op le [] ss

(* ======================================================================================
   4. Tamper detection over the DAG.

   A TAMPER is one node's content changed with its ADDRESS left as it was — the whole DAG
   otherwise untouched, every other id exactly as it was minted. That is the threat the content
   id exists to catch, and it is precisely NOT a rewrite: an attacker who re-mints the tampered
   node's id and then every descendant's produces a DAG that is intact by construction, and the
   claims ladder says so.
   ====================================================================================== *)

(* What the id is minted from — the parents only up to the sort, per section 1. Two nodes for
   which this is true are indistinguishable to `Dag.nodeHash`, so a change that keeps it is not a
   tamper this walker can find, and one that breaks it is. *)
let same_preimage (#op: eqtype) (le: string -> string -> bool) (n: dnode op) (n': dnode op)
  : Tot bool =
  isort le n.dparents = isort le n'.dparents && n.dactor = n'.dactor && n.dop = n'.dop

(* F#: replacing a node in the map under the SAME key — `Map.add k tamperedNode dag.Nodes`. *)
let rec retarget (#op: eqtype) (es: list (entry op)) (k: string) (n': dnode op)
  : Tot (list (entry op)) =
  match es with
  | [] -> []
  | e :: t -> if e.ekey = k then { ekey = e.ekey; enode = n' } :: t else e :: retarget t k n'

let tamper_changes_the_id
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (inj: node_injective_on op h enc_op le id_ok actor_ok)
  (n: dnode op)
  (n': dnode op)
  : Lemma
    (requires
      ids_all id_ok n.dparents /\ ids_all id_ok n'.dparents /\ actor_ok n.dactor /\
      actor_ok n'.dactor /\ not (same_preimage le n n'))
    (ensures
      ~(node_hash h enc_op le n'.dparents n'.dactor n'.dop ==
        node_hash h enc_op le n.dparents n.dactor n.dop)) =
  if node_hash h enc_op le n'.dparents n'.dactor n'.dop =
     node_hash h enc_op le n.dparents n.dactor n.dop
  then inj n'.dparents n'.dactor n'.dop n.dparents n.dactor n.dop
  else ()

let rec retarget_breaks_all_ok
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (k: string)
  (n: dnode op)
  (n': dnode op)
  : Lemma
    (requires
      lookup_node es k == Found n /\
      ~(node_hash h enc_op le n'.dparents n'.dactor n'.dop == k))
    (ensures not (all_ok h enc_op le (retarget es k n'))) =
  match es with
  | [] -> ()
  | e :: t -> if e.ekey = k then () else retarget_breaks_all_ok h enc_op le t k n n'

(* THEOREM. Change one node's op, actor or parent multiset while leaving its id as it was, in a
   DAG whose node under that id was intact, and `Dag.firstBreak` reports a break — under the
   injectivity premise and nothing else. Since Phase 145 that premise is `node_injective_on`,
   whose two remaining assumptions (`hash_injective`, `op_codec_injective`) a caller composes
   through `node_injective_derived`; the well-formedness beside it is what the splice lemmas need
   and what production supplies. *)
let tamper_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (inj: node_injective_on op h enc_op le id_ok actor_ok)
  (es: list (entry op))
  (k: string)
  (n: dnode op)
  (n': dnode op)
  : Lemma
    (requires
      lookup_node es k == Found n /\
      k == node_hash h enc_op le n.dparents n.dactor n.dop /\
      ids_all id_ok n.dparents /\ ids_all id_ok n'.dparents /\ actor_ok n.dactor /\
      actor_ok n'.dactor /\ not (same_preimage le n n'))
    (ensures not (verify_dag h enc_op le (retarget es k n'))) =
  tamper_changes_the_id h enc_op le id_ok actor_ok inj n n';
  retarget_breaks_all_ok h enc_op le es k n n';
  break_none_iff h enc_op le (retarget es k n')

(* The three tampers named one at a time, because "the pre-image differs" is the right general
   statement and the wrong one to read a threat model off. Each is the theorem above with the
   differing field supplying the premise. *)

let tamper_op_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (inj: node_injective_on op h enc_op le id_ok actor_ok)
  (es: list (entry op))
  (k: string)
  (n: dnode op)
  (o': op)
  : Lemma
    (requires
      lookup_node es k == Found n /\
      k == node_hash h enc_op le n.dparents n.dactor n.dop /\ ids_all id_ok n.dparents /\
      actor_ok n.dactor /\ ~(o' == n.dop))
    (ensures
      not
        (verify_dag h enc_op le
          (retarget es k ({ dparents = n.dparents; dactor = n.dactor; dop = o' })))) =
  tamper_detected h enc_op le id_ok actor_ok inj es k n
    ({ dparents = n.dparents; dactor = n.dactor; dop = o' })

let tamper_actor_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (inj: node_injective_on op h enc_op le id_ok actor_ok)
  (es: list (entry op))
  (k: string)
  (n: dnode op)
  (a': string)
  : Lemma
    (requires
      lookup_node es k == Found n /\
      k == node_hash h enc_op le n.dparents n.dactor n.dop /\ ids_all id_ok n.dparents /\
      actor_ok n.dactor /\ actor_ok a' /\ ~(a' == n.dactor))
    (ensures
      not
        (verify_dag h enc_op le
          (retarget es k ({ dparents = n.dparents; dactor = a'; dop = n.dop })))) =
  tamper_detected h enc_op le id_ok actor_ok inj es k n
    ({ dparents = n.dparents; dactor = a'; dop = n.dop })

(* Re-parenting is detected exactly when it moves the parent MULTISET — which is the honest
   statement, and the one `parent_reorder_undetected` below is the other half of. *)
let tamper_parents_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (id_ok: string -> bool)
  (actor_ok: string -> bool)
  (inj: node_injective_on op h enc_op le id_ok actor_ok)
  (es: list (entry op))
  (k: string)
  (n: dnode op)
  (ps': list string)
  : Lemma
    (requires
      lookup_node es k == Found n /\
      k == node_hash h enc_op le n.dparents n.dactor n.dop /\ ids_all id_ok n.dparents /\
      ids_all id_ok ps' /\ actor_ok n.dactor /\ ~(isort le n.dparents == isort le ps'))
    (ensures
      not
        (verify_dag h enc_op le
          (retarget es k ({ dparents = ps'; dactor = n.dactor; dop = n.dop })))) =
  tamper_detected h enc_op le id_ok actor_ok inj es k n
    ({ dparents = ps'; dactor = n.dactor; dop = n.dop })

(* ---- the second break class: a parent the DAG does not hold ---- *)

let rec dangling_parent_absent
  (#op: eqtype)
  (keys: list string)
  (es: list (entry op))
  (e: entry op)
  (p: string)
  : Lemma
    (requires mem e es /\ mem p e.enode.dparents /\ not (mem p keys))
    (ensures not (parents_present keys es)) =
  match es with
  | [] -> ()
  | x :: t ->
    let rec absent (ps: list string) : Lemma (requires mem p ps) (ensures ~(first_absent keys ps == Missing)) =
      match ps with
      | [] -> ()
      | q :: r -> if q = p then () else absent r
    in
    if x = e
    then absent e.enode.dparents
    else
      match first_absent keys x.enode.dparents with
      | Found _ -> ()
      | Missing -> dangling_parent_absent keys t e p

(* THEOREM (no hypothesis at all). Dropping a node another node names — or naming a parent that
   was never there — is found by the second clause of the walk. The hash is not consulted. *)
let dangling_parent_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (es: list (entry op))
  (e: entry op)
  (p: string)
  : Lemma
    (requires mem e es /\ mem p e.enode.dparents /\ not (mem p (keys_of es)))
    (ensures not (verify_dag h enc_op le es)) =
  dangling_parent_absent (keys_of es) es e p;
  break_none_iff h enc_op le es

(* ======================================================================================
   5. The boundary the sort creates — stated as theorems, not as prose.
   ====================================================================================== *)

(* NOT a tamper: re-ordering a node's parents leaves its id alone, because the pre-image is
   sorted. Nothing here detects it, and nothing should — see the next theorem for what the sort
   buys, and the claims ladder for what it costs. *)
let parent_reorder_undetected
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (ps: list string)
  (ps': list string)
  (a: string)
  (o: op)
  : Lemma
    (requires isort le ps == isort le ps')
    (ensures node_hash h enc_op le ps a o == node_hash h enc_op le ps' a o) = ()

(* … and what the sort buys, which is Phase 64.1's whole point: `merge(A,B)` and `merge(B,A)`
   converge to one content id, so two hosts reconciling the same pair mint the same node. Needs
   only that the comparison is a total order — nothing about the hash. `append` gives none or one
   parent and `merge` exactly two; since Phase 311 `appendOn` / `mergeAll` give any number, and
   section 5b states the general case. *)
let merge_id_parent_order_independent
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (x: string)
  (y: string)
  (a: string)
  (o: op)
  : Lemma
    (requires total_order le)
    (ensures node_hash h enc_op le [x; y] a o == node_hash h enc_op le [y; x] a o) = ()

(* ======================================================================================
   5b. N-parent nodes (Phase 311; F#: `Dag.appendOn`, `Dag.mergeAll`, `Dag.nodeId`).

   Production builds a node over ANY number of parents since Phase 311: `appendOn` stores the
   parents as given, and `mergeAll` stores the heads it converges DEDUPLICATED and SORTED, so the
   node a set of heads converges in is a function of the set. Both mint the id through the one
   `nodeHash`, which sorts again. Two theorems say what that buys:

     - `append_on_is_merge_all` — over distinct parents, the node `appendOn` mints has the id
       `mergeAll` gives the same heads: no consumer needs a private `nodeHash` to name the
       convergence it is about to write.
     - `merge_all_set_determined` — two head lists holding the same ids, in any order and with any
       repetition, converge to one id: two replicas folding the same heads mint the same node. Section
       5's two-parent `merge_id_parent_order_independent` is its smallest case.

   Both need the comparison to be a total order that is also TRANSITIVE, which `total_order` above
   does not state (it was enough for two elements). `String.CompareOrdinal(a, b) <= 0` is all three.
   Prims-only, as the rest of the module: the sortedness and distinctness helpers are spelled here.
   ====================================================================================== *)

(* What `le` must also be for a sorted list to be unique: transitive. *)
let le_transitive (le: string -> string -> bool) : prop =
  forall (x: string) (y: string) (z: string). (le x y /\ le y z) ==> le x z

(* Adjacent pairs in order — what `isort` produces under a total order. *)
let rec sorted (le: string -> string -> bool) (l: list string) : Tot bool =
  match l with
  | [] -> true
  | [_] -> true
  | x :: y :: t -> le x y && sorted le (y :: t)

(* No id twice. *)
let rec no_dup (l: list string) : Tot bool =
  match l with
  | [] -> true
  | x :: t -> not (mem x t) && no_dup t

(* F#: `List.distinct`. Kept LAST occurrences rather than first — the order is erased by the sort
   that follows it in `mergeAll`, so only the set it keeps matters. *)
let rec dedup (l: list string) : Tot (list string) =
  match l with
  | [] -> []
  | x :: t -> if mem x t then dedup t else x :: dedup t

(* F#: the parents `Dag.mergeAll` stores — `heads |> List.distinct |> ordinalSort`. *)
let merge_all_parents (le: string -> string -> bool) (heads: list string) : Tot (list string) =
  isort le (dedup heads)

(* F#: the id `Dag.mergeAll` mints — `nodeHash` over the parents it stores. *)
let merge_all_id
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (heads: list string)
  (actor: string)
  (o: op)
  : Tot string =
  node_hash h enc_op le (merge_all_parents le heads) actor o

let rec insert_mem (le: string -> string -> bool) (x: string) (l: list string) (y: string)
  : Lemma (ensures mem y (insert le x l) == (y = x || mem y l)) (decreases l) =
  match l with
  | [] -> ()
  | z :: t -> if le x z then () else insert_mem le x t y

let rec isort_mem (le: string -> string -> bool) (l: list string) (y: string)
  : Lemma (ensures mem y (isort le l) == mem y l) (decreases l) =
  match l with
  | [] -> ()
  | x :: t -> isort_mem le t y; insert_mem le x (isort le t) y

let rec insert_sorted (le: string -> string -> bool) (x: string) (l: list string)
  : Lemma (requires total_order le /\ sorted le l) (ensures sorted le (insert le x l)) (decreases l) =
  match l with
  | [] -> ()
  | z :: t ->
    if le x z then ()
    else begin
      insert_sorted le x t;
      match t with
      | [] -> ()
      | w :: _ -> insert_mem le x t w
    end

let rec isort_sorted (le: string -> string -> bool) (l: list string)
  : Lemma (requires total_order le) (ensures sorted le (isort le l)) (decreases l) =
  match l with
  | [] -> ()
  | x :: t -> isort_sorted le t; insert_sorted le x (isort le t)

let rec insert_no_dup (le: string -> string -> bool) (x: string) (l: list string)
  : Lemma (requires no_dup l /\ not (mem x l)) (ensures no_dup (insert le x l)) (decreases l) =
  match l with
  | [] -> ()
  | z :: t ->
    if le x z then ()
    else begin
      insert_no_dup le x t;
      insert_mem le x t z
    end

let rec isort_no_dup (le: string -> string -> bool) (l: list string)
  : Lemma (requires no_dup l) (ensures no_dup (isort le l)) (decreases l) =
  match l with
  | [] -> ()
  | x :: t ->
    isort_no_dup le t;
    isort_mem le t x;
    insert_no_dup le x (isort le t)

let rec dedup_mem (l: list string) (y: string)
  : Lemma (ensures mem y (dedup l) == mem y l) (decreases l) =
  match l with
  | [] -> ()
  | _ :: t -> dedup_mem t y

let rec dedup_no_dup (l: list string)
  : Lemma (ensures no_dup (dedup l)) (decreases l) =
  match l with
  | [] -> ()
  | x :: t -> dedup_no_dup t; dedup_mem t x

(* A sorted list's head is below every member — where transitivity is used. *)
let rec sorted_head_least (le: string -> string -> bool) (x: string) (t: list string) (y: string)
  : Lemma (requires le_transitive le /\ sorted le (x :: t) /\ mem y t) (ensures le x y) (decreases t) =
  match t with
  | [] -> ()
  | z :: r -> if y = z then () else sorted_head_least le z r y

(* THE UNIQUENESS a set-determined id rests on: two sorted, repetition-free lists holding the same
   ids are the same list. *)
let rec sorted_unique (le: string -> string -> bool) (a: list string) (b: list string)
  : Lemma
    (requires total_order le /\ le_transitive le /\ sorted le a /\ sorted le b /\ no_dup a /\ no_dup b /\
              (forall (y: string). mem y a == mem y b))
    (ensures a == b)
    (decreases a) =
  match a, b with
  | [], [] -> ()
  | [], y :: _ -> assert (mem y b)
  | x :: _, [] -> assert (mem x a)
  | x :: ta, y :: tb ->
    if x = y then begin
      assert (forall (z: string). mem z ta == mem z tb);
      sorted_unique le ta tb
    end
    else begin
      assert (mem y a);
      sorted_head_least le x ta y;
      assert (mem x b);
      sorted_head_least le y tb x
    end

(* THEOREM (Phase 311). Over distinct parents, `appendOn` mints `mergeAll`'s id. *)
let append_on_is_merge_all
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (parents: list string)
  (actor: string)
  (o: op)
  : Lemma
    (requires total_order le /\ le_transitive le /\ no_dup parents)
    (ensures node_hash h enc_op le parents actor o == merge_all_id h enc_op le parents actor o) =
  let s = isort le parents in
  let m = isort le (merge_all_parents le parents) in
  isort_sorted le parents;
  isort_no_dup le parents;
  isort_sorted le (dedup parents);
  dedup_no_dup parents;
  isort_no_dup le (dedup parents);
  isort_sorted le (merge_all_parents le parents);
  isort_no_dup le (merge_all_parents le parents);
  let same (y: string) : Lemma (mem y s == mem y m) =
    isort_mem le parents y;
    isort_mem le (merge_all_parents le parents) y;
    isort_mem le (dedup parents) y;
    dedup_mem parents y
  in
  FStar.Classical.forall_intro same;
  sorted_unique le s m

(* THEOREM (Phase 311). Two head lists holding the same ids — any order, any repetition — converge
   to one id. *)
let merge_all_set_determined
  (#op: eqtype)
  (h: string -> string -> string)
  (enc_op: op -> string)
  (le: string -> string -> bool)
  (heads1: list string)
  (heads2: list string)
  (actor: string)
  (o: op)
  : Lemma
    (requires total_order le /\ le_transitive le /\ (forall (y: string). mem y heads1 == mem y heads2))
    (ensures merge_all_id h enc_op le heads1 actor o == merge_all_id h enc_op le heads2 actor o) =
  let m1 = isort le (merge_all_parents le heads1) in
  let m2 = isort le (merge_all_parents le heads2) in
  dedup_no_dup heads1;
  dedup_no_dup heads2;
  isort_no_dup le (dedup heads1);
  isort_no_dup le (dedup heads2);
  isort_no_dup le (merge_all_parents le heads1);
  isort_no_dup le (merge_all_parents le heads2);
  isort_sorted le (merge_all_parents le heads1);
  isort_sorted le (merge_all_parents le heads2);
  let same (y: string) : Lemma (mem y m1 == mem y m2) =
    isort_mem le (merge_all_parents le heads1) y;
    isort_mem le (merge_all_parents le heads2) y;
    isort_mem le (dedup heads1) y;
    isort_mem le (dedup heads2) y;
    dedup_mem heads1 y;
    dedup_mem heads2 y
  in
  FStar.Classical.forall_intro same;
  sorted_unique le m1 m2

(* ======================================================================================
   6. The linear chain (F#: `OpRecord<'Op>` and the `OpStream` walkers).

   `Seq` is an `int` in production and a Peano numeral here, for the reason section 11 of
   `DagFold.fst` uses a list as its walk fuel: F*'s F# backend extracts integers to `Prims.int`
   and arithmetic to `Prims` operators the oracle shim does not supply, and the shim exists to be
   five lines rather than a runtime. The walk only ever needs zero and successor, which is what a
   numeral is. `show` renders one — the model does not own `string (i: int)` any more than it owns
   the hash.
   ====================================================================================== *)

type pos =
  | PZero : pos
  | PSucc : pos -> pos

type record (op: eqtype) =
  { rseq: pos; ractor: string; rop: op; rprev: string; rhash: string }

(* F#: `StreamConfig.canonical`'s `payloadAs` — the `{seq, actor, op}` envelope, with the actor
   the typed object `Actor.encode` emits (Phase 320, which folded attribution into the chain). *)
let rec_payload
  (#op: eqtype)
  (show: pos -> string)
  (enc_op: op -> string)
  (s: pos)
  (a: string)
  (o: op)
  : Tot string =
  "{\"seq\":" ^ show s ^ ",\"actor\":" ^ a ^ ",\"op\":" ^ enc_op o ^ "}"

(* F#: `hashFn prev (cfg.Payload r.Seq r.Actor (w.Encode r.Op))`. *)
let rec_hash
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (s: pos)
  (a: string)
  (o: op)
  : Tot string =
  h prev (rec_payload show enc_op s a o)

(* ---- 6b. The envelope parse — the linear side's premise, DECOMPOSED (Phase 197) ----

   Phase 136 took the linear side's injectivity bundled: "the record hash determines the
   predecessor, the sequence, the actor and the op". Phase 145 unbundled the DAG's and deliberately
   left this one, because its pre-image is not `nodeHash`'s two splices but a four-way JSON
   envelope, `{"seq":<n>,"actor":<a>,"op":<o>}`, and the argument is a PARSE rather than a split.
   This section does it, with the machinery section 1b already has, and what it finds is that the
   parse is three splits in a row, each forced by the FIRST symbol of the separator that follows:

     1. the SEQUENCE is cut at the first comma — `app_sep_split` — because a numeral carries none;
     2. the ACTOR is cut at the comma that opens `,"op":` — `splice_split` — because the actor code
        is prefix-free (the same premise the DAG's `|` splice takes, `actor_code_prefix_free`,
        and NOT comma-freedom: `Actor.encode` emits `{"kind":"human","id":"a,b"}` for an id with a
        comma in it, so the numeral's argument is unavailable here);
     3. the OP is what is left before the closing brace — `app_snoc_inj` — and it needs NOTHING of
        the op encoding's alphabet: whatever `enc_op o` contains, `x ^ "}" == y ^ "}"` forces
        `x == y`, so the op codec is asked for injectivity (`op_codec_injective`, premise 4) and
        for no shape condition at all.

   The digraphs the envelope's separators are made of (`,"`, `":`) are therefore not what the
   proof spends: `,"actor":` and `,"op":` matter only through their leading comma, and
   `{"seq":` and `"actor":` and `"op":` are cancelled as shared prefixes without being read at all
   (`app_cancel_left`). The two literal facts the proof does need — that each separator begins
   with the comma symbol — are discharged by normalising the string literals (`assert_norm`), so
   the reading hypothesis is the one section 1b already states plus one more symbol, the brace.

   What is NEW as a named premise is the numeral: `seq_numeral_code` says `show` is injective and
   emits no comma. Production's `show` is `string : int -> string`, which is both; the
   differential measures it beside the parse. The op codec's premise is unchanged and is spent
   exactly once, on the equal encodings the parse hands back.

   So the linear side now mirrors the DAG's exactly: `rec_injective_on` is the composite the
   tamper and signed-head theorems take, RESTRICTED to actor strings the code emits (what the
   splice needs, and what production supplies — a stored actor is an `Actor` the walker
   re-encodes with `Actor.encode`), and `rec_injective_derived` builds it from `hash_injective`,
   `op_codec_injective`, the reading, the numeral code and the actor code. The bundled premise is
   gone: nothing in this module takes the unrestricted form, and the unrestricted form is not a
   theorem — over a FREE actor string `A,"op":B` with op `C` and actor `A` with an op encoding
   `B,"op":C` mint one envelope, which is the ambiguity the restriction excludes. *)

(* A shared prefix cancels. *)
let rec app_cancel_left (#a: Type) (p: list a) (x: list a) (y: list a)
  : Lemma (requires app p x == app p y) (ensures x == y) =
  match p with
  | [] -> ()
  | _ :: t -> app_cancel_left t x y

(* A shared ONE-SYMBOL suffix cancels, whatever the two lists contain — the closing brace's
   argument, and the reason the op encoding needs no alphabet condition. *)
let rec app_snoc_inj (#a: Type) (c: a) (x: list a) (y: list a)
  : Lemma (requires app x [c] == app y [c]) (ensures x == y) =
  match x, y with
  | [], [] -> ()
  | [], _ :: t -> app_cons_nonempty t c []
  | _ :: t, [] -> app_cons_nonempty t c []
  | _ :: xt, _ :: yt -> app_snoc_inj c xt yt

(* PREMISE (new, named) — the sequence numeral's code: `show` is injective and a numeral carries
   no comma. Production's `show` is `string` on an `int`. *)
[@@ noextract_to "FSharp"]
let seq_numeral_code (#sym: eqtype) (reveal: string -> list sym) (comma: sym) (show: pos -> string)
  : prop =
  (forall (s: pos). sym_free comma (reveal (show s))) /\
  (forall (s: pos) (t: pos). show s == show t ==> s == t)

(* PREMISE 3 again, named so the linear side can spend it: the actor code is prefix-free. It is
   the `code` hypothesis `node_injective_derived` takes inline, and nothing stronger. *)
[@@ noextract_to "FSharp"]
let actor_code_prefix_free (#sym: eqtype) (reveal: string -> list sym) (actor_ok: string -> bool)
  : prop =
  forall (x: string) (y: string).
    actor_ok x /\ actor_ok y ==> not (proper_prefix (reveal x) (reveal y))

(* The envelope, read as its symbols: six concatenations peeled by `faithful_cat`, and the two
   separators' leading commas exposed by normalising the literals. *)
let rec_payload_symbols
  (#sym: eqtype)
  (#op: eqtype)
  (reveal: string -> list sym)
  (comma: sym)
  (close: sym)
  (show: pos -> string)
  (enc_op: op -> string)
  (s: pos)
  (a: string)
  (o: op)
  : Lemma
    (requires symbols_faithful reveal /\ reveal "," == [comma] /\ reveal "}" == [close])
    (ensures
      reveal (rec_payload show enc_op s a o) ==
      app (reveal "{\"seq\":")
        (app (reveal (show s))
          (comma :: app (reveal "\"actor\":")
            (app (reveal a)
              (comma :: app (reveal "\"op\":") (app (reveal (enc_op o)) [close])))))) =
  assert_norm (",\"actor\":" == "," ^ "\"actor\":");
  assert_norm (",\"op\":" == "," ^ "\"op\":");
  faithful_cat reveal "," "\"actor\":";
  faithful_cat reveal "," "\"op\":";
  faithful_cat reveal (enc_op o) "}";
  faithful_cat reveal ",\"op\":" (enc_op o ^ "}");
  faithful_cat reveal a (",\"op\":" ^ enc_op o ^ "}");
  faithful_cat reveal ",\"actor\":" (a ^ ",\"op\":" ^ enc_op o ^ "}");
  faithful_cat reveal (show s) (",\"actor\":" ^ a ^ ",\"op\":" ^ enc_op o ^ "}");
  faithful_cat reveal "{\"seq\":" (show s ^ ",\"actor\":" ^ a ^ ",\"op\":" ^ enc_op o ^ "}")

(* THEOREM — THE ENVELOPE PARSE. Two payloads that are one string carry one sequence, one actor
   and one op ENCODING, for actors the code emits. Three splits, each forced by the first symbol
   of the separator that follows it, and the closing brace cancelled last. *)
let rec_payload_parsed
  (#sym: eqtype)
  (#op: eqtype)
  (reveal: string -> list sym)
  (comma: sym)
  (close: sym)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (s1: pos)
  (a1: string)
  (o1: op)
  (s2: pos)
  (a2: string)
  (o2: op)
  : Lemma
    (requires
      symbols_faithful reveal /\ reveal "," == [comma] /\ reveal "}" == [close] /\
      seq_numeral_code reveal comma show /\ actor_code_prefix_free reveal actor_ok /\
      actor_ok a1 /\ actor_ok a2 /\
      rec_payload show enc_op s1 a1 o1 == rec_payload show enc_op s2 a2 o2)
    (ensures s1 == s2 /\ a1 == a2 /\ enc_op o1 == enc_op o2) =
  rec_payload_symbols reveal comma close show enc_op s1 a1 o1;
  rec_payload_symbols reveal comma close show enc_op s2 a2 o2;
  let op1 = app (reveal "\"op\":") (app (reveal (enc_op o1)) [close]) in
  let op2 = app (reveal "\"op\":") (app (reveal (enc_op o2)) [close]) in
  let act1 = app (reveal "\"actor\":") (app (reveal a1) (comma :: op1)) in
  let act2 = app (reveal "\"actor\":") (app (reveal a2) (comma :: op2)) in
  (* 1. the sequence: cut at the first comma, which a numeral does not carry *)
  app_cancel_left
    (reveal "{\"seq\":")
    (app (reveal (show s1)) (comma :: act1))
    (app (reveal (show s2)) (comma :: act2));
  app_sep_split comma (reveal (show s1)) act1 (reveal (show s2)) act2;
  faithful_det reveal (show s1) (show s2);
  (* 2. the actor: cut at the comma opening `,"op":`, forced by the code's prefix-freedom *)
  app_cancel_left (reveal "\"actor\":") (app (reveal a1) (comma :: op1)) (app (reveal a2) (comma :: op2));
  splice_split comma (reveal a1) op1 (reveal a2) op2;
  faithful_det reveal a1 a2;
  (* 3. the op: what is left before the brace, whatever it contains *)
  app_cancel_left (reveal "\"op\":") (app (reveal (enc_op o1)) [close]) (app (reveal (enc_op o2)) [close]);
  app_snoc_inj close (reveal (enc_op o1)) (reveal (enc_op o2));
  faithful_det reveal (enc_op o1) (enc_op o2)

(* The composite the linear theorems take — Phase 136's `rec_injective`, RESTRICTED to actor
   strings the code emits, exactly as `node_injective_on` is the DAG's. Injective in FOUR
   components, the predecessor's hash among them: that is what makes a chain re-cut from a
   different history detectable rather than merely different. *)
[@@ noextract_to "FSharp"]
let rec_injective_on
  (op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  : Type =
  p1: string -> s1: pos -> a1: string -> o1: op ->
  p2: string -> s2: pos -> a2: string -> o2: op ->
  Lemma
    (requires
      actor_ok a1 /\ actor_ok a2 /\
      rec_hash h show enc_op p1 s1 a1 o1 == rec_hash h show enc_op p2 s2 a2 o2)
    (ensures p1 == p2 /\ s1 == s2 /\ a1 == a2 /\ o1 == o2)

(* THE DISCHARGE. The composite is BUILT from the named premises: the hash's injectivity, the op
   codec's, the reading of a string, the numeral code and the actor code. Nothing about the record
   hash is bundled any more. *)
let rec_injective_derived
  (#sym: eqtype)
  (op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (reveal: string -> list sym)
  (comma: sym)
  (close: sym)
  (actor_ok: string -> bool)
  (hinj: hash_injective h)
  (oinj: op_codec_injective op enc_op)
  (reading: squash (symbols_faithful reveal /\ reveal "," == [comma] /\ reveal "}" == [close]))
  (numeral: squash (seq_numeral_code reveal comma show))
  (code: squash (actor_code_prefix_free reveal actor_ok))
  : rec_injective_on op h show enc_op actor_ok =
  fun p1 s1 a1 o1 p2 s2 a2 o2 ->
    hinj p1 (rec_payload show enc_op s1 a1 o1) p2 (rec_payload show enc_op s2 a2 o2);
    rec_payload_parsed reveal comma close show enc_op actor_ok s1 a1 o1 s2 a2 o2;
    oinj o1 o2

(* Every record's actor is one the code emits — what the theorems below ask of a chain, and what
   production supplies, since a stored actor is a typed `Actor`. *)
[@@ noextract_to "FSharp"]
let rec actors_ok (#op: eqtype) (actor_ok: string -> bool) (rs: list (record op)) : Tot bool =
  match rs with
  | [] -> true
  | r :: t -> actor_ok r.ractor && actors_ok actor_ok t

(* F#: `ChainBreak`, with `ChainBreakReason.toString`'s spellings verbatim. `Index` is the walk's
   own position, which is where production takes it from too. *)
type cbreak = { cindex: pos; creason: string; cexpected: string; cgot: string }

(* F#: `OpStream.firstChainBreak` (over a `Stream`'s config), clause for clause: sequence, then prev-link, then the
   record's own recomputed hash — and the hash is computed only after the two cheap checks pass,
   as production's comment says it is. *)
let rec first_chain_break_from
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  : Tot (found cbreak) (decreases rs) =
  match rs with
  | [] -> Missing
  | r :: rest ->
    if not (r.rseq = i)
    then
      Found
        ({ cindex = i;
           creason = "sequence-number mismatch";
           cexpected = show i;
           cgot = show r.rseq })
    else if not (r.rprev = prev)
    then
      Found
        ({ cindex = i; creason = "prev-hash link broken"; cexpected = prev; cgot = r.rprev })
    else
      let expected = rec_hash h show enc_op prev r.rseq r.ractor r.rop in
      if not (r.rhash = expected)
      then
        Found
          ({ cindex = i;
             creason = "hash mismatch (tampered op/actor/seq)";
             cexpected = expected;
             cgot = r.rhash })
      else first_chain_break_from h show enc_op r.rhash (PSucc i) rest

(* F#: `OpStream.firstChainBreak` — the canonical config's genesis is `""`, and the walk starts at
   sequence zero. `genesis` stays a parameter because `StreamConfig` makes it one. *)
let first_chain_break
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (rs: list (record op))
  : Tot (found cbreak) =
  first_chain_break_from h show enc_op genesis PZero rs

(* F#: `OpStream.verifyChain`. *)
let verify_chain
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (rs: list (record op))
  : Tot bool =
  match first_chain_break h show enc_op genesis rs with
  | Missing -> true
  | Found _ -> false

let rec chain_ok_from
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  : Tot bool (decreases rs) =
  match rs with
  | [] -> true
  | r :: rest ->
    r.rseq = i && r.rprev = prev &&
    r.rhash = rec_hash h show enc_op prev r.rseq r.ractor r.rop &&
    chain_ok_from h show enc_op r.rhash (PSucc i) rest

let rec chain_break_none_iff
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  : Lemma
    (ensures
      (match first_chain_break_from h show enc_op prev i rs with
       | Missing -> true
       | Found _ -> false) == chain_ok_from h show enc_op prev i rs)
    (decreases rs) =
  match rs with
  | [] -> ()
  | r :: rest ->
    if not (r.rseq = i) then ()
    else if not (r.rprev = prev) then ()
    else if not (r.rhash = rec_hash h show enc_op prev r.rseq r.ractor r.rop) then ()
    else chain_break_none_iff h show enc_op r.rhash (PSucc i) rest

(* ---- intactness ---- *)

(* One `append`: the actor and the op. F#: `OpStream.append`, whose `seq` is the record count
   and whose `prev` is the last record's hash (the genesis sentinel when there is none). The
   domain reducer is orthogonal to the chain — `append` refuses on a rejection and chains nothing
   — so what the model builds is the chain shape of a run of SUCCESSFUL appends. *)
type cstep (op: eqtype) = { cactor: string; cop: op }

let append_rec
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (a: string)
  (o: op)
  : Tot (record op) =
  { rseq = i; ractor = a; rop = o; rprev = prev; rhash = rec_hash h show enc_op prev i a o }

let rec build_chain
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (cs: list (cstep op))
  : Tot (list (record op)) (decreases cs) =
  match cs with
  | [] -> []
  | c :: t ->
    let r = append_rec h show enc_op prev i c.cactor c.cop in
    r :: build_chain h show enc_op r.rhash (PSucc i) t

let rec intact_chain_from
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (cs: list (cstep op))
  : Lemma
    (ensures chain_ok_from h show enc_op prev i (build_chain h show enc_op prev i cs))
    (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t ->
    let r = append_rec h show enc_op prev i c.cactor c.cop in
    intact_chain_from h show enc_op r.rhash (PSucc i) t

(* THEOREM. A chain grown from genesis by `append` alone verifies. *)
let intact_chain_verifies
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (cs: list (cstep op))
  : Lemma
    (ensures
      verify_chain h show enc_op genesis (build_chain h show enc_op genesis PZero cs)) =
  intact_chain_from h show enc_op genesis PZero cs;
  chain_break_none_iff h show enc_op genesis PZero (build_chain h show enc_op genesis PZero cs)

(* ---- tamper detection ---- *)

let rec record_at (#op: eqtype) (rs: list (record op)) (n: pos) : Tot (found (record op)) (decreases rs) =
  match rs, n with
  | [], _ -> Missing
  | r :: _, PZero -> Found r
  | _ :: t, PSucc m -> record_at t m

let rec replace_at (#op: eqtype) (rs: list (record op)) (n: pos) (r': record op)
  : Tot (list (record op)) (decreases rs) =
  match rs, n with
  | [], _ -> []
  | _ :: t, PZero -> r' :: t
  | r :: t, PSucc m -> r :: replace_at t m r'

(* A tamper on the linear side, in the same shape as the DAG's: the record's ADDRESSING — its
   stored hash and its prev-link — is left exactly as it was, and its content moves. *)
let same_content (#op: eqtype) (r: record op) (r': record op) : Tot bool =
  r.rseq = r'.rseq && r.ractor = r'.ractor && r.rop = r'.rop

(* THEOREM. Change one record's sequence, actor or op and leave its two hash fields alone, in a
   chain that was intact, and `OpStream.firstChainBreak` reports a break. The sequence arm needs
   nothing; the other two are where the premise is spent. *)
let rec chain_tamper_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      chain_ok_from h show enc_op prev i rs /\ record_at rs n == Found r /\
      actor_ok r.ractor /\ actor_ok r'.ractor /\
      r'.rprev == r.rprev /\ r'.rhash == r.rhash /\ not (same_content r r'))
    (ensures not (chain_ok_from h show enc_op prev i (replace_at rs n r')))
    (decreases rs) =
  match rs, n with
  | [], _ -> ()
  | x :: t, PZero ->
    if r'.rseq = i
    then
      begin
        if r'.rhash = rec_hash h show enc_op prev r'.rseq r'.ractor r'.rop
        then inj prev r'.rseq r'.ractor r'.rop prev r.rseq r.ractor r.rop
        else ()
      end
    else ()
  | x :: t, PSucc m ->
    chain_tamper_detected h show enc_op actor_ok inj x.rhash (PSucc i) t m r r'

(* THEOREM (no hypothesis at all). Re-pointing one record's `PrevHash` is found by the prev-link
   check, which compares stored data against the walk's own running value and never consults the
   hash. This is what makes a re-ordered or spliced chain detectable independently of the hash's
   strength. *)
let rec chain_tamper_prev_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      chain_ok_from h show enc_op prev i rs /\ record_at rs n == Found r /\
      r'.rseq == r.rseq /\ ~(r'.rprev == r.rprev))
    (ensures not (chain_ok_from h show enc_op prev i (replace_at rs n r')))
    (decreases rs) =
  match rs, n with
  | [], _ -> ()
  | _ :: _, PZero -> ()
  | x :: t, PSucc m -> chain_tamper_prev_detected h show enc_op x.rhash (PSucc i) t m r r'

(* THEOREM (no hypothesis at all). Re-numbering one record is found by the sequence check, for the
   same reason. *)
let rec chain_tamper_seq_detected
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      chain_ok_from h show enc_op prev i rs /\ record_at rs n == Found r /\
      ~(r'.rseq == r.rseq))
    (ensures not (chain_ok_from h show enc_op prev i (replace_at rs n r')))
    (decreases rs) =
  match rs, n with
  | [], _ -> ()
  | _ :: _, PZero -> ()
  | x :: t, PSucc m -> chain_tamper_seq_detected h show enc_op x.rhash (PSucc i) t m r r'

(* The three above are stated over `chain_ok_from`, which the characterisation makes the same
   statement about the walker itself. Spelled out once, at the entry point production's callers
   use, so the theorem a reader takes away is about `verifyChain`. *)
let chain_tamper_detected_verify
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (genesis: string)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      verify_chain h show enc_op genesis rs /\ record_at rs n == Found r /\
      actor_ok r.ractor /\ actor_ok r'.ractor /\
      r'.rprev == r.rprev /\ r'.rhash == r.rhash /\ not (same_content r r'))
    (ensures not (verify_chain h show enc_op genesis (replace_at rs n r'))) =
  chain_break_none_iff h show enc_op genesis PZero rs;
  chain_tamper_detected h show enc_op actor_ok inj genesis PZero rs n r r';
  chain_break_none_iff h show enc_op genesis PZero (replace_at rs n r')

(* THEOREM (Phase 197) — THE PAYLOAD SPLICE, stated positively and on the NAMED premises alone.
   Swap one record's payload content for another — a different sequence, actor or op, with the
   stored hash and prev-link left as they were — in a chain `verifyChain` accepted, and it no
   longer accepts it. No composite premise is taken: the hash's injectivity, the op codec's, the
   reading, the numeral code and the actor code are the whole of what it rests on, and the two
   splice lemmas and the parse are proved. It is `chain_tamper_detected_verify` with its premise
   discharged through `rec_injective_derived`. *)
let payload_splice_breaks_chain
  (#sym: eqtype)
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (reveal: string -> list sym)
  (comma: sym)
  (close: sym)
  (actor_ok: string -> bool)
  (hinj: hash_injective h)
  (oinj: op_codec_injective op enc_op)
  (reading: squash (symbols_faithful reveal /\ reveal "," == [comma] /\ reveal "}" == [close]))
  (numeral: squash (seq_numeral_code reveal comma show))
  (code: squash (actor_code_prefix_free reveal actor_ok))
  (genesis: string)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      verify_chain h show enc_op genesis rs /\ record_at rs n == Found r /\
      actor_ok r.ractor /\ actor_ok r'.ractor /\
      r'.rprev == r.rprev /\ r'.rhash == r.rhash /\ not (same_content r r'))
    (ensures not (verify_chain h show enc_op genesis (replace_at rs n r'))) =
  chain_tamper_detected_verify h show enc_op actor_ok
    (rec_injective_derived op h show enc_op reveal comma close actor_ok hinj oinj reading numeral code)
    genesis rs n r r'

(* ---- 6c. Tamper evidence IS the hash distinguishing — with no premise (Phase 309) ----

   `chain_tamper_detected` spends `rec_injective_on` to say a content tamper is FOUND. That premise
   is the one production's default violates: `OpStream.defaultHash` is a 32-bit FNV-1a, and
   `Conformance.hashFnAdversarialLaws` exhibits an in-budget collision on exactly this pre-image
   shape. So the theorem a reader of the default needs is not "under injectivity, found" but WHEN
   it is found, stated with nothing assumed: an op or actor tamper at record `n`, its sequence,
   prev-link and stored hash left alone, in a chain that was intact, is reported by the walker IF
   AND ONLY IF the record hash distinguishes the two pre-images under that record's predecessor —
   `h(prev_n, env_n) <> h(prev_n, env'_n)`. A hash that collides there hides the tamper, exactly
   there, and nowhere else. Whether the host's `HashFn` distinguishes the pre-images a store
   actually holds is what `Conformance.hashFnLaws`' op-tamper arm samples. *)

let rec chain_tamper_evident_iff_from
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      chain_ok_from h show enc_op prev i rs /\ record_at rs n == Found r /\
      r'.rseq == r.rseq /\ r'.rprev == r.rprev /\ r'.rhash == r.rhash)
    (ensures
      chain_ok_from h show enc_op prev i (replace_at rs n r') ==
      (rec_hash h show enc_op r.rprev r.rseq r'.ractor r'.rop =
       rec_hash h show enc_op r.rprev r.rseq r.ractor r.rop))
    (decreases rs) =
  match rs, n with
  | [], _ -> ()
  | _ :: _, PZero -> ()
  | x :: t, PSucc m -> chain_tamper_evident_iff_from h show enc_op x.rhash (PSucc i) t m r r'

(* THEOREM (Phase 309). At the entry point: `verifyChain` rejects the op-tamper exactly when the
   hash distinguishes the tampered envelope from the original under the same predecessor. *)
let chain_tamper_evident_iff_hash_distinguishes
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (rs: list (record op))
  (n: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      verify_chain h show enc_op genesis rs /\ record_at rs n == Found r /\
      r'.rseq == r.rseq /\ r'.rprev == r.rprev /\ r'.rhash == r.rhash)
    (ensures
      not (verify_chain h show enc_op genesis (replace_at rs n r')) ==
      not (h r.rprev (rec_payload show enc_op r.rseq r'.ractor r'.rop) =
           h r.rprev (rec_payload show enc_op r.rseq r.ractor r.rop))) =
  chain_break_none_iff h show enc_op genesis PZero rs;
  chain_tamper_evident_iff_from h show enc_op genesis PZero rs n r r';
  chain_break_none_iff h show enc_op genesis PZero (replace_at rs n r')

(* ======================================================================================
   7. Snapshot and bounded replay (Phase 191; F#: `OpStream.replay`, `snapshotAtOpt`, `compact`,
      `compactChainOnly`, `replayFrom`, `verifyAcrossWithOpt`).

   Sections 0-6 say nothing about STATE: the domain reducer is orthogonal to the chain, and the
   walkers never call it. Bounded replay is where the two meet — a snapshot is the folded state at
   a boundary, bound to the boundary record's hash — so this section adds the reducer as a
   parameter (`apply`, the witness's `Apply`) and nothing else. The state, the rejection and the
   state encoder stay abstract: the theorems below hold for every reducer, which is the point,
   since every consumer's cache rests on them with a different one.

   Two theorems, and each came out SHARPER than the sentence it was chartered with.

     - `replay_from_snapshot_eq`. "Replay from the snapshot is replay from the origin" is true of
       the STATE and false of the REJECTION INDEX: `replayFrom` is `replay w snap.State tail`, and
       `replay` numbers from zero, so a tail op that rejects at origin index n+j is reported by
       `replayFrom` at j. The theorem states the equality with that offset in it (`offset n`), and
       `replay_from_snapshot_state` is the offset-free corollary for the accepted case, which is
       what `Conformance.snapshotLaws` samples.
     - `compact_preserves_verify`. "The compacted stream verifies exactly when the original does"
       is true only of a stream whose discarded PREFIX verified: `compact` does not walk the chain,
       it reads `records[n-1].Hash` and trusts it. What holds with no such premise is the split —
       the original verifies exactly when its prefix verifies AND the compaction verifies across
       its boundary — and `compact_verifies_iff_original` is the chartered sentence, carrying the
       premise it needs. `compacted_tail_tamper_detected` is section 6's tamper theorem restated
       at the boundary: nothing about it needed the walk to start at genesis.

   One boundary was a finding rather than a modelling choice, and Phase 227 closed it. Phase 191's
   `snapshotAtOpt` hard-wired the boundary hash at sequence zero to `""`, where the walkers start
   from `cfg.Genesis`, and `compact_at_zero_needs_the_empty_genesis` proved that under any other
   genesis a compaction at zero of an intact non-empty stream did not verify across. Production now
   threads the config (`snapshotAtOptWith cfg`, `compactWith`, `compactChainOnlyWith`; the canonical
   entry points are the `""` instantiation, byte for byte), so `compact` here takes the genesis, the
   split theorem carries no condition on it, and the finding is restated as the positive
   `compact_at_zero_verifies_under_any_genesis`. What remains a PREMISE, and is stated where a host
   reads it, is the ordering: verify, then compact.

   Production's two entry points differ only in the snapshot's hash PAYLOAD (state-hashed or
   chain-only), so the payload is a parameter here and the two are two instantiations
   (`snap_payload`, `snap_payload_chain_only`). Neither theorem reads it.
   ====================================================================================== *)

(* F#: `Result<'State, 'Rej>`, as `StreamWitness.Apply` returns it. Spelled locally for the reason
   `found` is: the extraction carries no `result`. *)
type applied (st: Type) (rej: Type) =
  | Applied : st -> applied st rej
  | Refused : rej -> applied st rej

(* F#: `Result<'State, int * 'Rej>`, as `OpStream.replay` returns it — the rejection, and the
   index of the record whose op was refused. *)
type replayed (st: Type) (rej: Type) =
  | Replayed : st -> replayed st rej
  | Halted : pos -> rej -> replayed st rej

(* F#: `OpStream.replay`'s inner `go i st`. *)
let rec replay_go
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (i: pos)
  (s: st)
  (rs: list (record op))
  : Tot (replayed st rej) (decreases rs) =
  match rs with
  | [] -> Replayed s
  | r :: rest ->
    (match apply r.rop s with
     | Applied s' -> replay_go apply (PSucc i) s' rest
     | Refused e -> Halted i e)

(* F#: `OpStream.replay` — `go 0 state0 records`. *)
let replay
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (s0: st)
  (rs: list (record op))
  : Tot (replayed st rej) =
  replay_go apply PZero s0 rs

(* F#: `List.truncate n`. *)
let rec take (#a: Type) (n: pos) (l: list a) : Tot (list a) (decreases l) =
  match n, l with
  | PZero, _ -> []
  | PSucc _, [] -> []
  | PSucc m, x :: t -> x :: take m t

(* F#: `List.skip n`, which production reaches only under `within`. *)
let rec drop (#a: Type) (n: pos) (l: list a) : Tot (list a) (decreases l) =
  match n, l with
  | PZero, _ -> l
  | PSucc _, [] -> []
  | PSucc m, _ :: t -> drop m t

(* F#: `not (atSeq < 0 || atSeq > List.length records)`. A numeral is never negative, so the first
   disjunct is outside what the bridge can carry, as a negative stored sequence is. *)
let rec within (#a: Type) (n: pos) (l: list a) : Tot bool (decreases l) =
  match n, l with
  | PZero, _ -> true
  | PSucc _, [] -> false
  | PSucc m, _ :: t -> within m t

(* F#: `if atSeq = 0 then cfg.Genesis else (List.item (atSeq - 1) records).Hash`, as a walk
   carrying the running hash — called with the config's genesis (Phase 227; `""` under the two
   shipped configs, which is what the canonical `snapshotAtOpt` passes). *)
let rec hash_at_boundary (#op: eqtype) (prev: string) (n: pos) (rs: list (record op))
  : Tot string (decreases rs) =
  match n, rs with
  | PZero, _ -> prev
  | PSucc _, [] -> prev
  | PSucc m, r :: t -> hash_at_boundary r.rhash m t

(* F#: `Snapshot<'State>`. *)
type snapshot (st: Type) = { sseq: pos; sstate: st; sprev: string; shash: string }

(* F#: `snapPayload` — the STRICT binding, the state folded into the snapshot's hash. *)
let snap_payload
  (#st: Type)
  (show: pos -> string)
  (enc_state: st -> string)
  (n: pos)
  (s: st)
  : Tot string =
  "{\"snapshot\":true,\"seq\":" ^ show n ^ ",\"state\":" ^ enc_state s ^ "}"

(* F#: `snapPayloadChainOnly` (Phase 258) — the state is NOT in the pre-image. *)
let snap_payload_chain_only (#st: Type) (show: pos -> string) (n: pos) (_: st) : Tot string =
  "{\"snapshot\":true,\"seq\":" ^ show n ^ ",\"stateHashed\":false}"

(* F#: `Result<Snapshot<'State> * OpRecord<'Op> list, string>`, as `compact` returns it. *)
type compacted (op: eqtype) (st: Type) =
  | CompactRefused : string -> compacted op st
  | Compacted : snapshot st -> list (record op) -> compacted op st

(* F#: `OpStream.compactWith` / `compactChainOnlyWith` over `snapshotAtOptWith cfg`, clause for
   clause: the range check, the prefix replay, the boundary hash, the snapshot's own hash, and
   `List.skip` for the tail. `genesis` is `cfg.Genesis` — `compact` / `compactChainOnly` are the
   canonical config's instantiation, `genesis = ""`. `pay` is `snapPayloadWith stateEncode` —
   `snap_payload show enc` or `snap_payload_chain_only show`. The two refusal messages are
   production's, verbatim. *)
let compact
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  : Tot (compacted op st) =
  if not (within n rs)
  then CompactRefused "OpStream.snapshotAt: seq out of range"
  else
    match replay apply s0 (take n rs) with
    | Halted i _ -> CompactRefused ("OpStream.snapshotAt: prefix replay failed at " ^ show i)
    | Replayed s ->
      let prev = hash_at_boundary genesis n rs in
      Compacted ({ sseq = n; sstate = s; sprev = prev; shash = h prev (pay n s) }) (drop n rs)

(* F#: `OpStream.replayFrom` — `replay w snap.State tail`, numbering from ZERO again. *)
let replay_from
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (snap: snapshot st)
  (tail: list (record op))
  : Tot (replayed st rej) =
  replay apply snap.sstate tail

(* F#: `OpStream.verifyAcrossWithOpt` — the snapshot's own hash, then the tail walked from the
   snapshot's boundary. Production's inner `go` is `chain_ok_from` conjunct for conjunct, so the
   model reuses it rather than spelling a second walker to keep in step with the first. *)
let verify_across
  (#op: eqtype)
  (#st: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (snap: snapshot st)
  (tail: list (record op))
  : Tot bool =
  snap.shash = h snap.sprev (pay snap.sseq snap.sstate) &&
  chain_ok_from h show enc_op snap.sprev snap.sseq tail

(* ---- the index arithmetic, which is all the numerals cost ---- *)

(* `i + n`, by recursion on `n`. *)
let rec padd (i: pos) (n: pos) : Tot pos (decreases n) =
  match n with
  | PZero -> i
  | PSucc m -> PSucc (padd i m)

let rec padd_zero (n: pos) : Lemma (ensures padd PZero n == n) (decreases n) =
  match n with
  | PZero -> ()
  | PSucc m -> padd_zero m

let rec padd_succ (i: pos) (n: pos)
  : Lemma (ensures padd (PSucc i) n == PSucc (padd i n)) (decreases n) =
  match n with
  | PZero -> ()
  | PSucc m -> padd_succ i m

(* What bounded replay does to a verdict read against the ORIGIN's numbering: an accepted replay is
   unchanged, and a halt at tail index `j` is a halt at origin index `n + j`. Extracted, because
   the differential applies it to the model's `replay_from` before comparing with `replay`. *)
let offset (#st: Type) (#rej: Type) (n: pos) (r: replayed st rej) : Tot (replayed st rej) =
  match r with
  | Replayed s -> Replayed s
  | Halted j e -> Halted (padd n j) e

let offset_step (#st: Type) (#rej: Type) (k: pos) (x: replayed st rej)
  : Lemma (ensures offset (PSucc k) x == offset k (offset (PSucc PZero) x)) =
  match x with
  | Replayed _ -> ()
  | Halted j _ ->
    padd_succ k j;
    padd_succ PZero j;
    padd_zero j

(* A replay started at index `k` is the replay started at zero, renumbered. *)
let rec replay_go_offset
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (k: pos)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures replay_go apply k s rs == offset k (replay_go apply PZero s rs))
    (decreases rs) =
  match rs with
  | [] -> ()
  | r :: rest ->
    (match apply r.rop s with
     | Applied s' ->
       replay_go_offset apply (PSucc k) s' rest;
       replay_go_offset apply (PSucc PZero) s' rest;
       offset_step k (replay_go apply PZero s' rest)
     | Refused _ -> ())

(* THE SPLIT, for replay. A replay of the whole list is decided by the replay of its first `n`
   records: a halt there is the whole replay's halt — same index, same rejection — and an accepted
   prefix hands its state to a replay of the rest, numbered on from where the prefix stopped. *)
let rec replay_go_split
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (i: pos)
  (s: st)
  (rs: list (record op))
  (n: pos)
  : Lemma
    (requires within n rs)
    (ensures
      (match replay_go apply i s (take n rs) with
       | Halted j e -> replay_go apply i s rs == Halted j e
       | Replayed s' -> replay_go apply i s rs == replay_go apply (padd i n) s' (drop n rs)))
    (decreases rs) =
  match n, rs with
  | PZero, _ -> ()
  | PSucc m, r :: rest ->
    (match apply r.rop s with
     | Applied s' ->
       replay_go_split apply (PSucc i) s' rest m;
       padd_succ i m
     | Refused _ -> ())

(* THEOREM (Phase 191). For every stream, every reducer, every boundary `n` and the (snapshot,
   tail) `compact` produces at `n`: replay from the origin IS replay from the snapshot, read
   against the origin's numbering. No hypothesis on the chain, the hash or the payload — bounded
   replay is a fact about the fold, and it holds of a stream that does not even verify. *)
let replay_from_snapshot_eq
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures replay apply s0 rs == offset n (replay_from apply snap tail)) =
  replay_go_split apply PZero s0 rs n;
  padd_zero n;
  replay_go_offset apply n snap.sstate tail

(* COROLLARY — the accepted case, with no offset in it: the state `replayFrom` reaches is the
   state `replay` reaches. This is the sentence `Conformance.snapshotLaws` samples. *)
let replay_from_snapshot_state
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (s: st)
  : Lemma
    (requires
      compact h show pay apply genesis s0 rs n == Compacted snap tail /\
      replay_from apply snap tail == Replayed s)
    (ensures replay apply s0 rs == Replayed s) =
  replay_from_snapshot_eq h show pay apply genesis s0 rs n snap tail

(* THEOREM. `compact` refuses an in-range boundary exactly when the ORIGIN's replay halts inside
   the prefix — and the origin halts at the same index with the same rejection. So a refused
   compaction loses nothing: the stream it refused does not replay either. *)
let compact_refusal_is_the_origins
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  : Lemma
    (requires within n rs)
    (ensures
      (match replay apply s0 (take n rs) with
       | Halted j e ->
         replay apply s0 rs == Halted j e /\ CompactRefused? (compact h show pay apply genesis s0 rs n)
       | Replayed _ -> Compacted? (compact h show pay apply genesis s0 rs n))) =
  replay_go_split apply PZero s0 rs n

(* ---- the boundary, and the walker across it ---- *)

(* THE SPLIT, for the walker: a chain is sound exactly when its first `n` records are and the rest
   is sound walked on from the boundary record's hash at index `i + n`. *)
let rec chain_ok_split
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (n: pos)
  : Lemma
    (requires within n rs)
    (ensures
      chain_ok_from h show enc_op prev i rs ==
      (chain_ok_from h show enc_op prev i (take n rs) &&
       chain_ok_from h show enc_op (hash_at_boundary prev n rs) (padd i n) (drop n rs)))
    (decreases rs) =
  match n, rs with
  | PZero, _ -> ()
  | PSucc m, r :: rest ->
    chain_ok_split h show enc_op r.rhash (PSucc i) rest m;
    padd_succ i m

(* Past sequence zero the boundary hash is a stored one, so what the walk was seeded with —
   the canonical `""`, or a config's genesis — does not reach it: the canonical `compact` and
   `compactWith cfg` agree at every boundary past zero, whatever `cfg.Genesis` is. *)
let boundary_ignores_the_seed
  (#op: eqtype)
  (p: string)
  (q: string)
  (n: pos)
  (rs: list (record op))
  : Lemma
    (requires within n rs /\ PSucc? n)
    (ensures hash_at_boundary p n rs == hash_at_boundary q n rs) =
  ()

(* THEOREM (Phase 191). The original verifies exactly when its discarded prefix verifies AND the
   compaction verifies across its boundary. Nothing is assumed of the hash: this is the walker's
   own arithmetic. Since Phase 227 the compaction is seeded with the SAME genesis the walker is,
   so no condition on the genesis remains — see the section header. *)
let compact_preserves_verify
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires
      compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures
      verify_chain h show enc_op genesis rs ==
      (verify_chain h show enc_op genesis (take n rs) &&
       verify_across h show enc_op pay snap tail)) =
  chain_break_none_iff h show enc_op genesis PZero rs;
  chain_break_none_iff h show enc_op genesis PZero (take n rs);
  chain_ok_split h show enc_op genesis PZero rs n;
  padd_zero n

(* COROLLARY — the chartered sentence, with the premise it needs: over a prefix that verified, the
   compacted stream verifies exactly when the original does. Without the premise it is false, and
   it is false in the direction that matters: `compact` reads the boundary hash and trusts it, so
   a compaction of a stream whose PREFIX was tampered verifies across, and once the prefix is
   discarded nothing can find the tamper again. Verify, then compact. *)
let compact_verifies_iff_original
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires
      compact h show pay apply genesis s0 rs n == Compacted snap tail /\
      verify_chain h show enc_op genesis (take n rs))
    (ensures
      verify_across h show enc_op pay snap tail == verify_chain h show enc_op genesis rs) =
  compact_preserves_verify h show enc_op pay apply genesis s0 rs n snap tail

(* THEOREM (Phase 227) — the boundary Phase 191 found open, closed. A compaction at sequence zero
   carries the configured genesis as its boundary hash, so the compaction at zero of a stream that
   verifies from that genesis verifies across, under EVERY genesis. Phase 191 proved the negative
   (`compact_at_zero_needs_the_empty_genesis`: under a non-empty genesis it did NOT verify, because
   the snapshot said `""`); this is its positive restatement, and needs no premise but the
   stream's own verification. It is `compact_preserves_verify` at `n = PZero`, where the discarded
   prefix is empty and verifies trivially. *)
let compact_at_zero_verifies_under_any_genesis
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires
      compact h show pay apply genesis s0 rs PZero == Compacted snap tail /\
      verify_chain h show enc_op genesis rs)
    (ensures verify_across h show enc_op pay snap tail) =
  compact_preserves_verify h show enc_op pay apply genesis s0 rs PZero snap tail;
  chain_break_none_iff h show enc_op genesis PZero ([] <: list (record op))

(* COROLLARY — section 6's tamper theorem, at the boundary. A compacted stream that verified
   across, with one TAIL record's content changed and its addressing left alone, no longer does.
   `chain_tamper_detected` never needed the walk to start at genesis, so this is an appeal to it
   and nothing more; it spends the same premise, for the same arm. *)
let compacted_tail_tamper_detected
  (#op: eqtype)
  (#st: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (snap: snapshot st)
  (tail: list (record op))
  (k: pos)
  (r: record op)
  (r': record op)
  : Lemma
    (requires
      verify_across h show enc_op pay snap tail /\ record_at tail k == Found r /\
      actor_ok r.ractor /\ actor_ok r'.ractor /\
      r'.rprev == r.rprev /\ r'.rhash == r.rhash /\ not (same_content r r'))
    (ensures not (verify_across h show enc_op pay snap (replace_at tail k r'))) =
  chain_tamper_detected h show enc_op actor_ok inj snap.sprev snap.sseq tail k r r'

(* ---- 7b. The compacted stream lives on (Phase 301; F#: `Compacted`, `OpStream.Compacted`) ----

   Until Phase 301 compaction was TERMINAL. `append` numbers a record from the length of the list
   it is handed and links it to that list's last hash, falling back to the genesis — exactly right
   for a stream that starts at its genesis, and wrong for a tail, which starts at the snapshot's
   boundary. So the record appended onto a compacted tail carried the wrong sequence (onto an empty
   tail, sequence zero linked to the genesis), and no verifier accepted the result. `Compacted`'s
   members read the BOUNDARY instead: the next sequence is `sseq + plen tail`, the link of an empty
   tail is `sprev`. This section proves that reading right, three ways:

     - `append_after_compact` — the compaction of the appended full stream IS the appended
       compaction, snapshot and tail alike, so the record `appendTo` mints is the record `append`
       mints; and the appended original verifies exactly when its discarded prefix does and the
       appended compaction verifies across (with the prefix verified, the shard's iff).
     - `compact_compose` — compacting again `k` records past a boundary `n` is compacting the full
       stream at `n + k`, refusals included, provided the tail starts at its boundary (the seam
       `compactFrom` checks, as `Snapshots.replayFrom` does).
     - `key_index_rebuild_parity` — the key index of the discarded prefix, continued over the tail,
       is the key index of the whole stream: the first-wins fold splits at any boundary.

   Production counts `compactFrom`'s boundary in the ORIGIN's numbering (`atSeq`); the model takes
   the offset `k = atSeq - sseq`, which is what the theorem composes. *)

(* F#: `List.length`, as a numeral. *)
let rec plen (#a: Type) (l: list a) : Tot pos (decreases l) =
  match l with
  | [] -> PZero
  | _ :: t -> PSucc (plen t)

(* F#: `l @ [x]`. Extracted: the differential runs `append_full` and `append_to`. *)
let rec snoc (#a: Type) (l: list a) (x: a) : Tot (list a) (decreases l) =
  match l with
  | [] -> [x]
  | h :: t -> h :: snoc t x

(* F#: the stream's head under a seed — the last record's hash, or the seed itself (`headWith`'s
   genesis fallback, `Compacted.head`'s boundary fallback). *)
let rec last_hash (#op: eqtype) (prev: string) (rs: list (record op)) : Tot string (decreases rs) =
  match rs with
  | [] -> prev
  | r :: t -> last_hash r.rhash t

(* F#: `OpStream.append` — the record at sequence `List.length records`, linked to the head. *)
let append_full
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (rs: list (record op))
  (a: string)
  (o: op)
  : Tot (list (record op)) =
  snoc rs (append_rec h show enc_op (last_hash genesis rs) (plen rs) a o)

(* F#: `Compacted.appendTo` — the record at `Snapshot.Seq + List.length Tail`, linked to the
   tail's last hash or, on an empty tail, to the snapshot's boundary hash. *)
let append_to
  (#op: eqtype)
  (#st: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (snap: snapshot st)
  (tail: list (record op))
  (a: string)
  (o: op)
  : Tot (list (record op)) =
  snoc tail (append_rec h show enc_op (last_hash snap.sprev tail) (padd snap.sseq (plen tail)) a o)

(* F#: the seam `compactFrom` checks before it replays — the tail's first record sits at the
   snapshot's boundary (an empty tail trivially does). *)
let starts_at (#op: eqtype) (n: pos) (tail: list (record op)) : Tot bool =
  match tail with
  | [] -> true
  | r :: _ -> r.rseq = n

(* F#: `Compacted.compactFrom`, clause for clause: the seam, the range, the replay of the
   cut records from the snapshot's state NUMBERED FROM ITS BOUNDARY (so a refusal names the origin
   index, as `compact`'s does), the boundary hash, the snapshot sealed in the same payload, and the
   rest of the tail. The refusal strings render production's typed faults the way `compact`'s do. *)
let compact_from
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (snap: snapshot st)
  (tail: list (record op))
  (k: pos)
  : Tot (compacted op st) =
  if not (starts_at snap.sseq tail)
  then CompactRefused "OpStream.snapshot: the tail does not start at the snapshot's boundary"
  else if not (within k tail)
  then CompactRefused "OpStream.snapshotAt: seq out of range"
  else
    match replay_go apply snap.sseq snap.sstate (take k tail) with
    | Halted i _ -> CompactRefused ("OpStream.snapshotAt: prefix replay failed at " ^ show i)
    | Replayed s ->
      let prev = hash_at_boundary snap.sprev k tail in
      let n' = padd snap.sseq k in
      Compacted ({ sseq = n'; sstate = s; sprev = prev; shash = h prev (pay n' s) }) (drop k tail)

(* ---- the list arithmetic the three theorems spend ---- *)

let rec within_snoc (#a: Type) (n: pos) (l: list a) (x: a)
  : Lemma (requires within n l) (ensures within n (snoc l x)) (decreases l) =
  match n, l with
  | PZero, _ -> ()
  | PSucc m, _ :: t -> within_snoc m t x

let rec take_snoc (#a: Type) (n: pos) (l: list a) (x: a)
  : Lemma (requires within n l) (ensures take n (snoc l x) == take n l) (decreases l) =
  match n, l with
  | PZero, _ -> ()
  | PSucc m, _ :: t -> take_snoc m t x

let rec drop_snoc (#a: Type) (n: pos) (l: list a) (x: a)
  : Lemma (requires within n l) (ensures drop n (snoc l x) == snoc (drop n l) x) (decreases l) =
  match n, l with
  | PZero, _ -> ()
  | PSucc m, _ :: t -> drop_snoc m t x

let rec boundary_snoc (#op: eqtype) (p: string) (n: pos) (l: list (record op)) (x: record op)
  : Lemma (requires within n l) (ensures hash_at_boundary p n (snoc l x) == hash_at_boundary p n l)
    (decreases l) =
  match n, l with
  | PZero, _ -> ()
  | PSucc m, r :: t -> boundary_snoc r.rhash m t x

(* The tail's length counted on from the boundary is the stream's length. *)
let rec plen_split (#a: Type) (n: pos) (l: list a)
  : Lemma (requires within n l) (ensures padd n (plen (drop n l)) == plen l) (decreases l) =
  match n, l with
  | PZero, _ -> padd_zero (plen l)
  | PSucc m, _ :: t ->
    plen_split m t;
    padd_succ m (plen (drop m t))

(* The tail's head seeded at the boundary hash is the stream's head. *)
let rec last_hash_split (#op: eqtype) (p: string) (n: pos) (l: list (record op))
  : Lemma (requires within n l) (ensures last_hash (hash_at_boundary p n l) (drop n l) == last_hash p l)
    (decreases l) =
  match n, l with
  | PZero, _ -> ()
  | PSucc m, r :: t -> last_hash_split r.rhash m t

let rec within_compose (#a: Type) (n: pos) (k: pos) (l: list a)
  : Lemma (requires within n l) (ensures within k (drop n l) == within (padd n k) l) (decreases l) =
  match n, l with
  | PZero, _ -> padd_zero k
  | PSucc m, _ :: t ->
    within_compose m k t;
    padd_succ m k

let rec drop_compose (#a: Type) (n: pos) (k: pos) (l: list a)
  : Lemma (requires within n l) (ensures drop k (drop n l) == drop (padd n k) l) (decreases l) =
  match n, l with
  | PZero, _ -> padd_zero k
  | PSucc m, _ :: t ->
    drop_compose m k t;
    padd_succ m k

let rec boundary_compose (#op: eqtype) (p: string) (n: pos) (k: pos) (l: list (record op))
  : Lemma (requires within n l)
    (ensures hash_at_boundary (hash_at_boundary p n l) k (drop n l) == hash_at_boundary p (padd n k) l)
    (decreases l) =
  match n, l with
  | PZero, _ -> padd_zero k
  | PSucc m, r :: t ->
    boundary_compose r.rhash m k t;
    padd_succ m k

(* THE SPLIT, for a replay of the first `n + k` records: an accepted replay of the first `n` hands
   its state to a replay of the next `k`, numbered on from `i + n`. *)
let rec replay_take_compose
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (i: pos)
  (s: st)
  (rs: list (record op))
  (n: pos)
  (k: pos)
  : Lemma
    (requires within n rs)
    (ensures
      (match replay_go apply i s (take n rs) with
       | Halted j e -> True
       | Replayed s' ->
         replay_go apply i s (take (padd n k) rs) == replay_go apply (padd i n) s' (take k (drop n rs))))
    (decreases rs) =
  match n, rs with
  | PZero, _ -> padd_zero k; padd_zero i
  | PSucc m, r :: rest ->
    padd_succ m k;
    padd_succ i m;
    (match apply r.rop s with
     | Applied s' -> replay_take_compose apply (PSucc i) s' rest m k
     | Refused _ -> ())

(* A replay of the first `n + k` records halts inside the first `n` exactly where the replay of the
   first `n` does — so a compaction that succeeded at `n` hands `n + k` an accepted prefix. *)
let rec replay_take_prefix_halts
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (apply: op -> st -> applied st rej)
  (i: pos)
  (s: st)
  (rs: list (record op))
  (n: pos)
  (k: pos)
  : Lemma
    (requires within n rs)
    (ensures
      (match replay_go apply i s (take n rs) with
       | Halted j e -> replay_go apply i s (take (padd n k) rs) == Halted j e
       | Replayed _ -> True))
    (decreases rs) =
  match n, rs with
  | PZero, _ -> ()
  | PSucc m, r :: rest ->
    padd_succ m k;
    (match apply r.rop s with
     | Applied s' -> replay_take_prefix_halts apply (PSucc i) s' rest m k
     | Refused _ -> ())

(* THEOREM (Phase 301). The compaction of the appended stream is the appended compaction — snapshot
   and tail alike — so `appendTo` onto `compact rs n` mints exactly the record `append` mints onto
   `rs`, at the origin's sequence and linked to the origin's head, whatever the boundary (an empty
   tail included). And, by `compact_preserves_verify` on the appended stream, the appended original
   verifies exactly when its discarded prefix verifies and the appended compaction verifies across.
   No hypothesis on the hash, the payload or the reducer. *)
let append_after_compact
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (a: string)
  (o: op)
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures
      compact h show pay apply genesis s0 (append_full h show enc_op genesis rs a o) n ==
      Compacted snap (append_to h show enc_op snap tail a o) /\
      verify_chain h show enc_op genesis (append_full h show enc_op genesis rs a o) ==
      (verify_chain h show enc_op genesis (take n rs) &&
       verify_across h show enc_op pay snap (append_to h show enc_op snap tail a o))) =
  let r = append_rec h show enc_op (last_hash genesis rs) (plen rs) a o in
  within_snoc n rs r;
  take_snoc n rs r;
  drop_snoc n rs r;
  boundary_snoc genesis n rs r;
  plen_split n rs;
  last_hash_split genesis n rs;
  let rs' = append_full h show enc_op genesis rs a o in
  assert (compact h show pay apply genesis s0 rs' n == Compacted snap (append_to h show enc_op snap tail a o));
  compact_preserves_verify h show enc_op pay apply genesis s0 rs' n snap
    (append_to h show enc_op snap tail a o)

(* COROLLARY — the sentence the phase was chartered with: over a prefix that verified, the appended
   original verifies exactly when the appended compaction verifies across. Verify, then compact,
   then keep writing. *)
let append_after_compact_verifies_iff
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (a: string)
  (o: op)
  : Lemma
    (requires
      compact h show pay apply genesis s0 rs n == Compacted snap tail /\
      verify_chain h show enc_op genesis (take n rs))
    (ensures
      verify_chain h show enc_op genesis (append_full h show enc_op genesis rs a o) ==
      verify_across h show enc_op pay snap (append_to h show enc_op snap tail a o)) =
  append_after_compact h show enc_op pay apply genesis s0 rs n snap tail a o

(* THEOREM (Phase 301). Re-compacting `k` records past a compaction at `n` is compacting the full
   stream at `n + k` — the same snapshot (sequence, state, boundary hash, seal) and the same tail,
   or the same refusal with the same message — for every stream, reducer, hash and payload, given
   only that the tail starts at its boundary. *)
let compact_compose
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (k: pos)
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail /\ starts_at n tail)
    (ensures compact_from h show pay apply snap tail k == compact h show pay apply genesis s0 rs (padd n k)) =
  within_compose n k rs;
  if within k tail
  then (
    replay_take_compose apply PZero s0 rs n k;
    replay_take_prefix_halts apply PZero s0 rs n k;
    padd_zero n;
    boundary_compose genesis n k rs;
    drop_compose n k rs)
  else ()

(* ---- the key index across a compaction (F#: `KeyIndex`, `Compacted.Keys`, `Compacted.keyIndex`) ---- *)

(* F#: `EntryRef` under its key. *)
type kentry = { kkey: string; kseq: pos; khash: string }

let rec kmem (k: string) (idx: list kentry) : Tot bool (decreases idx) =
  match idx with
  | [] -> false
  | e :: t -> e.kkey = k || kmem k t

(* F#: `KeyIndex.add` — FIRST-WINS: a key already indexed keeps its entry. *)
let kadd (idx: list kentry) (k: string) (seq: pos) (hash: string) : Tot (list kentry) =
  if kmem k idx then idx else snoc idx ({ kkey = k; kseq = seq; khash = hash })

(* F#: `Compacted.keyIndex`'s fold — `KeyIndex.ofStream` continued from an index, an op `key_of`
   answers `Missing` for carrying no key. *)
let rec index_onto (#op: eqtype) (key_of: op -> found string) (idx: list kentry) (rs: list (record op))
  : Tot (list kentry) (decreases rs) =
  match rs with
  | [] -> idx
  | r :: t ->
    let idx' = (match key_of r.rop with
                | Found k -> kadd idx k r.rseq r.rhash
                | Missing -> idx) in
    index_onto key_of idx' t

(* THEOREM (Phase 301). The first-wins fold splits at ANY boundary: the index of the first `n`
   records, continued over the rest, is the index of the whole stream. So `Keys` (the discarded
   prefix's) plus the tail's is `KeyIndex.ofStream` of the uncompacted stream — and a retry of a
   pre-compaction key is the `Duplicate` it was before the compaction. *)
let rec key_index_rebuild_parity
  (#op: eqtype)
  (key_of: op -> found string)
  (idx: list kentry)
  (rs: list (record op))
  (n: pos)
  : Lemma
    (requires within n rs)
    (ensures index_onto key_of (index_onto key_of idx (take n rs)) (drop n rs) == index_onto key_of idx rs)
    (decreases rs) =
  match n, rs with
  | PZero, _ -> ()
  | PSucc m, r :: t ->
    let idx' = (match key_of r.rop with
                | Found k -> kadd idx k r.rseq r.rhash
                | Missing -> idx) in
    key_index_rebuild_parity key_of idx' t m

(* COROLLARY — at the compaction `compact` produced. *)
let key_index_compact_parity
  (#op: eqtype)
  (#st: Type)
  (#rej: Type)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (key_of: op -> found string)
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures index_onto key_of (index_onto key_of [] (take n rs)) tail == index_onto key_of [] rs) =
  key_index_rebuild_parity key_of [] rs n

(* ---- 7c. The capture journal (Phase 301; F#: `EffectCapture`, `captureEffect`, `firstCaptureBreak`,
   `verifyCaptures`, `replayEffectStrict`) ----

   Section 6 at the CAPTURE payload. A capture is chained exactly as a record is — `Hash` is the hash
   of its predecessor's `Hash` and its own pre-image, walked by the one walker production shares — so
   what section 6 proves of records has a capture instance, and until this phase it was only TESTED
   (`Conformance.captureReplayLaws`). The pre-image is `{"capture":true,"seq":…,"eff":…,"det":…,
   "value":…}`, with the effect identity and the label JSON-quoted (`esc` is production's escaper,
   which the model does not own, as it does not own the hash) and the value embedded raw.

   Four results: an intact journal verifies (`intact_captures_verify`); STRICT replay of a recorded
   session answers every value it recorded and consumes the journal (`replay_record` — `replay
   (record s) = s` for a complete journal, the sentence the phase was chartered with); a journal
   missing the last capture is refused as exhausted rather than answered live
   (`truncated_journal_exhausted`); and a capture whose value was changed no longer verifies, given
   that the hash determines the value (`capture_value_tamper_detected`, the premise stated bundled
   — section 6b's decomposition of the record envelope has not been repeated for this one). *)

(* F#: `EffectCapture`. *)
type capture = { pseq: pos; peff: string; pdet: string; pval: string; pprev: string; phash: string }

(* F#: `capturePayload`. *)
let cap_payload (show: pos -> string) (esc: string -> string) (s: pos) (e: string) (d: string) (v: string)
  : Tot string =
  "{\"capture\":true,\"seq\":" ^ show s ^ ",\"eff\":" ^ esc e ^ ",\"det\":" ^ esc d ^ ",\"value\":" ^ v ^ "}"

(* F#: `firstCaptureBreakWith`, through the one walker: sequence, then prev-link, then the capture's
   own recomputed hash. The reason strings are `ChainBreakReason.toString`'s — one rendering for the
   digest failure whichever walker found it. *)
let rec first_capture_break_from
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (cs: list capture)
  : Tot (found cbreak) (decreases cs) =
  match cs with
  | [] -> Missing
  | c :: rest ->
    if not (c.pseq = i)
    then Found ({ cindex = i; creason = "sequence-number mismatch"; cexpected = show i; cgot = show c.pseq })
    else if not (c.pprev = prev)
    then Found ({ cindex = i; creason = "prev-hash link broken"; cexpected = prev; cgot = c.pprev })
    else
      let expected = h prev (cap_payload show esc c.pseq c.peff c.pdet c.pval) in
      if not (c.phash = expected)
      then
        Found
          ({ cindex = i; creason = "hash mismatch (tampered op/actor/seq)"; cexpected = expected; cgot = c.phash })
      else first_capture_break_from h show esc c.phash (PSucc i) rest

(* F#: `verifyCaptures` (genesis `""`) / its `cfg.Genesis` form. *)
let verify_captures
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (cs: list capture)
  : Tot bool =
  match first_capture_break_from h show esc genesis PZero cs with
  | Missing -> true
  | Found _ -> false

(* One effect evaluation of a session: its identity, its determinism label, and the realised value
   as the domain codec encodes it. *)
type creq = { qeff: string; qdet: string; qval: string }

(* F#: `captureEffectWith` folded over a session from an empty journal — a `deterministic` effect
   journals nothing, any other appends the capture at the journal's length, linked to its head. *)
let rec record_session
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (qs: list creq)
  : Tot (list capture) (decreases qs) =
  match qs with
  | [] -> []
  | q :: t ->
    if q.qdet = "deterministic"
    then record_session h show esc prev i t
    else
      let c =
        { pseq = i; peff = q.qeff; pdet = q.qdet; pval = q.qval; pprev = prev;
          phash = h prev (cap_payload show esc i q.qeff q.qdet q.qval) }
      in
      c :: record_session h show esc c.phash (PSucc i) t

(* F#: `CaptureReplayFault`. *)
type rfault =
  | RExhausted : string -> rfault
  | RIdentity : string -> string -> rfault
  | RLabel : string -> string -> rfault
  | RNotCanonical : string -> rfault

type rstep =
  | RValue : string -> list capture -> rstep
  | RFault : rfault -> rstep

(* F#: `replayEffectStrict`, clause for clause, before the domain decode: the label's canonical
   form (`canonical` is `isDeterminismLabel`, a parameter as the hash is), the `deterministic`
   pass-through (the live value, nothing consumed), then the journal ONLY. *)
let replay_strict (canonical: string -> bool) (q: creq) (cs: list capture) : Tot rstep =
  if not (canonical q.qdet)
  then RFault (RNotCanonical q.qdet)
  else if q.qdet = "deterministic"
  then RValue q.qval cs
  else
    match cs with
    | [] -> RFault (RExhausted q.qeff)
    | c :: rest ->
      if not (c.peff = q.qeff)
      then RFault (RIdentity q.qeff c.peff)
      else if not (c.pdet = q.qdet) then RFault (RLabel q.qdet c.pdet) else RValue c.pval rest

type rsession =
  | RDone : list string -> list capture -> rsession
  | RStopped : rfault -> rsession

(* A driver folding `replay_strict` over a session, threading the journal. *)
let rec replay_session (canonical: string -> bool) (qs: list creq) (cs: list capture)
  : Tot rsession (decreases qs) =
  match qs with
  | [] -> RDone [] cs
  | q :: t ->
    match replay_strict canonical q cs with
    | RFault f -> RStopped f
    | RValue v rest ->
      match replay_session canonical t rest with
      | RDone vs r -> RDone (v :: vs) r
      | RStopped f -> RStopped f

let rec values_of (qs: list creq) : Tot (list string) (decreases qs) =
  match qs with
  | [] -> []
  | q :: t -> q.qval :: values_of t

let rec labels_ok (canonical: string -> bool) (qs: list creq) : Tot bool (decreases qs) =
  match qs with
  | [] -> true
  | q :: t -> canonical q.qdet && labels_ok canonical t

let rec intact_captures_from
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (qs: list creq)
  : Lemma (ensures first_capture_break_from h show esc prev i (record_session h show esc prev i qs) == Missing)
    (decreases qs) =
  match qs with
  | [] -> ()
  | q :: t ->
    if q.qdet = "deterministic"
    then intact_captures_from h show esc prev i t
    else intact_captures_from h show esc (h prev (cap_payload show esc i q.qeff q.qdet q.qval)) (PSucc i) t

(* THEOREM (Phase 301). A journal recorded from its genesis verifies. *)
let intact_captures_verify
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (qs: list creq)
  : Lemma (ensures verify_captures h show esc genesis (record_session h show esc genesis PZero qs)) =
  intact_captures_from h show esc genesis PZero qs

(* THEOREM (Phase 301) — `replay (record s) = s`. Strict replay of a recorded session over its own
   complete journal answers every value the session realised, in order, and leaves nothing in the
   journal: a non-deterministic effect from its capture, a deterministic one from the live source,
   which is reproducible by definition. The domain decode is production's last step and is a
   round trip the codec owns; what is proved is that it is handed the recorded encoding. *)
let rec replay_record
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (canonical: string -> bool)
  (prev: string)
  (i: pos)
  (qs: list creq)
  : Lemma
    (requires labels_ok canonical qs)
    (ensures replay_session canonical qs (record_session h show esc prev i qs) == RDone (values_of qs) [])
    (decreases qs) =
  match qs with
  | [] -> ()
  | q :: t ->
    if q.qdet = "deterministic"
    then replay_record h show esc canonical prev i t
    else replay_record h show esc canonical (h prev (cap_payload show esc i q.qeff q.qdet q.qval)) (PSucc i) t

(* THEOREM (Phase 301). Replayed against a journal that lacks the capture of its LAST
   non-deterministic effect — the tail truncation the lenient `replayEffect` answers live — the
   session stops exhausted, naming that effect. Strict replay never substitutes the live source. *)
let rec truncated_journal_exhausted
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (canonical: string -> bool)
  (prev: string)
  (i: pos)
  (qs: list creq)
  (q: creq)
  : Lemma
    (requires labels_ok canonical (snoc qs q) /\ not (q.qdet = "deterministic"))
    (ensures
      replay_session canonical (snoc qs q) (record_session h show esc prev i qs) == RStopped (RExhausted q.qeff))
    (decreases qs) =
  match qs with
  | [] -> ()
  | q0 :: t ->
    if q0.qdet = "deterministic"
    then truncated_journal_exhausted h show esc canonical prev i t q
    else
      truncated_journal_exhausted h show esc canonical (h prev (cap_payload show esc i q0.qeff q0.qdet q0.qval))
        (PSucc i) t q

(* The premise the tamper theorem spends, BUNDLED: at one predecessor, sequence, identity and label,
   the hash determines the value. Section 6b decomposed the record envelope's premise into the
   hash's and the codecs'; the capture envelope's has not been decomposed. *)
[@@ noextract_to "FSharp"]
let cap_value_injective (h: string -> string -> string) (show: pos -> string) (esc: string -> string)
  : Type =
  p: string -> s: pos -> e: string -> d: string -> v: string -> v': string ->
  Lemma (requires h p (cap_payload show esc s e d v) == h p (cap_payload show esc s e d v'))
    (ensures v == v')

let rec replace_value (cs: list capture) (n: pos) (v': string) : Tot (list capture) (decreases cs) =
  match cs, n with
  | [], _ -> []
  | c :: t, PZero -> { c with pval = v' } :: t
  | c :: t, PSucc m -> c :: replace_value t m v'

let rec capture_value_at (cs: list capture) (n: pos) : Tot (found string) (decreases cs) =
  match cs, n with
  | [], _ -> Missing
  | c :: _, PZero -> Found c.pval
  | _ :: t, PSucc m -> capture_value_at t m

let rec capture_tamper_from
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (inj: cap_value_injective h show esc)
  (prev: string)
  (i: pos)
  (cs: list capture)
  (n: pos)
  (v: string)
  (v': string)
  : Lemma
    (requires
      first_capture_break_from h show esc prev i cs == Missing /\ capture_value_at cs n == Found v /\
      not (v = v'))
    (ensures Found? (first_capture_break_from h show esc prev i (replace_value cs n v')))
    (decreases cs) =
  match cs, n with
  | c :: t, PZero ->
    if c.phash = h prev (cap_payload show esc c.pseq c.peff c.pdet v')
    then inj prev c.pseq c.peff c.pdet c.pval v'
    else ()
  | c :: t, PSucc m -> capture_tamper_from h show esc inj c.phash (PSucc i) t m v v'

(* THEOREM (Phase 301). A capture whose value was changed — its sequence, identity, label and links
   left alone — no longer verifies, given `cap_value_injective`. *)
let capture_value_tamper_detected
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (inj: cap_value_injective h show esc)
  (genesis: string)
  (cs: list capture)
  (n: pos)
  (v: string)
  (v': string)
  : Lemma
    (requires verify_captures h show esc genesis cs /\ capture_value_at cs n == Found v /\ not (v = v'))
    (ensures not (verify_captures h show esc genesis (replace_value cs n v'))) =
  capture_tamper_from h show esc inj genesis PZero cs n v v'
(* ---- 7d. The KEYED capture journal (Phase 318; F#: `KeyedCapture`, `CapturePhase`,
   `beginEffectKeyed` / `settleEffectKeyed` / `captureEffectKeyed`, `firstKeyedCaptureBreak`,
   `replayEffectKeyed`) ----

   Section 6 at the KEYED capture payload. A keyed record is chained exactly as a positional
   capture is — `Hash` is the hash of its predecessor's `Hash` and its own pre-image, walked by the
   one walker — so the intact-journal theorem has a keyed instance, proved here as 7c proves the
   positional one. The pre-image is `{"capture":"keyed","seq":…,"key":…,"occ":…,"det":…,
   "phase":…,"value":…}`; `esc` and the hash are production's and parameters, as in 7c.

   A session is a list of INVOCATIONS, each journalled as an `attempted` record and — when its
   body answered — a `completed` or `refused` record straight after it; one whose body never
   answered stays an open attempt. The occurrence is the number of earlier attempts under the
   same key. Replay finds an invocation by KEY and occurrence, never by position.

   The key finds an attempt and does not decide whose it is: a key ends in a 32-bit hash, so two
   invocations can share one (Phase 825). An attempt therefore carries its invocation's identity as
   its value, and replay compares it.

   Seven results: a journal recorded from its genesis verifies (`intact_keyed_verify`); a key the
   journal holds no record of is refused `NoCapture` and never answered (`missing_key_no_capture`);
   replay under a key is blind to every record of OTHER keys in front of it
   (`replay_skips_other_keys` — what "keyed, not positional" means as an equation); and the first
   invocation of a session whose key no later invocation reuses is answered exactly what it
   settled to — its value, its refusal, or nothing for an open attempt (`replay_answers_head`); a
   recorded invocation is never answered to another that shares its key (`replay_refuses_another`),
   and over any journal an answer comes from an attempt with the identity asked for or with none
   (`replay_answers_its_own`); and an attempt with none replays by its key alone
   (`unbound_replays_by_key`).
   What is NOT proved here and is sampled by `Conformance.keyedCaptureLaws` instead: that EVERY
   invocation of a session is answered, in any order across keys — the composition of the third and fourth
   through a decomposition of the recorded journal that this section does not state. *)

[@@ noextract_to "FSharp"]
type kphase =
  | KAttempted : kphase
  | KCompleted : kphase
  | KRefused : kphase

(* F#: `KeyedCapture`. *)
[@@ noextract_to "FSharp"]
type kcap = { kseq: pos; kkey: string; kocc: pos; kdet: string; kphase: kphase; kval: string; kprev: string;
              khash: string }

[@@ noextract_to "FSharp"]
let kphase_tag (p: kphase) : Tot string =
  match p with
  | KAttempted -> "attempted"
  | KCompleted -> "completed"
  | KRefused -> "refused"

(* F#: `keyedPayload`. *)
[@@ noextract_to "FSharp"]
let kcap_payload (show: pos -> string) (esc: string -> string) (s: pos) (k: string) (o: pos) (d: string)
  (p: kphase) (v: string)
  : Tot string =
  "{\"capture\":\"keyed\",\"seq\":" ^ show s ^ ",\"key\":" ^ esc k ^ ",\"occ\":" ^ show o ^ ",\"det\":" ^ esc d
  ^ ",\"phase\":" ^ esc (kphase_tag p) ^ ",\"value\":" ^ v ^ "}"

(* F#: `firstKeyedCaptureBreakWith`, through the one walker. *)
[@@ noextract_to "FSharp"]
let rec first_kcap_break_from
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (cs: list kcap)
  : Tot (found cbreak) (decreases cs) =
  match cs with
  | [] -> Missing
  | c :: rest ->
    if not (c.kseq = i)
    then Found ({ cindex = i; creason = "sequence-number mismatch"; cexpected = show i; cgot = show c.kseq })
    else if not (c.kprev = prev)
    then Found ({ cindex = i; creason = "prev-hash link broken"; cexpected = prev; cgot = c.kprev })
    else
      let expected = h prev (kcap_payload show esc c.kseq c.kkey c.kocc c.kdet c.kphase c.kval) in
      if not (c.khash = expected)
      then
        Found
          ({ cindex = i; creason = "hash mismatch (tampered op/actor/seq)"; cexpected = expected; cgot = c.khash })
      else first_kcap_break_from h show esc c.khash (PSucc i) rest

[@@ noextract_to "FSharp"]
let verify_kcaps
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (cs: list kcap)
  : Tot bool =
  match first_kcap_break_from h show esc genesis PZero cs with
  | Missing -> true
  | Found _ -> false

(* One invocation of a session: its key, its label, the identity its attempt carries as its value
   (Phase 825), what its body settled to (`KAttempted` for a body that never answered) and the
   settled value's encoding. The identity is the raw JSON the attempt holds: production's is the
   SHA-256 of the invocation's pre-image as a JSON string, and the model takes it as given.
   `unbound` is the value of an attempt that carries none, which every journal written before Phase
   825 holds throughout. *)
[@@ noextract_to "FSharp"]
type kreq = { rkey: string; rdet: string; rinv: string; rphase: kphase; rval: string }

(* F#: `KeyedCapture.Unbound`. *)
[@@ noextract_to "FSharp"]
let unbound: string = "null"

(* The occurrence an attempt is journalled under: the earlier attempts under its key. *)
[@@ noextract_to "FSharp"]
let rec occ_in (k: string) (seen: list string) : Tot pos (decreases seen) =
  match seen with
  | [] -> PZero
  | x :: t -> if x = k then PSucc (occ_in k t) else occ_in k t

(* F#: `captureEffectKeyedWith` folded over a session: the attempt, then — when the body answered —
   its settlement, each linked to the record before it. *)
[@@ noextract_to "FSharp"]
let rec record_keyed
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (seen: list string)
  (qs: list kreq)
  : Tot (list kcap) (decreases qs) =
  match qs with
  | [] -> []
  | q :: t ->
    let o = occ_in q.rkey seen in
    let ah = h prev (kcap_payload show esc i q.rkey o q.rdet KAttempted q.rinv) in
    let a = { kseq = i; kkey = q.rkey; kocc = o; kdet = q.rdet; kphase = KAttempted; kval = q.rinv; kprev = prev;
              khash = ah } in
    match q.rphase with
    | KAttempted -> a :: record_keyed h show esc ah (PSucc i) (q.rkey :: seen) t
    | p ->
      let sh = h ah (kcap_payload show esc (PSucc i) q.rkey o q.rdet p q.rval) in
      let s = { kseq = PSucc i; kkey = q.rkey; kocc = o; kdet = q.rdet; kphase = p; kval = q.rval; kprev = ah;
                khash = sh } in
      a :: s :: record_keyed h show esc sh (PSucc (PSucc i)) (q.rkey :: seen) t

let rec intact_keyed_from
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (seen: list string)
  (qs: list kreq)
  : Lemma (ensures first_kcap_break_from h show esc prev i (record_keyed h show esc prev i seen qs) == Missing)
    (decreases qs) =
  match qs with
  | [] -> ()
  | q :: t ->
    let o = occ_in q.rkey seen in
    let ah = h prev (kcap_payload show esc i q.rkey o q.rdet KAttempted q.rinv) in
    match q.rphase with
    | KAttempted -> intact_keyed_from h show esc ah (PSucc i) (q.rkey :: seen) t
    | p ->
      let sh = h ah (kcap_payload show esc (PSucc i) q.rkey o q.rdet p q.rval) in
      intact_keyed_from h show esc sh (PSucc (PSucc i)) (q.rkey :: seen) t

(* THEOREM (Phase 318). A keyed journal recorded from its genesis verifies. *)
let intact_keyed_verify
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (qs: list kreq)
  : Lemma (ensures verify_kcaps h show esc genesis (record_keyed h show esc genesis PZero [] qs)) =
  intact_keyed_from h show esc genesis PZero [] qs

[@@ noextract_to "FSharp"]
let rec has_key (k: string) (cs: list kcap) : Tot bool (decreases cs) =
  match cs with
  | [] -> false
  | c :: t -> c.kkey = k || has_key k t

[@@ noextract_to "FSharp"]
let rec find_attempt (k: string) (o: pos) (cs: list kcap) : Tot (found kcap) (decreases cs) =
  match cs with
  | [] -> Missing
  | c :: t -> if c.kkey = k && c.kocc = o && KAttempted? c.kphase then Found c else find_attempt k o t

[@@ noextract_to "FSharp"]
let rec find_settle (k: string) (o: pos) (cs: list kcap) : Tot (found kcap) (decreases cs) =
  match cs with
  | [] -> Missing
  | c :: t -> if c.kkey = k && c.kocc = o && not (KAttempted? c.kphase) then Found c else find_settle k o t

[@@ noextract_to "FSharp"]
type kstep =
  | KNoCapture : string -> kstep
  | KExhausted : string -> kstep
  | KLabel : string -> string -> kstep
  | KIdentity : string -> string -> kstep
  | KAnswer : found (kphase & string) -> kstep

(* F#: `replayEffectKeyed` for a non-deterministic label, before the domain decode: a key with no
   record is `NoCapture`, an occurrence with no attempt `Exhausted`, an attempt under another
   label `LabelMismatch`, an attempt that carries another identity than `inv` `IdentityMismatch`
   (Phase 825), and otherwise the settlement — or `Missing` for an open attempt. An `unbound`
   attempt is not compared. *)
[@@ noextract_to "FSharp"]
let replay_keyed (k: string) (d: string) (inv: string) (o: pos) (cs: list kcap) : Tot kstep =
  if not (has_key k cs)
  then KNoCapture k
  else
    match find_attempt k o cs with
    | Missing -> KExhausted k
    | Found a ->
      if not (a.kdet = d)
      then KLabel d a.kdet
      else if not (a.kval = unbound) && not (a.kval = inv)
      then KIdentity inv a.kval
      else
        match find_settle k o cs with
        | Missing -> KAnswer Missing
        | Found s -> KAnswer (Found (s.kphase, s.kval))

(* THEOREM (Phase 318). A key the journal holds no record of is refused, never answered. *)
let missing_key_no_capture (k: string) (d: string) (inv: string) (o: pos) (cs: list kcap)
  : Lemma (requires not (has_key k cs)) (ensures replay_keyed k d inv o cs == KNoCapture k) =
  ()

let rec has_key_app (k: string) (xs ys: list kcap)
  : Lemma (requires not (has_key k xs)) (ensures has_key k (app xs ys) == has_key k ys) (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: t -> has_key_app k t ys

let rec find_attempt_app (k: string) (o: pos) (xs ys: list kcap)
  : Lemma (requires not (has_key k xs)) (ensures find_attempt k o (app xs ys) == find_attempt k o ys)
    (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: t -> find_attempt_app k o t ys

let rec find_settle_app (k: string) (o: pos) (xs ys: list kcap)
  : Lemma (requires not (has_key k xs)) (ensures find_settle k o (app xs ys) == find_settle k o ys)
    (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: t -> find_settle_app k o t ys

(* THEOREM (Phase 318) — replay is KEYED, not positional: records of other keys in front of an
   invocation's records change nothing about how it replays. *)
let replay_skips_other_keys (k: string) (d: string) (inv: string) (o: pos) (xs ys: list kcap)
  : Lemma (requires not (has_key k xs)) (ensures replay_keyed k d inv o (app xs ys) == replay_keyed k d inv o ys) =
  has_key_app k xs ys;
  find_attempt_app k o xs ys;
  find_settle_app k o xs ys

[@@ noextract_to "FSharp"]
let rec reuses (k: string) (qs: list kreq) : Tot bool (decreases qs) =
  match qs with
  | [] -> false
  | q :: t -> q.rkey = k || reuses k t

let rec record_avoids_key
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (prev: string)
  (i: pos)
  (seen: list string)
  (k: string)
  (qs: list kreq)
  : Lemma (requires not (reuses k qs)) (ensures not (has_key k (record_keyed h show esc prev i seen qs)))
    (decreases qs) =
  match qs with
  | [] -> ()
  | q :: t ->
    let o = occ_in q.rkey seen in
    let ah = h prev (kcap_payload show esc i q.rkey o q.rdet KAttempted q.rinv) in
    match q.rphase with
    | KAttempted -> record_avoids_key h show esc ah (PSucc i) (q.rkey :: seen) k t
    | p ->
      let sh = h ah (kcap_payload show esc (PSucc i) q.rkey o q.rdet p q.rval) in
      record_avoids_key h show esc sh (PSucc (PSucc i)) (q.rkey :: seen) k t

[@@ noextract_to "FSharp"]
let rec find_settle_none (k: string) (o: pos) (cs: list kcap)
  : Lemma (requires not (has_key k cs)) (ensures find_settle k o cs == Missing) (decreases cs) =
  match cs with
  | [] -> ()
  | _ :: t -> find_settle_none k o t

[@@ noextract_to "FSharp"]
let kexpected (q: kreq) : Tot (found (kphase & string)) =
  match q.rphase with
  | KAttempted -> Missing
  | p -> Found (p, q.rval)

(* THEOREM (Phase 318). The first invocation of a recorded session, whose key no later invocation
   reuses, replays by its key to exactly what it settled to: its value, its refusal, or `Missing`
   for an attempt its body never answered. *)
let replay_answers_head
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (q: kreq)
  (t: list kreq)
  : Lemma (requires not (reuses q.rkey t))
    (ensures
      replay_keyed q.rkey q.rdet q.rinv PZero (record_keyed h show esc genesis PZero [] (q :: t)) == KAnswer (kexpected q)) =
  let ah = h genesis (kcap_payload show esc PZero q.rkey PZero q.rdet KAttempted q.rinv) in
  match q.rphase with
  | KAttempted ->
    record_avoids_key h show esc ah (PSucc PZero) [ q.rkey ] q.rkey t;
    find_settle_none q.rkey PZero (record_keyed h show esc ah (PSucc PZero) [ q.rkey ] t)
  | p -> ()

(* THEOREM (Phase 825) — a recorded attempt answers only the invocation it was taken for. The first
   invocation of a session, replayed under its own key and label with ANOTHER identity, is refused
   with both identities, whatever the rest of the session holds: a second invocation whose key is the
   first one's is never handed the first one's value. *)
let replay_refuses_another
  (h: string -> string -> string)
  (show: pos -> string)
  (esc: string -> string)
  (genesis: string)
  (q: kreq)
  (t: list kreq)
  (inv: string)
  : Lemma (requires not (q.rinv = unbound) /\ not (q.rinv = inv))
    (ensures
      replay_keyed q.rkey q.rdet inv PZero (record_keyed h show esc genesis PZero [] (q :: t)) == KIdentity inv q.rinv) =
  match q.rphase with
  | KAttempted -> ()
  | p -> ()

(* THEOREM (Phase 825) — over ANY journal, recorded or edited, a replay that answers was answered from
   an attempt that carries the identity asked for, or from one that carries none. *)
let replay_answers_its_own (k: string) (d: string) (inv: string) (o: pos) (cs: list kcap)
  : Lemma (requires KAnswer? (replay_keyed k d inv o cs))
    (ensures
      (match find_attempt k o cs with
       | Missing -> False
       | Found a -> a.kval = inv \/ a.kval = unbound)) =
  ()

(* THEOREM (Phase 825) — a journal written before the identity replays as it did: over an attempt that
   carries none, the identity asked for changes nothing. *)
let unbound_replays_by_key (k: string) (d: string) (inv inv': string) (o: pos) (cs: list kcap)
  : Lemma
    (requires
      (match find_attempt k o cs with
       | Missing -> True
       | Found a -> a.kval = unbound))
    (ensures replay_keyed k d inv o cs == replay_keyed k d inv' o cs) =
  ()

(* ======================================================================================
   8. The signed head (Phase 193; F#: `Attestation`, `IAttestationSink`, `OpStream.head`,
      `attestHead`, `verifyAttestation`).

   Sections 1-7 stop where the file header says they stop: a REWRITE — a tamper that re-mints every
   later record's hash — produces a perfectly intact chain, and no walker can fault it. What closes
   that is a signature over the HEAD, and until this section the step from "the head is signed" to
   "the history is the one that was signed" was prose. It is two theorems now.

     - `signed_head_binds_chain`. Two chains that both verify, and whose heads both verify under
       ONE attestation, are the same chain — the same records, so the same ops in the same order.
       It is the composition of two facts: the attestation verifies against at most one head
       (`signature_binds`, the section's one new premise), and a verified chain's head determines
       the chain (`same_head_same_chain_from`, which spends `rec_injective_on` once per record,
       tip to root — the composite section 6b derives, so the chains it is stated over carry
       actors the code emits, `actors_ok`).
     - `signed_head_rejects_splice`. Replace, insert or drop one op and RE-MINT the whole chain, so
       that `verifyChain` accepts it — the rewrite sections 1-7 cannot see — and the original
       attestation does not verify against the result. `signed_head_rejects_rewrite` is the general
       form, for any chain that differs at all.

   THE SIGNATURE IS A PARAMETER, and what is assumed of it is ONE property. `verify` stands for
   `IAttestationSink.Verify` and `sign` for `IAttestationSink.Sign`; nothing here models an
   algorithm, a key, a keyring or its lockout rules, which belong to whoever supplies the sink.
   `signature_binds verify` says an attestation verifies against AT MOST ONE head — `verify` holds
   only for the signed bytes. It is a lemma-valued parameter, as `rec_injective_on` is, never an
   `assume`. Two things about it are worth reading twice.

   1. **It is BINDING, not UNFORGEABILITY.** The theorems are about ONE attestation — the original
      one. That nobody without the key can mint a SECOND attestation over the rewritten head is the
      signature scheme's own claim (and key custody's), and nothing here says it. A sink whose
      `Verify` compares the attestation's recorded `Head` against the head it is handed has the
      binding property by construction, with no cryptography spent; what the cryptography buys is
      the half this model does not state.
   2. **It is the SINK'S, and Core ships no sink that signs.** `Attestation.noAttestation` signs
      nothing and verifies nothing, and a real sink is host-side. The model is handed the sink's
      own `Sign` and `Verify`, so the property is one a host's sink either has or lacks: a sink
      that verifies everything falsifies it, and the differential measures that. The shipped kit
      samples it at a host's sink already — `Conformance.attestationLaws`' prefix arm and its two
      rehashed-forgery arms are exactly "one attestation, two heads" — though the claims ladder
      does not yet name that law as this row's discharge; the `signature-binds-one-head` row says why.

   ONE BOUNDARY IS A FINDING rather than a modelling choice, and it is section 7's finding again.
   `OpStream.head` returns the literal `""` for the empty chain — not `cfg.Genesis` — so an
   attestation over `""` is an attestation over the empty chain, and over any chain whose tip
   hashed to `""`. The binding theorem therefore carries `~(chain_head rs == "")`: the signed head
   is not the empty sentinel. That is a condition on the ONE head being verified, which a verifier
   can check, rather than a universal claim about the hash. `signed_sentinel_covers_the_empty_chain`
   states the other side: under a signed `""`, the empty chain is accepted under every genesis.

   WHAT THIS SECTION DOES NOT REACH. A COMPACTED stream. `same_head_same_chain_from` is stated at
   an arbitrary boundary `(prev, i)`, so it does say that two tails verified from one boundary
   index with one head are the same tail from the same boundary hash — but it says nothing about
   the DISCARDED prefix, and cannot: `compact` trusts the boundary hash it reads (section 7), so a
   signed head over a compacted stream binds the prefix only under `compact_verifies_iff_original`'s
   premise that the prefix verified before it was discarded. No theorem here is stated over
   `verify_across`, and production's `head` of a compacted stream with an EMPTY tail is the `""`
   sentinel rather than the snapshot's boundary hash, which the boundary above already excludes.
   ====================================================================================== *)

(* F#: `OpStream.head` — `List.tryLast`, then the record's `Hash`, or the literal `""`. *)
let rec chain_head (#op: eqtype) (rs: list (record op)) : Tot string (decreases rs) =
  match rs with
  | [] -> ""
  | [r] -> r.rhash
  | _ :: t -> chain_head t

(* F#: `Attestation`. All three fields are the host's: Core reads none of them. *)
type attestation = { ahead: string; akey: string; asig: string }

(* F#: `Attestation.attestHead sink cfg records = sink.Sign (OpStream.head cfg records)`. `sign` is the sink's `Sign`,
   and `Missing` is the no-op sink's `None`. *)
let attest_head
  (#op: eqtype)
  (sign: string -> found attestation)
  (rs: list (record op))
  : Tot (found attestation) =
  sign (chain_head rs)

(* F#: `Attestation.verifyAttestation sink cfg attestation records = sink.Verify attestation (OpStream.head cfg records)`. *)
let verify_attestation
  (#op: eqtype)
  (verify: attestation -> string -> bool)
  (att: attestation)
  (rs: list (record op))
  : Tot bool =
  verify att (chain_head rs)

(* What an independent verifier does, per `verifyAttestation`'s own doc comment: `verifyChain`
   proves the chain intact, `head` reads its tip, and the signature is checked against exactly
   that. Production ships the two halves and no single function composing them; the test host
   composes them the same way. *)
let accepts_signed
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (verify: attestation -> string -> bool)
  (att: attestation)
  (rs: list (record op))
  : Tot bool =
  verify_chain h show enc_op genesis rs && verify_attestation verify att rs

(* THE PREMISE — the section's only new one. An attestation verifies against at most one head. *)
[@@ noextract_to "FSharp"]
let signature_binds (verify: attestation -> string -> bool) : Type =
  att: attestation -> m1: string -> m2: string ->
  Lemma (requires verify att m1 /\ verify att m2) (ensures m1 == m2)

(* ---- the order on numerals, which is all "a longer chain has a later tip" costs ---- *)

[@@ noextract_to "FSharp"]
let rec ple (a: pos) (b: pos) : Tot bool (decreases a) =
  match a, b with
  | PZero, _ -> true
  | PSucc _, PZero -> false
  | PSucc x, PSucc y -> ple x y

let rec ple_refl (a: pos) : Lemma (ensures ple a a) (decreases a) =
  match a with
  | PZero -> ()
  | PSucc x -> ple_refl x

let rec ple_succ_left (a: pos) (b: pos)
  : Lemma (requires ple (PSucc a) b) (ensures ple a b) (decreases a) =
  match a, b with
  | PSucc x, PSucc y -> ple_succ_left x y
  | _, _ -> ()

let rec ple_succ_self (a: pos) : Lemma (ensures not (ple (PSucc a) a)) (decreases a) =
  match a with
  | PZero -> ()
  | PSucc x -> ple_succ_self x

(* ---- the head determines the chain ---- *)

(* The tip of a sound walk from index `i` was minted at a sequence at or after `i`. This is what
   separates a chain from its own proper extensions: the sequence is in the pre-image. *)
let rec head_seq_at_least
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (prev: string)
  (i: pos)
  (rs: list (record op))
  (p: string)
  (s: pos)
  (a: string)
  (o: op)
  : Lemma
    (requires
      chain_ok_from h show enc_op prev i rs /\ Cons? rs /\ actors_ok actor_ok rs /\ actor_ok a /\
      chain_head rs == rec_hash h show enc_op p s a o)
    (ensures ple i s)
    (decreases rs) =
  match rs with
  | [] -> ()
  | [r] ->
    inj prev r.rseq r.ractor r.rop p s a o;
    ple_refl i
  | r :: t ->
    head_seq_at_least h show enc_op actor_ok inj r.rhash (PSucc i) t p s a o;
    ple_succ_left i s

(* THE LINEAR CHAIN'S OWN INJECTIVITY. Two sound walks from one index that end at one head are the
   same records, walked from the same predecessor hash. Tip to root: the two tips share a hash, so
   `rec_injective_on` makes them the same record with the same prev-link, which is the head of
   what is left — for chains whose actors the code emits (`actors_ok`), which is what the derived
   composite asks and what a typed `Actor` supplies. A chain against one of its own extensions is excluded by the sequence, through
   `head_seq_at_least`. Stated at an arbitrary `(prev, i)` rather than at genesis, because nothing
   in it needs the walk to start there — see the section header for what that does and does not say
   about a compacted stream. *)
let rec same_head_same_chain_from
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (p1: string)
  (p2: string)
  (i: pos)
  (rs1: list (record op))
  (rs2: list (record op))
  : Lemma
    (requires
      chain_ok_from h show enc_op p1 i rs1 /\ chain_ok_from h show enc_op p2 i rs2 /\
      actors_ok actor_ok rs1 /\ actors_ok actor_ok rs2 /\
      Cons? rs1 /\ Cons? rs2 /\ chain_head rs1 == chain_head rs2)
    (ensures rs1 == rs2 /\ p1 == p2)
    (decreases rs1) =
  match rs1, rs2 with
  | [r1], [r2] -> inj p1 r1.rseq r1.ractor r1.rop p2 r2.rseq r2.ractor r2.rop
  | [r1], r2 :: t2 ->
    head_seq_at_least h show enc_op actor_ok inj r2.rhash (PSucc i) t2 p1 r1.rseq r1.ractor r1.rop;
    ple_succ_self i
  | r1 :: t1, [r2] ->
    head_seq_at_least h show enc_op actor_ok inj r1.rhash (PSucc i) t1 p2 r2.rseq r2.ractor r2.rop;
    ple_succ_self i
  | r1 :: t1, r2 :: t2 ->
    same_head_same_chain_from h show enc_op actor_ok inj r1.rhash r2.rhash (PSucc i) t1 t2;
    inj p1 r1.rseq r1.ractor r1.rop p2 r2.rseq r2.ractor r2.rop
  | _, _ -> ()

(* THEOREM (Phase 193). The signed head binds the chain it seals: two chains a verifier accepts
   under one attestation are the same chain — the same records, so the same ops in the same order.
   The premises are `rec_injective_on` (section 6b's derived composite, so both chains carry
   actors the code emits), `signature_binds` (this section's), and that the signed head is not the
   empty-chain sentinel. *)
let signed_head_binds_chain
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (verify: attestation -> string -> bool)
  (binds: signature_binds verify)
  (genesis: string)
  (att: attestation)
  (rs1: list (record op))
  (rs2: list (record op))
  : Lemma
    (requires
      accepts_signed h show enc_op genesis verify att rs1 /\
      accepts_signed h show enc_op genesis verify att rs2 /\
      actors_ok actor_ok rs1 /\ actors_ok actor_ok rs2 /\
      ~(chain_head rs1 == ""))
    (ensures rs1 == rs2) =
  chain_break_none_iff h show enc_op genesis PZero rs1;
  chain_break_none_iff h show enc_op genesis PZero rs2;
  binds att (chain_head rs1) (chain_head rs2);
  same_head_same_chain_from h show enc_op actor_ok inj genesis genesis PZero rs1 rs2

(* THE BOUNDARY, stated rather than hidden. `OpStream.head` of the empty chain is the literal `""`,
   so an attestation that verifies against `""` makes the EMPTY chain acceptable — under every
   genesis, and whatever chain the signer had in hand. *)
let signed_sentinel_covers_the_empty_chain
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (verify: attestation -> string -> bool)
  (att: attestation)
  : Lemma
    (requires verify att "")
    (ensures accepts_signed #op h show enc_op genesis verify att []) =
  ()

(* COROLLARY — the rewrite sections 1-7 cannot see. ANY chain other than the one that was signed
   is refused under the original attestation, however intact it is. *)
let signed_head_rejects_rewrite
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (verify: attestation -> string -> bool)
  (binds: signature_binds verify)
  (genesis: string)
  (att: attestation)
  (rs: list (record op))
  (rs': list (record op))
  : Lemma
    (requires
      accepts_signed h show enc_op genesis verify att rs /\
      actors_ok actor_ok rs /\ actors_ok actor_ok rs' /\
      ~(chain_head rs == "") /\ ~(rs' == rs))
    (ensures not (accepts_signed h show enc_op genesis verify att rs')) =
  if accepts_signed h show enc_op genesis verify att rs'
  then signed_head_binds_chain h show enc_op actor_ok inj verify binds genesis att rs rs'
  else ()

(* ---- the three splices, over the OPS — each followed by a full re-mint ---- *)

let rec step_at (#op: eqtype) (cs: list (cstep op)) (n: pos) : Tot (found (cstep op)) (decreases cs) =
  match cs, n with
  | [], _ -> Missing
  | c :: _, PZero -> Found c
  | _ :: t, PSucc m -> step_at t m

(* Out of range, a replacement changes nothing — as `replace_at` does. *)
let rec replace_step (#op: eqtype) (cs: list (cstep op)) (n: pos) (c': cstep op)
  : Tot (list (cstep op)) (decreases cs) =
  match cs, n with
  | [], _ -> []
  | _ :: t, PZero -> c' :: t
  | c :: t, PSucc m -> c :: replace_step t m c'

(* At or past the end, an insertion appends — so an insertion always lengthens. *)
let rec insert_step (#op: eqtype) (cs: list (cstep op)) (n: pos) (c': cstep op)
  : Tot (list (cstep op)) (decreases cs) =
  match cs, n with
  | [], _ -> [c']
  | _, PZero -> c' :: cs
  | c :: t, PSucc m -> c :: insert_step t m c'

(* Out of range, a removal changes nothing. *)
let rec remove_step (#op: eqtype) (cs: list (cstep op)) (n: pos)
  : Tot (list (cstep op)) (decreases cs) =
  match cs, n with
  | [], _ -> []
  | _ :: t, PZero -> t
  | c :: t, PSucc m -> c :: remove_step t m

type splice (op: eqtype) =
  | Replaced : pos -> cstep op -> splice op
  | Inserted : pos -> cstep op -> splice op
  | Dropped : pos -> splice op

let apply_splice (#op: eqtype) (cs: list (cstep op)) (sp: splice op) : Tot (list (cstep op)) =
  match sp with
  | Replaced n c' -> replace_step cs n c'
  | Inserted n c' -> insert_step cs n c'
  | Dropped n -> remove_step cs n

(* Whether the splice is one at all: a replacement by a DIFFERENT step at an index the chain has,
   any insertion, a removal at an index the chain has. *)
let splice_changes (#op: eqtype) (cs: list (cstep op)) (sp: splice op) : Tot bool =
  match sp with
  | Replaced n c' ->
    (match step_at cs n with
     | Missing -> false
     | Found c -> not (c = c'))
  | Inserted _ _ -> true
  | Dropped n ->
    (match step_at cs n with
     | Missing -> false
     | Found _ -> true)

let rec cons_differs (#a: Type) (x: a) (l: list a) : Lemma (ensures ~(x :: l == l)) (decreases l) =
  match l with
  | [] -> ()
  | y :: t -> cons_differs y t

let rec replace_step_differs (#op: eqtype) (cs: list (cstep op)) (n: pos) (c: cstep op) (c': cstep op)
  : Lemma
    (requires step_at cs n == Found c /\ ~(c == c'))
    (ensures ~(replace_step cs n c' == cs))
    (decreases cs) =
  match cs, n with
  | _ :: t, PSucc m -> replace_step_differs t m c c'
  | _, _ -> ()

let rec insert_step_differs (#op: eqtype) (cs: list (cstep op)) (n: pos) (c': cstep op)
  : Lemma (ensures ~(insert_step cs n c' == cs)) (decreases cs) =
  match cs, n with
  | [], _ -> ()
  | _, PZero -> cons_differs c' cs
  | _ :: t, PSucc m -> insert_step_differs t m c'

let rec remove_step_differs (#op: eqtype) (cs: list (cstep op)) (n: pos)
  : Lemma
    (requires Found? (step_at cs n))
    (ensures ~(remove_step cs n == cs))
    (decreases cs) =
  match cs, n with
  | [], _ -> ()
  | x :: t, PZero -> cons_differs x t
  | _ :: t, PSucc m -> remove_step_differs t m

let splice_differs (#op: eqtype) (cs: list (cstep op)) (sp: splice op)
  : Lemma (requires splice_changes cs sp) (ensures ~(apply_splice cs sp == cs)) =
  match sp with
  | Replaced n c' ->
    (match step_at cs n with
     | Missing -> ()
     | Found c -> replace_step_differs cs n c c')
  | Inserted n c' -> insert_step_differs cs n c'
  | Dropped n -> remove_step_differs cs n

(* A re-minted chain carries exactly the steps it was minted from — so two step lists that mint one
   chain are one step list. Proof only. *)
[@@ noextract_to "FSharp"]
let rec steps_of (#op: eqtype) (rs: list (record op)) : Tot (list (cstep op)) =
  match rs with
  | [] -> []
  | r :: t -> { cactor = r.ractor; cop = r.rop } :: steps_of t

let rec build_chain_steps
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (prev: string)
  (i: pos)
  (cs: list (cstep op))
  : Lemma (ensures steps_of (build_chain h show enc_op prev i cs) == cs) (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t ->
    let r = append_rec h show enc_op prev i c.cactor c.cop in
    build_chain_steps h show enc_op r.rhash (PSucc i) t

(* ---- the actor code, carried from the steps to the chain they mint (Phase 197) ---- *)

[@@ noextract_to "FSharp"]
let rec steps_actors_ok (#op: eqtype) (actor_ok: string -> bool) (cs: list (cstep op)) : Tot bool =
  match cs with
  | [] -> true
  | c :: t -> actor_ok c.cactor && steps_actors_ok actor_ok t

(* A splice's own step, where it has one, names an actor the code emits. *)
[@@ noextract_to "FSharp"]
let splice_actor_ok (#op: eqtype) (actor_ok: string -> bool) (sp: splice op) : Tot bool =
  match sp with
  | Replaced _ c' -> actor_ok c'.cactor
  | Inserted _ c' -> actor_ok c'.cactor
  | Dropped _ -> true

let rec build_chain_actors_ok
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (prev: string)
  (i: pos)
  (cs: list (cstep op))
  : Lemma
    (requires steps_actors_ok actor_ok cs)
    (ensures actors_ok actor_ok (build_chain h show enc_op prev i cs))
    (decreases cs) =
  match cs with
  | [] -> ()
  | c :: t ->
    let r = append_rec h show enc_op prev i c.cactor c.cop in
    build_chain_actors_ok h show enc_op actor_ok r.rhash (PSucc i) t

let rec replace_step_actors_ok (#op: eqtype) (actor_ok: string -> bool) (cs: list (cstep op)) (n: pos) (c': cstep op)
  : Lemma
    (requires steps_actors_ok actor_ok cs /\ actor_ok c'.cactor)
    (ensures steps_actors_ok actor_ok (replace_step cs n c'))
    (decreases cs) =
  match cs, n with
  | _ :: t, PSucc m -> replace_step_actors_ok actor_ok t m c'
  | _, _ -> ()

let rec insert_step_actors_ok (#op: eqtype) (actor_ok: string -> bool) (cs: list (cstep op)) (n: pos) (c': cstep op)
  : Lemma
    (requires steps_actors_ok actor_ok cs /\ actor_ok c'.cactor)
    (ensures steps_actors_ok actor_ok (insert_step cs n c'))
    (decreases cs) =
  match cs, n with
  | _ :: t, PSucc m -> insert_step_actors_ok actor_ok t m c'
  | _, _ -> ()

let rec remove_step_actors_ok (#op: eqtype) (actor_ok: string -> bool) (cs: list (cstep op)) (n: pos)
  : Lemma
    (requires steps_actors_ok actor_ok cs)
    (ensures steps_actors_ok actor_ok (remove_step cs n))
    (decreases cs) =
  match cs, n with
  | _ :: t, PSucc m -> remove_step_actors_ok actor_ok t m
  | _, _ -> ()

let apply_splice_actors_ok (#op: eqtype) (actor_ok: string -> bool) (cs: list (cstep op)) (sp: splice op)
  : Lemma
    (requires steps_actors_ok actor_ok cs /\ splice_actor_ok actor_ok sp)
    (ensures steps_actors_ok actor_ok (apply_splice cs sp)) =
  match sp with
  | Replaced n c' -> replace_step_actors_ok actor_ok cs n c'
  | Inserted n c' -> insert_step_actors_ok actor_ok cs n c'
  | Dropped n -> remove_step_actors_ok actor_ok cs n

(* THEOREM (Phase 193). Replace, insert or drop ONE op, and re-mint the whole chain from genesis so
   that it verifies — and it is still refused under the original attestation. The re-mint is the
   point: this is the tamper no walker finds, and the attack `Conformance.attestationLaws` forges
   with `reforgeCanonical`. Since Phase 197 the steps, and the splice's own step, name actors the
   code emits — what the discharged premise asks, and what a typed `Actor` supplies. *)
let signed_head_rejects_splice
  (#op: eqtype)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (actor_ok: string -> bool)
  (inj: rec_injective_on op h show enc_op actor_ok)
  (verify: attestation -> string -> bool)
  (binds: signature_binds verify)
  (genesis: string)
  (att: attestation)
  (cs: list (cstep op))
  (sp: splice op)
  : Lemma
    (requires
      accepts_signed h show enc_op genesis verify att (build_chain h show enc_op genesis PZero cs) /\
      ~(chain_head (build_chain h show enc_op genesis PZero cs) == "") /\
      steps_actors_ok actor_ok cs /\ splice_actor_ok actor_ok sp /\
      splice_changes cs sp)
    (ensures
      not
        (accepts_signed h show enc_op genesis verify att
           (build_chain h show enc_op genesis PZero (apply_splice cs sp)))) =
  splice_differs cs sp;
  build_chain_steps h show enc_op genesis PZero cs;
  build_chain_steps h show enc_op genesis PZero (apply_splice cs sp);
  apply_splice_actors_ok actor_ok cs sp;
  build_chain_actors_ok h show enc_op actor_ok genesis PZero cs;
  build_chain_actors_ok h show enc_op actor_ok genesis PZero (apply_splice cs sp);
  signed_head_rejects_rewrite h show enc_op actor_ok inj verify binds genesis att
    (build_chain h show enc_op genesis PZero cs)
    (build_chain h show enc_op genesis PZero (apply_splice cs sp))

(* ======================================================================================
   9. The compare-and-append, the idempotent append and total replay (Phase 868; F#: `OpStream.head`,
      `appendIf`, `appendManyIf`, `appendIdempotent`, `appendIdempotentIf`, `appendManyIdempotentIf`
      and `indexBatch` in Chain.fs; `Compacted.head`, `appendIfTo`, `appendManyIfTo`,
      `appendIdempotentTo` and `appendManyIdempotentIfTo` in Compacted.fs; `OpStream.replay`).

   Four contracts the op-stream's callers rely on, each a theorem over the verbs as written:

     - `cas_append` and `cas_append_many` — the compare-and-append, single and batch. At the stream's
       head the verb IS the plain append: the single verb is `append_with` (the record `append` mints
       at the head's sequence, linked to the head, with the reducer applied), and the batch is
       `append_each`, `append_with` folded over the ops, each reading the head the one before it
       left, all or none — the first refusal answers `Domain` with its index in the batch and keeps
       nothing. At any other head both are `StaleHead (expected, actual)`, and that answer reads
       neither the reducer, the state, the actor nor the ops, so nothing was applied or chained.
       `cas_batch_of_one` is D317's "a batch of one is appendIf".
     - `cas_no_lost_update` — of two writers that read one head of one stream, whichever lands a
       record first, the other is refused `StaleHead`, single verb or batch, in either order. It
       spends ONE named premise, `append_moves_the_head`: a run of one or more records chained from
       a head ends at a different head. Nothing else in this file needs it, and without it the
       theorem is false (a hash that returns its predecessor makes the second writer land).
     - `idempotent_append_converges` — a key the index holds answers `Duplicate` naming its entry,
       under every head, every batch and every reducer; a fresh key is the compare-and-append, and
       when it lands the returned index names the batch's FIRST record under the key, changes no
       other key, and is the first-wins rebuild of the records the batch added — so the retry of a
       landed batch converges on that entry whatever the head has become.
     - `total_witness_replays` — a reducer that never refuses replays every stream to a state, and
       that state is the left fold of the reducer over the stream's ops, under no hypothesis on the
       chain; with it every in-range compaction succeeds (`total_witness_compacts`).

   Every verb is written ONCE over an `anchor` — the sequence a run's first record carries and the
   hash it links to (production's `Anchor`, Phase 530) — so each theorem holds of a stream from its
   genesis and of a compacted stream's tail from its snapshot's boundary alike:
   `append_with_at_genesis` and `append_with_at_boundary` tie the plain append to section 7b's
   `append_full` and `append_to`, and through `append_after_compact` to each other. *)

(* F#: `Anchor` (Phase 530). A stream's own anchor is its genesis at sequence zero; a compacted
   stream's tail hangs from `{ Seq = snap.Seq; PrevHash = snap.PrevHash }`. *)
type anchor = { aseq: pos; aprev: string }

(* F#: `ChainShape.tipBy` — the anchor the next record hangs from, in ONE walk: the anchor's sequence
   advanced by the run's length, and the run's last hash (the anchor's own on an empty run).
   `OpStream.head` and `Compacted.head` are its `aprev`. *)
let rec tip (#op: eqtype) (at: anchor) (rs: list (record op)) : Tot anchor (decreases rs) =
  match rs with
  | [] -> at
  | r :: t -> tip ({ aseq = PSucc at.aseq; aprev = r.rhash }) t

(* F#: what a verb that lands answers — the state and the whole extended stream — beside the records
   it added, which production's cores hold too (`appendAt`'s entry, `appendManyIfCore`'s `added`). *)
type landed (op: eqtype) (st: Type0) = { lstate: st; lrecords: list (record op); ladded: list (record op) }

(* F#: `Result<_, AppendRejection<'Rej>>` — the landing, `StaleHead (expected, actual)`, or the
   witness's rejection forwarded as `Domain`. *)
type cas (ok: Type0) (rej: Type0) =
  | CasOk : ok -> cas ok rej
  | StaleHead : string -> string -> cas ok rej
  | Domain : rej -> cas ok rej

(* F#: the `int * 'Rej` a batch's `Domain` carries — the refused op's index in the batch. *)
type at_index (rej: Type0) =
  | AtIndex : pos -> rej -> at_index rej

(* F#: `AppendOutcome` — the key was fresh and the ops landed, or the entry the key first produced. *)
type outcome (op: eqtype) (st: Type0) =
  | Appended : st -> list (record op) -> list kentry -> outcome op st
  | Duplicate : kentry -> outcome op st

(* ---- the specification: the plain append, once and folded ---- *)

(* F#: `OpStream.append` (at the genesis anchor) and `Compacted.appendTo` (at the snapshot's boundary)
   — the op applied to the state, and the record minted at the anchor's sequence plus the stream's
   length, linked to the stream's head; or the rejection, and nothing. Written with `last_hash` and
   `plen`, not with `tip`, so the verbs below are held to a reading the code does not share. *)
let append_with
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (a: string)
  (o: op)
  (s: st)
  (rs: list (record op))
  : Tot (applied (landed op st) rej) =
  match apply o s with
  | Refused e -> Refused e
  | Applied s' ->
    let r = append_rec h show enc_op (last_hash from.aprev rs) (padd from.aseq (plen rs)) a o in
    Applied ({ lstate = s'; lrecords = snoc rs r; ladded = [r] })

(* The batch's meaning: `append_with` folded over the ops, each op appended to the stream the one
   before it left, the first refusal named by its index `i` in the batch and nothing kept. *)
let rec append_each
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (a: string)
  (i: pos)
  (os: list op)
  (s: st)
  (rs: list (record op))
  : Tot (applied (landed op st) (at_index rej)) (decreases os) =
  match os with
  | [] -> Applied ({ lstate = s; lrecords = rs; ladded = [] })
  | o :: t ->
    (match append_with apply h show enc_op from a o s rs with
     | Refused e -> Refused (AtIndex i e)
     | Applied l ->
       (match append_each apply h show enc_op from a (PSucc i) t l.lstate l.lrecords with
        | Refused x -> Refused x
        | Applied l' -> Applied ({ lstate = l'.lstate; lrecords = l'.lrecords; ladded = app l.ladded l'.ladded })))

(* ---- the verbs, as the code computes them ---- *)

(* F#: `chainOps`'s result — the state after the last op and the records in order, or the first
   refusal with its index. *)
type chained (op: eqtype) (st: Type0) (rej: Type0) =
  | Chained : st -> list (record op) -> chained op st rej
  | RefusedAt : pos -> rej -> chained op st rej

(* F#: `OpStream.chainOps` — the ops chained from the anchor `at`, each applied and then linked at the
   running tip, `i` the op's index in the batch. *)
let rec chain_ops
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (a: string)
  (at: anchor)
  (i: pos)
  (os: list op)
  (s: st)
  : Tot (chained op st rej) (decreases os) =
  match os with
  | [] -> Chained s []
  | o :: t ->
    (match apply o s with
     | Refused e -> RefusedAt i e
     | Applied s' ->
       let r = append_rec h show enc_op at.aprev at.aseq a o in
       (match chain_ops apply h show enc_op a ({ aseq = PSucc at.aseq; aprev = r.rhash }) (PSucc i) t s' with
        | RefusedAt j e -> RefusedAt j e
        | Chained s'' added -> Chained s'' (r :: added)))

(* F#: `appendIfCore` behind `appendIf`, and `Compacted.appendIfTo` — the tip read once, the head
   compared, then the op applied and its record chained at the tip with `records @ [ r ]`. *)
let append_if_from
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (expected: string)
  (a: string)
  (o: op)
  (s: st)
  (rs: list (record op))
  : Tot (cas (landed op st) rej) =
  let at = tip from rs in
  if not (expected = at.aprev)
  then StaleHead expected at.aprev
  else
    match apply o s with
    | Refused e -> Domain e
    | Applied s' ->
      let r = append_rec h show enc_op at.aprev at.aseq a o in
      CasOk ({ lstate = s'; lrecords = app rs [r]; ladded = [r] })

(* F#: `appendManyIfCore` behind `appendManyIf`, and `Compacted.appendManyIfTo`'s core — the tip read
   once, the head compared, then `chainOps` from the tip and `records @ added`. *)
let append_many_if_from
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (rs: list (record op))
  : Tot (cas (landed op st) (at_index rej)) =
  let at = tip from rs in
  if not (expected = at.aprev)
  then StaleHead expected at.aprev
  else
    match chain_ops apply h show enc_op a at PZero os s with
    | RefusedAt i e -> Domain (AtIndex i e)
    | Chained s' added -> CasOk ({ lstate = s'; lrecords = app rs added; ladded = added })

(* F#: `KeyIndex.tryFind` — the entry a key first produced, which the first-wins list holds first. *)
let rec kfind (k: string) (idx: list kentry) : Tot (found kentry) (decreases idx) =
  match idx with
  | [] -> Missing
  | e :: t -> if e.kkey = k then Found e else kfind k t

(* F#: `OpStream.indexBatch` — the key bound to the FIRST record a landing added, first-wins, or the
   index unchanged when it added none. The single verbs index their one record the same way. *)
let index_batch (#op: eqtype) (key: string) (added: list (record op)) (idx: list kentry) : Tot (list kentry) =
  match added with
  | [] -> idx
  | r :: _ -> kadd idx key r.rseq r.rhash

(* F#: `appendIdempotentIf` — the key checked first, under any head; a fresh key is the
   compare-and-append, its landing indexed. *)
let append_idempotent_if_from
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (expected: string)
  (a: string)
  (o: op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  : Tot (cas (outcome op st) rej) =
  match kfind key idx with
  | Found e -> CasOk (Duplicate e)
  | Missing ->
    (match append_if_from apply h show enc_op from expected a o s rs with
     | StaleHead x y -> StaleHead x y
     | Domain e -> Domain e
     | CasOk l -> CasOk (Appended l.lstate l.lrecords (index_batch key l.ladded idx)))

(* F#: `appendManyIdempotentIf` and `Compacted.appendManyIdempotentIfTo`. *)
let append_many_idempotent_if_from
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  : Tot (cas (outcome op st) (at_index rej)) =
  match kfind key idx with
  | Found e -> CasOk (Duplicate e)
  | Missing ->
    (match append_many_if_from apply h show enc_op from expected a os s rs with
     | StaleHead x y -> StaleHead x y
     | Domain e -> Domain e
     | CasOk l -> CasOk (Appended l.lstate l.lrecords (index_batch key l.ladded idx)))

(* F#: `appendIdempotent` and `Compacted.appendIdempotentTo` — the key checked, then the plain append
   at the tip, with no head to compare. *)
let append_idempotent_from
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (a: string)
  (o: op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  : Tot (applied (outcome op st) rej) =
  match kfind key idx with
  | Found e -> Applied (Duplicate e)
  | Missing ->
    let at = tip from rs in
    (match apply o s with
     | Refused e -> Refused e
     | Applied s' ->
       let r = append_rec h show enc_op at.aprev at.aseq a o in
       Applied (Appended s' (app rs [r]) (kadd idx key r.rseq r.rhash)))

(* ---- the list arithmetic the theorems spend ---- *)

let rec tip_reads_the_head (#op: eqtype) (at: anchor) (rs: list (record op))
  : Lemma (ensures tip at rs == ({ aseq = padd at.aseq (plen rs); aprev = last_hash at.aprev rs }))
    (decreases rs) =
  match rs with
  | [] -> ()
  | r :: t ->
    tip_reads_the_head ({ aseq = PSucc at.aseq; aprev = r.rhash }) t;
    padd_succ at.aseq (plen t)

let rec snoc_is_app (#a: Type0) (l: list a) (x: a) : Lemma (ensures snoc l x == app l [x]) (decreases l) =
  match l with
  | [] -> ()
  | _ :: t -> snoc_is_app t x

let rec app_nil_right (#a: Type0) (l: list a) : Lemma (ensures app l [] == l) (decreases l) =
  match l with
  | [] -> ()
  | _ :: t -> app_nil_right t

let rec app_snoc (#a: Type0) (l: list a) (x: a) (m: list a)
  : Lemma (ensures app (snoc l x) m == app l (x :: m)) (decreases l) =
  match l with
  | [] -> ()
  | _ :: t -> app_snoc t x m

let rec plen_snoc (#a: Type0) (l: list a) (x: a) : Lemma (ensures plen (snoc l x) == PSucc (plen l)) (decreases l) =
  match l with
  | [] -> ()
  | _ :: t -> plen_snoc t x

let rec last_hash_snoc (#op: eqtype) (p: string) (l: list (record op)) (r: record op)
  : Lemma (ensures last_hash p (snoc l r) == r.rhash) (decreases l) =
  match l with
  | [] -> ()
  | x :: t -> last_hash_snoc x.rhash t r

let rec last_hash_app (#op: eqtype) (p: string) (l: list (record op)) (m: list (record op))
  : Lemma (ensures last_hash p (app l m) == last_hash (last_hash p l) m) (decreases l) =
  match l with
  | [] -> ()
  | x :: t -> last_hash_app x.rhash t m

(* ---- the code is the specification ---- *)

(* The landing `append_many_if_from` builds from `chain_ops`'s result. *)
let of_chained (#op: eqtype) (#st: Type0) (#rej: Type0) (rs: list (record op)) (c: chained op st rej)
  : Tot (applied (landed op st) (at_index rej)) =
  match c with
  | RefusedAt i e -> Refused (AtIndex i e)
  | Chained s' added -> Applied ({ lstate = s'; lrecords = app rs added; ladded = added })

(* `chainOps` from the stream's tip, numbering the batch from `i`, IS `append_with` folded over the
   ops: one walk of the stream computes what one walk per op would. *)
let rec chain_ops_is_append_each
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (a: string)
  (i: pos)
  (os: list op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures
      of_chained rs
        (chain_ops apply h show enc_op a
          ({ aseq = padd from.aseq (plen rs); aprev = last_hash from.aprev rs }) i os s) ==
      append_each apply h show enc_op from a i os s rs)
    (decreases os) =
  match os with
  | [] -> app_nil_right rs
  | o :: t ->
    (match apply o s with
     | Refused _ -> ()
     | Applied s' ->
       let r = append_rec h show enc_op (last_hash from.aprev rs) (padd from.aseq (plen rs)) a o in
       let rs' = snoc rs r in
       plen_snoc rs r;
       last_hash_snoc from.aprev rs r;
       chain_ops_is_append_each apply h show enc_op from a (PSucc i) t s' rs';
       (match chain_ops apply h show enc_op a
                ({ aseq = PSucc (padd from.aseq (plen rs)); aprev = r.rhash }) (PSucc i) t s' with
        | RefusedAt _ _ -> ()
        | Chained _ added -> app_snoc rs r added))

(* THEOREM `cas-append`, the single verb. At the stream's head `appendIf` (`appendIfTo` on a
   compacted stream) is the plain append, the witness's refusal forwarded as `Domain`; at any other
   head it is `StaleHead (expected, actual)`, which reads nothing of the reducer, the state, the actor
   or the op — nothing was applied and nothing was chained. *)
let cas_append
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (expected: string)
  (a: string)
  (o: op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures
      append_if_from apply h show enc_op from expected a o s rs ==
      (if expected = last_hash from.aprev rs
       then
         (match append_with apply h show enc_op from a o s rs with
          | Applied l -> CasOk l
          | Refused e -> Domain e)
       else StaleHead expected (last_hash from.aprev rs))) =
  tip_reads_the_head from rs;
  let r = append_rec h show enc_op (last_hash from.aprev rs) (padd from.aseq (plen rs)) a o in
  snoc_is_app rs r

(* THEOREM `cas-append`, the batch verb (Phase 867). At the head `appendManyIf` (`appendManyIfTo`)
   is `append_each` — every op appended in turn, or, on the first the witness refuses, `Domain` with
   its index and NOTHING kept, the ops before it included; an empty batch is the stream and state
   unchanged. At any other head it is `StaleHead (expected, actual)`, the batch unread. *)
let cas_append_many
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures
      append_many_if_from apply h show enc_op from expected a os s rs ==
      (if expected = last_hash from.aprev rs
       then
         (match append_each apply h show enc_op from a PZero os s rs with
          | Applied l -> CasOk l
          | Refused e -> Domain e)
       else StaleHead expected (last_hash from.aprev rs))) =
  tip_reads_the_head from rs;
  chain_ops_is_append_each apply h show enc_op from a PZero os s rs

(* D317: a batch of one is the single verb, its refusal at index zero. *)
let cas_batch_of_one
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (expected: string)
  (a: string)
  (o: op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures
      append_many_if_from apply h show enc_op from expected a [o] s rs ==
      (match append_if_from apply h show enc_op from expected a o s rs with
       | CasOk l -> CasOk l
       | StaleHead x y -> StaleHead x y
       | Domain e -> Domain (AtIndex PZero e))) =
  cas_append apply h show enc_op from expected a o s rs;
  cas_append_many apply h show enc_op from expected a [o] s rs

(* The plain append at the genesis anchor is section 7b's `append_full` ... *)
let append_with_at_genesis
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (genesis: string)
  (a: string)
  (o: op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (ensures
      (match append_with apply h show enc_op ({ aseq = PZero; aprev = genesis }) a o s rs with
       | Applied l -> l.lrecords == append_full h show enc_op genesis rs a o
       | Refused _ -> True)) =
  padd_zero (plen rs)

(* ... and at a snapshot's boundary it is `append_to`, so through `append_after_compact` the
   compacted stream's verbs land exactly the records the full stream's would. *)
let append_with_at_boundary
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (snap: snapshot st)
  (a: string)
  (o: op)
  (s: st)
  (tail: list (record op))
  : Lemma
    (ensures
      (match append_with apply h show enc_op ({ aseq = snap.sseq; aprev = snap.sprev }) a o s tail with
       | Applied l -> l.lrecords == append_to h show enc_op snap tail a o
       | Refused _ -> True)) =
  ()

(* A compacted stream's head is the head of the stream it was compacted from, so the compacted verbs'
   guard decides exactly as the full stream's would. *)
let compacted_head_is_the_head
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures last_hash snap.sprev tail == last_hash genesis rs) =
  last_hash_split genesis n rs

(* The plain batch onto a compacted stream lands what the plain batch onto the full stream lands: the
   same refusal at the same index, or the same state and a stream whose compaction at the same
   boundary is the compacted landing. `append_after_compact`, op by op. *)
let rec append_each_after_compact
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (a: string)
  (i: pos)
  (os: list op)
  (s: st)
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures
      (match append_each apply h show enc_op ({ aseq = PZero; aprev = genesis }) a i os s rs,
             append_each apply h show enc_op ({ aseq = snap.sseq; aprev = snap.sprev }) a i os s tail with
       | Refused e, Refused e' -> e == e'
       | Applied l, Applied l' ->
         l.lstate == l'.lstate /\ compact h show pay apply genesis s0 l.lrecords n == Compacted snap l'.lrecords
       | _, _ -> False))
    (decreases os) =
  match os with
  | [] -> ()
  | o :: t ->
    (match apply o s with
     | Refused _ -> ()
     | Applied s' ->
       append_with_at_genesis apply h show enc_op genesis a o s rs;
       append_with_at_boundary apply h show enc_op snap a o s tail;
       append_after_compact h show enc_op pay apply genesis s0 rs n snap tail a o;
       append_each_after_compact h show enc_op pay apply genesis s0
         (append_full h show enc_op genesis rs a o) n snap (append_to h show enc_op snap tail a o) a (PSucc i) t s')

(* THEOREM, the compacted twins: `appendManyIfTo` on the compaction answers what `appendManyIf` on the
   full stream answers — the same `StaleHead` naming the same two heads, the same `Domain` at the same
   index, or the same state with a stream whose compaction at the boundary is the compacted landing. *)
let cas_compacted_answers_as_full
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  (snap: snapshot st)
  (tail: list (record op))
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  : Lemma
    (requires compact h show pay apply genesis s0 rs n == Compacted snap tail)
    (ensures
      (match append_many_if_from apply h show enc_op ({ aseq = PZero; aprev = genesis }) expected a os s rs,
             append_many_if_from apply h show enc_op ({ aseq = snap.sseq; aprev = snap.sprev }) expected a os s tail with
       | StaleHead x y, StaleHead x' y' -> x == x' /\ y == y'
       | Domain e, Domain e' -> e == e'
       | CasOk l, CasOk l' ->
         l.lstate == l'.lstate /\ compact h show pay apply genesis s0 l.lrecords n == Compacted snap l'.lrecords
       | _, _ -> False)) =
  compacted_head_is_the_head h show pay apply genesis s0 rs n snap tail;
  cas_append_many apply h show enc_op ({ aseq = PZero; aprev = genesis }) expected a os s rs;
  cas_append_many apply h show enc_op ({ aseq = snap.sseq; aprev = snap.sprev }) expected a os s tail;
  append_each_after_compact h show enc_op pay apply genesis s0 rs n snap tail a PZero os s

(* ---- no lost update ---- *)

(* PREMISE, named — AN APPEND MOVES THE HEAD: a run of one or more records chained from a head ends at
   a different head. A lemma-valued parameter, as `hash_injective` is, never an `assume`. It is a
   property of the hash over the record payload — no record's hash, nor any later one's in the same
   run, is the head the run was chained from — and production's hash makes it an assumption, not a
   fact: it fails for a hash that ignores its payload and returns its predecessor, and under it the
   second writer of `cas_no_lost_update` lands. No other theorem in this section spends it. *)
[@@ noextract_to "FSharp"]
let append_moves_the_head (#op: eqtype) (h: string -> string -> string) (show: pos -> string) (enc_op: op -> string)
  : Type =
  prev: string -> i: pos -> cs: list (cstep op) ->
  Lemma (requires Cons? cs) (ensures ~(last_hash prev (build_chain h show enc_op prev i cs) == prev))

(* The steps one actor's batch is. *)
let rec batch_steps (#op: eqtype) (a: string) (os: list op) : Tot (list (cstep op)) (decreases os) =
  match os with
  | [] -> []
  | o :: t -> { cactor = a; cop = o } :: batch_steps a t

(* The records `chainOps` adds are the chain `append` mints from the tip. *)
let rec chain_ops_builds
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (a: string)
  (at: anchor)
  (i: pos)
  (os: list op)
  (s: st)
  : Lemma
    (ensures
      (match chain_ops apply h show enc_op a at i os s with
       | Chained _ added -> added == build_chain h show enc_op at.aprev at.aseq (batch_steps a os)
       | RefusedAt _ _ -> True))
    (decreases os) =
  match os with
  | [] -> ()
  | o :: t ->
    (match apply o s with
     | Refused _ -> ()
     | Applied s' ->
       let r = append_rec h show enc_op at.aprev at.aseq a o in
       chain_ops_builds apply h show enc_op a ({ aseq = PSucc at.aseq; aprev = r.rhash }) (PSucc i) t s')

(* A batch that lands one or more records leaves the stream at a different head. *)
let landing_moves_the_head
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (moves: append_moves_the_head h show enc_op)
  (from: anchor)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (rs: list (record op))
  : Lemma
    (requires Cons? os)
    (ensures
      (match append_many_if_from apply h show enc_op from expected a os s rs with
       | CasOk l -> ~(last_hash from.aprev l.lrecords == last_hash from.aprev rs)
       | _ -> True)) =
  tip_reads_the_head from rs;
  let at = tip from rs in
  chain_ops_builds apply h show enc_op a at PZero os s;
  match chain_ops apply h show enc_op a at PZero os s with
  | RefusedAt _ _ -> ()
  | Chained _ added ->
    last_hash_app from.aprev rs added;
    moves at.aprev at.aseq (batch_steps a os)

(* THEOREM `cas-no-lost-update`. Two writers read ONE head `h0` of one stream. Whichever lands a
   non-empty batch first, the second — a batch of any ops, the empty batch included, or the single
   verb — is refused `StaleHead h0 actual`, `actual` the head the first left, and so chains nothing
   over it. Stated for both orders. Given `append_moves_the_head`. *)
let cas_no_lost_update
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (moves: append_moves_the_head h show enc_op)
  (from: anchor)
  (rs: list (record op))
  (a1: string)
  (os1: list op)
  (s1: st)
  (a2: string)
  (os2: list op)
  (s2: st)
  (o2: op)
  : Lemma
    (requires Cons? os1)
    (ensures
      (let h0 = last_hash from.aprev rs in
       match append_many_if_from apply h show enc_op from h0 a1 os1 s1 rs with
       | CasOk l1 ->
         append_many_if_from apply h show enc_op from h0 a2 os2 s2 l1.lrecords ==
         StaleHead h0 (last_hash from.aprev l1.lrecords) /\
         append_if_from apply h show enc_op from h0 a2 o2 s2 l1.lrecords ==
         StaleHead h0 (last_hash from.aprev l1.lrecords)
       | _ -> True)) =
  let h0 = last_hash from.aprev rs in
  landing_moves_the_head apply h show enc_op moves from h0 a1 os1 s1 rs;
  match append_many_if_from apply h show enc_op from h0 a1 os1 s1 rs with
  | CasOk l1 ->
    cas_append_many apply h show enc_op from h0 a2 os2 s2 l1.lrecords;
    cas_append apply h show enc_op from h0 a2 o2 s2 l1.lrecords
  | _ -> ()

(* The same, in either order: of two writers from one head, the one that lands second is refused. *)
let cas_no_lost_update_either_order
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (moves: append_moves_the_head h show enc_op)
  (from: anchor)
  (rs: list (record op))
  (a1: string)
  (os1: list op)
  (s1: st)
  (a2: string)
  (os2: list op)
  (s2: st)
  : Lemma
    (requires Cons? os1 /\ Cons? os2)
    (ensures
      (let h0 = last_hash from.aprev rs in
       (match append_many_if_from apply h show enc_op from h0 a1 os1 s1 rs with
        | CasOk l1 -> StaleHead? (append_many_if_from apply h show enc_op from h0 a2 os2 s2 l1.lrecords)
        | _ -> True) /\
       (match append_many_if_from apply h show enc_op from h0 a2 os2 s2 rs with
        | CasOk l2 -> StaleHead? (append_many_if_from apply h show enc_op from h0 a1 os1 s1 l2.lrecords)
        | _ -> True))) =
  (match os2 with
   | o2 :: _ -> cas_no_lost_update apply h show enc_op moves from rs a1 os1 s1 a2 os2 s2 o2);
  (match os1 with
   | o1 :: _ -> cas_no_lost_update apply h show enc_op moves from rs a2 os2 s2 a1 os1 s1 o1)

(* ---- the idempotent append ---- *)

let rec kmem_kfind (k: string) (idx: list kentry)
  : Lemma (ensures kmem k idx == Found? (kfind k idx)) (decreases idx) =
  match idx with
  | [] -> ()
  | _ :: t -> kmem_kfind k t

let rec kfind_snoc (k: string) (idx: list kentry) (e: kentry)
  : Lemma
    (ensures
      kfind k (snoc idx e) == (match kfind k idx with
                               | Found x -> Found x
                               | Missing -> if e.kkey = k then Found e else Missing))
    (decreases idx) =
  match idx with
  | [] -> ()
  | _ :: t -> kfind_snoc k t e

(* A fresh key's index over the records a batch added, keying every one of them by the key, is the
   key bound to the first of them: `index_onto` with every op projected to the key. *)
let rec index_onto_one_key (#op: eqtype) (key: string) (idx: list kentry) (rs: list (record op))
  : Lemma (requires kmem key idx) (ensures index_onto (fun (_: op) -> Found key) idx rs == idx) (decreases rs) =
  match rs with
  | [] -> ()
  | _ :: t -> index_onto_one_key key idx t

(* THEOREM `idempotent-append-converges`. Of `appendManyIdempotentIf` (`appendManyIdempotentIfTo`):
   a key the index holds is `Duplicate` naming its entry, under every head and for every batch,
   reducer, state and stream; a fresh key is the compare-and-append, and when it lands non-empty the
   returned index binds the key to the batch's FIRST record — the record at the head's sequence,
   linked to the head — leaves every other key's entry as it was, and is the first-wins rebuild of
   the records the batch added with every op keyed by the key. So a retry of the landed batch under
   the returned index is `Duplicate` of that entry, whatever the head has become. *)
let idempotent_append_converges
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  : Lemma
    (ensures
      (match kfind key idx with
       | Found e -> append_many_idempotent_if_from apply h show enc_op from key expected a os s idx rs == CasOk (Duplicate e)
       | Missing ->
         append_many_idempotent_if_from apply h show enc_op from key expected a os s idx rs ==
         (match append_many_if_from apply h show enc_op from expected a os s rs with
          | CasOk l -> CasOk (Appended l.lstate l.lrecords (index_batch key l.ladded idx))
          | StaleHead x y -> StaleHead x y
          | Domain e -> Domain e) /\
         (match append_many_if_from apply h show enc_op from expected a os s rs with
          | CasOk l ->
            index_batch key l.ladded idx == index_onto (fun (_: op) -> Found key) idx l.ladded /\
            (forall (k: string). ~(k = key) ==> kfind k (index_batch key l.ladded idx) == kfind k idx) /\
            (match l.ladded with
             | [] -> index_batch key l.ladded idx == idx
             | r :: _ ->
               r.rseq == padd from.aseq (plen rs) /\ r.rprev == last_hash from.aprev rs /\
               kfind key (index_batch key l.ladded idx) == Found (Mkkentry key r.rseq r.rhash))
          | _ -> True))) =
  kmem_kfind key idx;
  match kfind key idx with
  | Found _ -> ()
  | Missing ->
    tip_reads_the_head from rs;
    let at = tip from rs in
    (match chain_ops apply h show enc_op a at PZero os s with
     | RefusedAt _ _ -> ()
     | Chained _ added ->
       (match added with
        | [] -> ()
        | r :: t ->
          let e = Mkkentry key r.rseq r.rhash in
          kfind_snoc key idx e;
          let aux (k: string) : Lemma (~(k = key) ==> kfind k (snoc idx e) == kfind k idx) = kfind_snoc k idx e in
          FStar.Classical.forall_intro aux;
          kmem_kfind key (snoc idx e);
          index_onto_one_key key (snoc idx e) t;
          chain_ops_builds apply h show enc_op a at PZero os s))

(* The retry, stated as the caller meets it: after a fresh key landed a non-empty batch, the same key
   under the returned index is `Duplicate` of the batch's first record, for every head, batch,
   reducer, state and stream the retry is made against. *)
let idempotent_retry_converges
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (expected: string)
  (a: string)
  (os: list op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  (expected': string)
  (a': string)
  (os': list op)
  (s': st)
  (rs': list (record op))
  : Lemma
    (requires kfind key idx == Missing)
    (ensures
      (match append_many_idempotent_if_from apply h show enc_op from key expected a os s idx rs with
       | CasOk (Appended _ _ idx1) ->
         (match kfind key idx1 with
          | Found e ->
            append_many_idempotent_if_from apply h show enc_op from key expected' a' os' s' idx1 rs' ==
            CasOk (Duplicate e)
          | Missing -> idx1 == idx)
       | _ -> True)) =
  idempotent_append_converges apply h show enc_op from key expected a os s idx rs;
  match append_many_idempotent_if_from apply h show enc_op from key expected a os s idx rs with
  | CasOk (Appended _ _ idx1) -> idempotent_append_converges apply h show enc_op from key expected' a' os' s' idx1 rs'
  | _ -> ()

(* The single keyed verb is the batch of one, and the keyed append with no head to compare is the
   keyed compare-and-append at the stream's own head. *)
let idempotent_single_is_batch_of_one
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (h: string -> string -> string)
  (show: pos -> string)
  (enc_op: op -> string)
  (from: anchor)
  (key: string)
  (expected: string)
  (a: string)
  (o: op)
  (s: st)
  (idx: list kentry)
  (rs: list (record op))
  : Lemma
    (ensures
      append_many_idempotent_if_from apply h show enc_op from key expected a [o] s idx rs ==
      (match append_idempotent_if_from apply h show enc_op from key expected a o s idx rs with
       | CasOk x -> CasOk x
       | StaleHead x y -> StaleHead x y
       | Domain e -> Domain (AtIndex PZero e)) /\
      (match append_idempotent_if_from apply h show enc_op from key (last_hash from.aprev rs) a o s idx rs with
       | CasOk x -> append_idempotent_from apply h show enc_op from key a o s idx rs == Applied x
       | Domain e -> append_idempotent_from apply h show enc_op from key a o s idx rs == Refused e
       | StaleHead _ _ -> False)) =
  cas_batch_of_one apply h show enc_op from expected a o s rs;
  tip_reads_the_head from rs

(* ---- total replay ---- *)

(* PREMISE of `total_witness_replays`, the theorem's own hypothesis rather than an assumption: the
   witness's `Apply` never refuses. A lemma-valued parameter. *)
[@@ noextract_to "FSharp"]
let never_refuses (#op: eqtype) (#st: Type0) (#rej: Type0) (apply: op -> st -> applied st rej) : Type =
  o: op -> s: st -> Lemma (ensures Applied? (apply o s))

(* The state a reducer that never refuses answers (its refusal arm unreachable under the premise). *)
let total_step (#op: eqtype) (#st: Type0) (#rej: Type0) (apply: op -> st -> applied st rej) (o: op) (s: st) : Tot st =
  match apply o s with
  | Applied s' -> s'
  | Refused _ -> s

(* The left fold of a step over a stream's ops, in order. *)
let rec fold_ops (#op: eqtype) (#st: Type0) (f: op -> st -> st) (s: st) (rs: list (record op))
  : Tot st (decreases rs) =
  match rs with
  | [] -> s
  | r :: t -> fold_ops f (f r.rop s) t

let rec replay_go_total
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (nr: never_refuses apply)
  (i: pos)
  (s: st)
  (rs: list (record op))
  : Lemma (ensures replay_go apply i s rs == Replayed (fold_ops (total_step apply) s rs)) (decreases rs) =
  match rs with
  | [] -> ()
  | r :: t ->
    nr r.rop s;
    replay_go_total apply nr (PSucc i) (total_step apply r.rop s) t

(* THEOREM `total-witness-replays`. For a witness whose `Apply` never refuses, `replay` of EVERY
   stream answers a state, and that state is the left fold of the reducer over the stream's ops — no
   hypothesis on the chain, the hash or the stream's provenance: replay does not read them. The same
   of `replayFrom` over a snapshot and any tail. *)
let total_witness_replays
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (apply: op -> st -> applied st rej)
  (nr: never_refuses apply)
  (s0: st)
  (rs: list (record op))
  (snap: snapshot st)
  (tail: list (record op))
  : Lemma
    (ensures
      replay apply s0 rs == Replayed (fold_ops (total_step apply) s0 rs) /\
      replay_from apply snap tail == Replayed (fold_ops (total_step apply) snap.sstate tail)) =
  replay_go_total apply nr PZero s0 rs;
  replay_go_total apply nr PZero snap.sstate tail

(* With it, every in-range compaction of such a stream succeeds, its snapshot holding the fold of the
   prefix. *)
let total_witness_compacts
  (#op: eqtype)
  (#st: Type0)
  (#rej: Type0)
  (h: string -> string -> string)
  (show: pos -> string)
  (pay: pos -> st -> string)
  (apply: op -> st -> applied st rej)
  (nr: never_refuses apply)
  (genesis: string)
  (s0: st)
  (rs: list (record op))
  (n: pos)
  : Lemma
    (requires within n rs)
    (ensures
      (let s = fold_ops (total_step apply) s0 (take n rs) in
       let prev = hash_at_boundary genesis n rs in
       compact h show pay apply genesis s0 rs n ==
       Compacted ({ sseq = n; sstate = s; sprev = prev; shash = h prev (pay n s) }) (drop n rs))) =
  replay_go_total apply nr PZero s0 (take n rs)

(* ======================================================================================
   TWINS (Phase 309) — the extractor premise, sampled at this model. What a twin is, why it
   is here and how the list is evaluated are `Twin`'s (Phase 504), which every model opens.
   ====================================================================================== *)

let twin_show (p:pos) : Tot string = match p with | PZero -> "0" | PSucc _ -> "n"

let twin_h (p e:string) : Tot string = p ^ "/" ^ e

let twin_enc (o:string) : Tot string = o

let twin_le (x y:string) : Tot bool = x = "a" || y = "b"

let twin_chain : list (record string) =
  build_chain twin_h twin_show twin_enc "" PZero [ { cactor = "A"; cop = "x" }; { cactor = "B"; cop = "y" } ]

let twin_tampered : list (record string) =
  match record_at twin_chain (PSucc PZero) with
  | Found r -> replace_at twin_chain (PSucc PZero) ({ r with rop = "z" })
  | Missing -> twin_chain

let twin_apply (o: string) (s: string) : Tot (applied string string) =
  if o = "bad" then Refused o else Applied (s ^ o)

let twin_at : anchor = { aseq = PZero; aprev = "" }

let twin_index : list kentry = kadd [] "k" PZero "h0"

let twins : list twin = [
  { tname = "join-comma-joins";
    tholds = (fun () -> join_comma [ "a"; "b"; "c" ] = "a,b,c") };
  { tname = "first-absent-names-the-missing-parent";
    tholds = (fun () -> first_absent [ "k" ] [ "k"; "p" ] = Found "p") };
  { tname = "verify-chain-accepts-an-appended-chain";
    tholds = (fun () -> verify_chain twin_h twin_show twin_enc "" twin_chain = true) };
  { tname = "verify-chain-refuses-an-op-tamper";
    tholds = (fun () -> verify_chain twin_h twin_show twin_enc "" twin_tampered = false) };
  { tname = "first-break-finds-nothing-in-an-intact-dag";
    tholds = (fun () ->
      first_break twin_h twin_enc (fun _ _ -> true)
        [ { ekey = "/A|x"; enode = { dparents = []; dactor = "A"; dop = "x" } } ]
      = Missing) };
  { tname = "first-break-names-a-tampered-node";
    tholds = (fun () ->
      first_break twin_h twin_enc (fun _ _ -> true)
        [ { ekey = "bad"; enode = { dparents = []; dactor = "A"; dop = "x" } } ]
      = Found ({ bnode = "bad"; breason = "content-id mismatch (tampered node)"; bexpected = "/A|x"; bgot = "bad" })) };
  { tname = "merge-all-parents-dedups-and-sorts";
    tholds = (fun () -> merge_all_parents twin_le [ "b"; "a"; "b" ] = [ "a"; "b" ]) };
  { tname = "merge-all-id-is-set-determined";
    tholds = (fun () ->
      merge_all_id twin_h twin_enc twin_le [ "b"; "a" ] "A" "x"
      = merge_all_id twin_h twin_enc twin_le [ "a"; "b"; "a" ] "A" "x") };
  { tname = "append-if-refuses-a-stale-head-naming-both";
    tholds = (fun () ->
      append_if_from twin_apply twin_h twin_show twin_enc twin_at "stale" "A" "z" "" twin_chain
      = StaleHead "stale" (last_hash "" twin_chain)) };
  { tname = "append-if-at-the-head-appends";
    tholds = (fun () ->
      append_if_from twin_apply twin_h twin_show twin_enc twin_at (last_hash "" twin_chain) "A" "z" "" twin_chain
      = CasOk ({ lstate = "z"; lrecords = append_full twin_h twin_show twin_enc "" twin_chain "A" "z";
                 ladded = [ append_rec twin_h twin_show twin_enc (last_hash "" twin_chain) (plen twin_chain) "A" "z" ] })) };
  { tname = "append-many-if-refused-part-way-keeps-nothing";
    tholds = (fun () ->
      append_many_if_from twin_apply twin_h twin_show twin_enc twin_at (last_hash "" twin_chain) "A" [ "z"; "bad"; "w" ] "" twin_chain
      = Domain (AtIndex (PSucc PZero) "bad")) };
  { tname = "append-many-if-of-no-ops-at-the-head-changes-nothing";
    tholds = (fun () ->
      append_many_if_from twin_apply twin_h twin_show twin_enc twin_at (last_hash "" twin_chain) "A" [] "s" twin_chain
      = CasOk ({ lstate = "s"; lrecords = twin_chain; ladded = [] })) };
  { tname = "a-held-key-is-its-entry-under-any-head";
    tholds = (fun () ->
      append_many_idempotent_if_from twin_apply twin_h twin_show twin_enc twin_at "k" "stale" "A" [ "bad" ] "" twin_index twin_chain
      = CasOk (Duplicate (Mkkentry "k" PZero "h0"))) };
  { tname = "a-never-refusing-replay-is-the-fold";
    tholds = (fun () ->
      replay (fun (o: string) (s: string) -> Applied #string #string (s ^ o)) "" twin_chain = Replayed "xy") } ]

let _ = assert_norm (twins_hold twins == true)
