(*
   FootprintIn — the two theorems about Fuaran.Core's base-aware footprint (fuaran-core Phase
   500): `footprint_in_sound` and `footprint_in_refines`, over the model `TreeOps.fst` section 24
   gives of `Ops.footprintIn` — and, in section 12 (Phase 676), the same two at every policy, a
   grammar and references, over the policy engine modelled there.

   WHAT IS PROVED, AND WHAT IS NOT. The ladder states both, once: the rows of `../proofs.json`
   whose `evidence.model` is this file, each with its `statement` and its `boundary`. `README.md`
   renders them in this model's section.

   HOW TO READ IT. Everything is over `TreeOps`'s definitions, opened, and section 12's own;
   `Preservation` is cited qualified, for the id-uniqueness invariant at intermediate states, as
   `Arbitrate.fst` cites it, and for the per-node view section 12 reads.
   Proof-only: nothing here is extracted, and the differential against production is the section
   24 model's, in `ProofOracle.TreeOpsTests`. Section 12's engine has no oracle: production is held
   to it by the configured sweeps and laws of `FootprintInTests` and `Conformance.footprintLaws`.

   Apache-2.0, like everything beside it.
*)
module FootprintIn

open Twin
open ListAlgebra
open DagFold
open TreeOps

(* Opens TreeOps and DagFold, so every membership pattern those two declare is live at every
   query here — the reason their own entries give for pruning. *)
#set-options "--ext context_pruning"

(* ======================================================================================
   1. The model's own small facts.
   ====================================================================================== *)

(* An operation with no relocation and no rewrite in it is footprinted purely, at every tree and
   whatever the threading meets: the base-aware arms resolve nothing for an insert or a reorder. *)
let rec no_reloc_fp_in (t:tree) (o:op)
  : Lemma (requires no_reloc o) (ensures op_fp_in t o == op_fp o) (decreases o)
  = match o with
    | Batch os -> no_reloc_fp_in_all t os
    | _ -> ()
and no_reloc_fp_in_all (t:tree) (os:list op)
  : Lemma (requires no_reloc_all os) (ensures fp_in_all t os == fp_all os) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      no_reloc_fp_in t o;
      (match apply o t with
       | Ok t' -> no_reloc_fp_in_all t' r
       | Error _ -> ())

(* An inert operation's base-aware footprint is empty, as its pure one is. *)
let rec inert_fp_in (t:tree) (o:op)
  : Lemma (requires inert o) (ensures op_fp_in t o == empty_fp) (decreases o)
  = match o with
    | Batch os -> inert_fp_in_all t os
    | _ -> ()
and inert_fp_in_all (t:tree) (os:list op)
  : Lemma (requires inert_all os) (ensures fp_in_all t os == empty_fp) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      inert_fp_in t o;
      inert_is_identity o t;
      inert_fp_in_all t r

(* Nothing interferes with the empty footprint. *)
let independent_empty_right (f:footprint)
  : Lemma (ensures independent f empty_fp)
  = inter_nil_iff f.content_writes empty_fp.content_writes;
    inter_nil_iff f.content_writes empty_fp.reads;
    inter_nil_iff empty_fp.content_writes f.reads;
    inter_nil_iff f.structure_writes empty_fp.structure_writes;
    inter_nil_iff f.slot_writes empty_fp.slot_writes;
    inter_nil_iff f.slot_writes empty_fp.slot_reads;
    inter_nil_iff f.slot_reads empty_fp.slot_writes;
    inter_nil_iff (nodes f.slot_writes) empty_fp.content_writes;
    inter_nil_iff (child_slots f.structure_writes) (union empty_fp.slot_writes empty_fp.slot_reads);
    inter_nil_iff (union f.slot_writes f.slot_reads) (child_slots empty_fp.structure_writes);
    inter_nil_iff (nodes f.slot_reads) empty_fp.content_writes;
    inter_nil_iff (nodes empty_fp.slot_writes) f.content_writes;
    inter_nil_iff (child_slots empty_fp.structure_writes) (union f.slot_writes f.slot_reads);
    inter_nil_iff (union empty_fp.slot_writes empty_fp.slot_reads) (child_slots f.structure_writes);
    inter_nil_iff (nodes empty_fp.slot_reads) f.content_writes

let independent_empty_left (f:footprint)
  : Lemma (ensures independent empty_fp f)
  = independent_empty_right f; independent_sym f empty_fp

(* The clauses of `independent` the pair facts below read, each contradicted by one shared id. A
   fact that goes through these two needs no unfolding of `independent`, whose slot clauses are the
   cost of a query that carries it, so the facts drop its definition from their context. *)
let clash_structure (f g:footprint) (x:string)
  : Lemma (requires mem x f.structure_writes /\ mem x g.structure_writes) (ensures not (independent f g))
  = inter_nil_iff f.structure_writes g.structure_writes

let clash_content (f g:footprint) (x:string)
  : Lemma (requires (mem x f.content_writes /\ (mem x g.reads \/ mem x g.content_writes))
                    \/ (mem x g.content_writes /\ mem x f.reads))
          (ensures not (independent f g))
  = inter_nil_iff f.content_writes g.reads;
    inter_nil_iff f.content_writes g.content_writes;
    inter_nil_iff g.content_writes f.reads

(* ======================================================================================
   2. REFINEMENT — a pair the pure footprint frees, the base-aware footprint frees.

      Section 8's elimination, run the other way. A pure-independent pair either has no
      relocating side — then neither side carries a remove, a move or a rewrite, and the
      base-aware footprint of each IS its pure footprint — or has one, and then the other side is
      inert (`relocating_forces_inert`), its base-aware footprint is empty, and nothing interferes
      with the empty footprint.
   ====================================================================================== *)

let footprint_in_refines (t:tree) (a b:op)
  : Lemma (requires independent (op_fp a) (op_fp b))
          (ensures independent (op_fp_in t a) (op_fp_in t b))
  = if relocating a then begin
      relocating_forces_inert a b;
      inert_fp_in t b;
      independent_empty_right (op_fp_in t a)
    end
    else if relocating b then begin
      independent_sym (op_fp a) (op_fp b);
      relocating_forces_inert b a;
      inert_fp_in t a;
      independent_empty_left (op_fp_in t b)
    end
    else begin
      relocating_iff_not_no_reloc a;
      relocating_iff_not_no_reloc b;
      no_reloc_fp_in t a;
      no_reloc_fp_in t b
    end

(* The same at the script level — what `Dag.conflictsIn` reads against `Dag.conflicts`: two
   scripts whose pure footprints are independent have independent base-aware footprints, each
   threaded from the base. *)
let footprint_in_refines_scripts (t:tree) (a b:list op)
  : Lemma (requires independent (fp_all a) (fp_all b))
          (ensures independent (fp_in_all t a) (fp_in_all t b))
  = footprint_in_refines t (Batch a) (Batch b)

(* ======================================================================================
   3. THE ACCEPTANCE, stated outright — the two cases the phase is for.
   ====================================================================================== *)

(* Two in-place rewrites of DIFFERENT present nodes are independent under the base-aware
   footprint, wherever the two nodes sit: each records a read and a content-write of its own
   target and nothing else. (The pure footprint refuses every such pair: each carries an
   unknown-parent write, and the other writes structure.) *)
let two_updates_independent (t:tree) (n m:tree)
  : Lemma (requires has_id (tid_of n) t /\ has_id (tid_of m) t /\ tid_of n <> tid_of m)
          (ensures independent (op_fp_in t (UpdateNode n)) (op_fp_in t (UpdateNode m))
                   /\ not (independent (op_fp (UpdateNode n)) (op_fp (UpdateNode m))))
  = let x = tid_of n in
    let y = tid_of m in
    let fa = op_fp_in t (UpdateNode n) in
    let fb = op_fp_in t (UpdateNode m) in
    inter_nil_iff fa.content_writes fb.content_writes;
    inter_nil_iff fa.content_writes fb.reads;
    inter_nil_iff fb.content_writes fa.reads;
    inter_nil_iff fa.structure_writes fb.structure_writes;
    inter_nil_iff fa.slot_writes fb.slot_writes;
    inter_nil_iff fa.slot_writes fb.slot_reads;
    inter_nil_iff fa.slot_reads fb.slot_writes;
    inter_nil_iff (nodes fa.slot_writes) fb.content_writes;
    inter_nil_iff (child_slots fa.structure_writes) (union fb.slot_writes fb.slot_reads);
    inter_nil_iff (union fa.slot_writes fa.slot_reads) (child_slots fb.structure_writes);
    inter_nil_iff (nodes fa.slot_reads) fb.content_writes;
    inter_nil_iff (nodes fb.slot_writes) fa.content_writes;
    inter_nil_iff (child_slots fb.structure_writes) (union fa.slot_writes fa.slot_reads);
    inter_nil_iff (union fb.slot_writes fb.slot_reads) (child_slots fa.structure_writes);
    inter_nil_iff (nodes fb.slot_reads) fa.content_writes

(* An in-place rewrite of a node inside the subtree a concurrent removal destroys is REFUSED: the
   removal content-writes every id of that subtree, and the rewrite reads its target. *)
let update_under_removal_refused (t:tree) (n:tree) (x:string) (sub:tree) (p:string)
  : Lemma (requires find_in x t == Some sub /\ parent_of x t == Some p
                    /\ has_id (tid_of n) t /\ mem (tid_of n) (ids sub))
          (ensures not (independent (op_fp_in t (UpdateNode n)) (op_fp_in t (RemoveNode x))))
  = let fa = op_fp_in t (UpdateNode n) in
    let fb = op_fp_in t (RemoveNode x) in
    inter_nil_iff fb.content_writes fa.reads

(* ======================================================================================
   4. THE IN-PLACE FRAGMENT — inserts, reorders, rewrites and batches of them.

      The pairs the base-aware footprint frees inside this fragment are the six that carry an
      `UpdateNode`, every one of which the pure footprint refused. None is closed by a footprint
      clause: a rewrite commutes with another rewrite of a different node, with an insert whose
      subtree does not carry its target, and with any reorder, and the three facts are proved on
      the tree. The insert/reorder pairs are section 12's, since the base-aware footprint of an
      insert or a reorder IS its pure footprint.
   ====================================================================================== *)

let rec in_place (o:op) : Tot bool (decreases o) =
  match o with
  | RemoveNode _ -> false
  | MoveNode _ _ -> false
  | Batch os -> in_place_all os
  | _ -> true
and in_place_all (os:list op) : Tot bool (decreases os) =
  match os with
  | [] -> true
  | o :: r -> in_place o && in_place_all r

(* ---- the tree facts: a rewrite commutes with a rewrite, an insert and a reorder ---- *)

let rec upd_all_app (x k:string) (l m:list tree)
  : Lemma (ensures upd_all x k (app l m) == app (upd_all x k l) (upd_all x k m))
  = match l with
    | [] -> ()
    | _ :: r -> upd_all_app x k r m

let rec upd_upd_comm (x k1 y k2:string) (t:tree)
  : Lemma (requires x <> y) (ensures upd x k1 (upd y k2 t) == upd y k2 (upd x k1 t)) (decreases t)
  = match t with TNode _ _ cs -> upd_upd_comm_all x k1 y k2 cs
and upd_upd_comm_all (x k1 y k2:string) (ts:list tree)
  : Lemma (requires x <> y) (ensures upd_all x k1 (upd_all y k2 ts) == upd_all y k2 (upd_all x k1 ts))
          (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> upd_upd_comm x k1 y k2 t; upd_upd_comm_all x k1 y k2 r

let rec upd_ins_comm (x k p:string) (n:tree) (t:tree)
  : Lemma (requires not (mem x (ids n)))
          (ensures upd x k (ins p n t) == ins p n (upd x k t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      upd_ins_comm_all x k p n cs;
      if i = p then begin
        upd_all_app x k (ins_all p n cs) [n];
        Preservation.upd_absent x k n
      end
      else ()
and upd_ins_comm_all (x k p:string) (n:tree) (ts:list tree)
  : Lemma (requires not (mem x (ids n)))
          (ensures upd_all x k (ins_all p n ts) == ins_all p n (upd_all x k ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> upd_ins_comm x k p n t; upd_ins_comm_all x k p n r

let rec kid_ids_upd_all (x k:string) (ts:list tree)
  : Lemma (ensures kid_ids (upd_all x k ts) == kid_ids ts)
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> kid_ids_upd_all x k r)

let rec pick_last_upd (y x k:string) (ts:list tree)
  : Lemma (ensures pick_last y (upd_all x k ts) == (match pick_last y ts with
                                                    | Some m -> Some (upd x k m)
                                                    | None -> None))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> pick_last_upd y x k r)

let rec arrange_upd (o:list string) (x k:string) (ts:list tree)
  : Lemma (ensures arrange o (upd_all x k ts) == upd_all x k (arrange o ts))
  = match o with
    | [] -> ()
    | y :: rest -> pick_last_upd y x k ts; arrange_upd rest x k ts

let rec upd_reorder_comm (x k p:string) (o:list string) (t:tree)
  : Lemma (ensures upd x k (reorder_at p o t) == reorder_at p o (upd x k t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      upd_reorder_comm_all x k p o cs;
      if i = p then arrange_upd o x k (reorder_all p o cs) else ()
and upd_reorder_comm_all (x k p:string) (o:list string) (ts:list tree)
  : Lemma (ensures upd_all x k (reorder_all p o ts) == reorder_all p o (upd_all x k ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> upd_reorder_comm x k p o t; upd_reorder_comm_all x k p o r

(* `find_in` through a rewrite: the node found is the rewritten one. *)
let rec find_upd (y x k:string) (t:tree)
  : Lemma (ensures find_in y (upd x k t) == (match find_in y t with
                                             | None -> None
                                             | Some m -> Some (upd x k m))) (decreases t)
  = match t with
    | TNode i _ cs -> if i = y then () else find_upd_all y x k cs
and find_upd_all (y x k:string) (ts:list tree)
  : Lemma (ensures find_all y (upd_all x k ts) == (match find_all y ts with
                                                   | None -> None
                                                   | Some m -> Some (upd x k m))) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> find_upd y x k t; (match find_in y t with Some _ -> () | None -> find_upd_all y x k r)

(* ---- the shape the lift threads: the diamond, and the footprints' stability across it ---- *)

(* `wstep` with one clause more: when both operations apply, each one's base-aware footprint at
   the tree the OTHER leaves is its footprint at `t`. The pure lift never needed this, because the
   pure footprint is a function of the op alone; here it is what lets the fold read every footprint
   once, at the base, and stand on it at every state it reaches. *)
let wstep_in (a b:op) (t:tree) : prop =
  wstep a b t /\
  (match apply a t, apply b t with
   | Ok ta, Ok tb -> op_fp_in ta b == op_fp_in t b /\ op_fp_in tb a == op_fp_in t a
   | _, _ -> True)

let wstep_in_sym (a b:op) (t:tree)
  : Lemma (requires wstep_in a b t) (ensures wstep_in b a t)
  = wstep_sym a b t

(* A present rewrite's footprint; an absent one's is the pure footprint, which carries an
   unknown-parent write and is independent of nothing that writes structure. *)
let update_fp_in (t:tree) (n:tree)
  : Lemma (ensures op_fp_in t (UpdateNode n) ==
                   (if has_id (tid_of n) t
                    then { reads = [tid_of n]; structure_writes = []; content_writes = [tid_of n];
                           unknown_parent_writes = []; slot_reads = []; slot_writes = [] }
                    else op_fp (UpdateNode n)))
  = ()

(* ---- CASE U/U: two rewrites of different nodes ---- *)

let update_update_in (n m:tree) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (UpdateNode n)) (op_fp_in t (UpdateNode m)))
          (ensures wstep_in (UpdateNode n) (UpdateNode m) t)
  = let x = tid_of n in
    let y = tid_of m in
    update_fp_in t n;
    update_fp_in t m;
    if has_id x t && has_id y t then begin
      inter_nil_iff [x] [y];
      Preservation.ids_upd x (kind_of n) t;
      Preservation.ids_upd y (kind_of m) t;
      find_in_some_iff x t;
      find_in_some_iff y t;
      find_in_some_iff y (upd x (kind_of n) t);
      find_in_some_iff x (upd y (kind_of m) t);
      upd_upd_comm x (kind_of n) y (kind_of m) t
    end
    else (find_in_some_iff x t; find_in_some_iff y t)

(* ---- CASE U/I: a rewrite beside an insert whose subtree does not carry its target ---- *)

let update_insert_in (n:tree) (p:string) (g:tree) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (UpdateNode n)) (op_fp_in t (InsertChild p g)))
          (ensures wstep_in (UpdateNode n) (InsertChild p g) t)
  = let x = tid_of n in
    let k = kind_of n in
    update_fp_in t n;
    if has_id x t then begin
      inter_nil_iff [x] (p :: ids g);
      if Ok? (apply (InsertChild p g) t) then begin
        ids_ins_mem x p g t;
        find_in_some_iff x t;
        find_in_some_iff x (ins p g t);
        Preservation.ids_upd x k t;
        first_dup_none_iff g t;
        first_dup_none_iff g (upd x k t);
        upd_ins_comm x k p g t
      end
      else ()
    end
    else find_in_some_iff x t

(* ---- CASE U/O: a rewrite beside any reorder ---- *)

let update_reorder_in (n:tree) (p:string) (o:list string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (UpdateNode n)) (op_fp_in t (ReorderChildren p o)))
          (ensures wstep_in (UpdateNode n) (ReorderChildren p o) t)
  = let x = tid_of n in
    let k = kind_of n in
    update_fp_in t n;
    if has_id x t then begin
      if Ok? (apply (ReorderChildren p o) t) then begin
        find_upd p x k t;
        (match find_in p t with
         | Some m -> (match m with TNode _ _ cs -> kid_ids_upd_all x k cs)
         | None -> ());
        wf_reorder_ok p o t;
        ids_reorder_mem x p o t;
        find_in_some_iff x t;
        find_in_some_iff x (reorder_at p o t);
        upd_reorder_comm x k p o t
      end
      else ()
    end
    else find_in_some_iff x t

(* ---- every leaf pair of the fragment ---- *)

let in_place_leaf_in (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ in_place a /\ in_place b
                    /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t)
  = match a, b with
    | UpdateNode n, UpdateNode m -> update_update_in n m t
    | UpdateNode n, InsertChild p g -> update_insert_in n p g t
    | InsertChild p g, UpdateNode n ->
      independent_sym (op_fp_in t a) (op_fp_in t b);
      update_insert_in n p g t;
      wstep_in_sym b a t
    | UpdateNode n, ReorderChildren p o -> update_reorder_in n p o t
    | ReorderChildren p o, UpdateNode n ->
      independent_sym (op_fp_in t a) (op_fp_in t b);
      update_reorder_in n p o t;
      wstep_in_sym b a t
    | InsertChild p1 n1, InsertChild p2 n2 -> ins_ins_step p1 n1 p2 n2 t
    | InsertChild p1 n1, ReorderChildren p2 o2 -> ins_reorder_step p1 n1 p2 o2 t
    | ReorderChildren p2 o2, InsertChild p1 n1 ->
      independent_sym (op_fp a) (op_fp b);
      ins_reorder_step p1 n1 p2 o2 t;
      wstep_sym b a t
    | ReorderChildren p1 o1, ReorderChildren p2 o2 -> reorder_reorder_step p1 o1 p2 o2 t

(* ======================================================================================
   5. THE LIFT — the in-place fragment's diamond along a batch's script, and its theorem.

      Section 20 of `TreeOps.fst`, with one more fact threaded: the base-aware footprint of the
      operation that stands still is the same at every state the script reaches (`wstep_in`'s
      second clause), which is what lets the independence read at `t` be read at `t1`, `t2`, …
      without being recomputed. Each step rests on `Preservation.apply_preserves_wf` for the
      id-uniqueness invariant at the intermediate state, as `Arbitrate.fst` does.
   ====================================================================================== *)

(* A batch's base-aware footprint, one step unfolded, when its head applies. *)
let fp_in_cons (t:tree) (o:op) (r:list op) (t1:tree)
  : Lemma (requires apply o t == Ok t1)
          (ensures op_fp_in t (Batch (o :: r)) == union_fp (op_fp_in t o) (op_fp_in t1 (Batch r)))
  = ()

(* ---- move 2: a LEAF of the fragment against anything in it, lifting on the right ---- *)

let rec leaf_vs_any_in (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ in_place a /\ in_place b
                    /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases b)
  = match b with
    | Batch os -> leaf_vs_script_in a os t
    | _ -> in_place_leaf_in a b t
and leaf_vs_script_in (a:op) (os:list op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ in_place a /\ in_place_all os
                    /\ independent (op_fp_in t a) (op_fp_in t (Batch os)))
          (ensures wstep_in a (Batch os) t) (decreases os)
  = match os with
    | [] -> ()
    | b1 :: bs ->
      (match apply b1 t with
       | Error _ -> ()
       | Ok t1 ->
         fp_in_cons t b1 bs t1;
         independent_union_right (op_fp_in t a) (op_fp_in t b1) (op_fp_in t1 (Batch bs));
         leaf_vs_any_in a b1 t;
         Preservation.apply_preserves_wf b1 t;
         (match apply a t with
          | Error _ -> ()
          | Ok ta ->
            (* a applies at t1 (the diamond with b1), with the footprint it had at t *)
            leaf_vs_script_in a bs t1;
            (match apply (Batch bs) t1 with
             | Error _ -> ()
             | Ok tb ->
               (match apply b1 ta with
                | Ok ta1 -> fp_in_cons ta b1 bs ta1
                | Error _ -> ()))))

(* Phase 625 — the refused-script branch of the lifts below, proved in a context of its own: a
   script whose head applies and whose tail refuses is refused, and a refused operation steps
   with anything. Stated apart because the lift's own context, which carries two `independent`
   facts, outgrew the query that used to re-derive it inline. *)
let batch_refused_by_tail (o:op) (r:list op) (t to:tree)
  : Lemma (requires apply o t == Ok to /\ Error? (apply (Batch r) to))
          (ensures Error? (apply (Batch (o :: r)) t))
  = ()

let wstep_in_of_refused (a b:op) (t:tree)
  : Lemma (requires Error? (apply a t)) (ensures wstep_in a b t)
  = ()

(* … and the branch where everything applies, from the two steps the lift has already proved:
   the head against `b` at `t`, and the tail against `b` where the head lands. *)
let batch_step_in (o:op) (r:list op) (b:op) (t to tb ta tb1:tree)
  : Lemma (requires wf t /\ wf to /\ apply o t == Ok to /\ apply b t == Ok tb
                    /\ apply (Batch r) to == Ok ta /\ apply o tb == Ok tb1
                    /\ wstep_in o b t /\ wstep_in (Batch r) b to)
          (ensures wstep_in (Batch (o :: r)) b t)
  = fp_in_cons t o r to;
    fp_in_cons tb o r tb1

(* ---- move 3: anything in the fragment against anything in it, lifting on the left ---- *)

(* Phase 625 — `independent` grew a child-list clause, and this lift's context carries two
   instances of it; the query is given the room the wider definition costs. *)
#push-options "--z3rlimit 100"
let rec any_vs_any_in (a b:op) (t:tree)
  : Lemma (requires wf t /\ in_place a /\ in_place b /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases a)
  = match a with
    | Batch os -> script_vs_any_in os b t
    | _ -> leaf_vs_any_in a b t
and script_vs_any_in (os:list op) (b:op) (t:tree)
  : Lemma (requires wf t /\ in_place_all os /\ in_place b
                    /\ independent (op_fp_in t (Batch os)) (op_fp_in t b))
          (ensures wstep_in (Batch os) b t) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      (match apply o t with
       | Error _ -> ()
       | Ok to ->
         fp_in_cons t o r to;
         independent_union_left (op_fp_in t o) (op_fp_in to (Batch r)) (op_fp_in t b);
         any_vs_any_in o b t;
         Preservation.apply_preserves_wf o t;
         (match apply b t with
          | Error _ -> ()
          | Ok tb ->
            script_vs_any_in r b to;
            (match apply (Batch r) to with
             | Error _ ->
               batch_refused_by_tail o r t to;
               wstep_in_of_refused (Batch os) b t
             | Ok ta ->
               (match apply o tb with
                | Ok tb1 -> batch_step_in o r b t to tb ta tb1
                | Error _ -> ()))))
#pop-options

(* ---- THE THEOREM over the in-place fragment (section 8 restates it over everything but a move) ----

   Every pair of in-place operations — inserts, reorders, rewrites and batches of them — whose
   base-aware footprints at `t` are independent commutes at `t`, in the shape
   `tree_independence_diamond` has, and each one's footprint is unchanged by the other. *)
let footprint_in_sound_in_place (a b:op) (t:tree)
  : Lemma (requires wf t /\ in_place a /\ in_place b /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep a b t)
  = any_vs_any_in a b t

(* The script form — what `Dag.conflictsIn` reads: two in-place scripts whose threaded footprints
   are independent at `t` apply in either order from `t` and reach the same tree. *)
let footprint_in_sound_in_place_scripts (a b:list op) (t:tree)
  : Lemma (requires wf t /\ in_place_all a /\ in_place_all b
                    /\ independent (fp_in_all t a) (fp_in_all t b))
          (ensures wstep (Batch a) (Batch b) t)
  = footprint_in_sound_in_place (Batch a) (Batch b) t

(* And the stability the N-lane fold stands on: after one of two independent in-place
   operations applies, the other's footprint — and so its independence from a third — is what it
   was at `t`. *)
let footprint_in_stable_in_place (a b:op) (t:tree) (ta:tree)
  : Lemma (requires wf t /\ in_place a /\ in_place b /\ independent (op_fp_in t a) (op_fp_in t b)
                    /\ apply a t == Ok ta /\ Ok? (apply b t))
          (ensures op_fp_in ta b == op_fp_in t b)
  = any_vs_any_in a b t

(* ======================================================================================
   6. THE REMOVE FAMILY — the tree facts a removal's pairs stand on.

      Unlike a rewrite, a removal changes the id set, so the facts come in two kinds: the
      commutations, which hold unconditionally because every edit preserves a node's id and so
      commutes with `drop_kid` list by list; and what a removal leaves in place — every id outside
      the destroyed subtree, found at the same node (its own subtree edited), under the same
      parent — which need id uniqueness.
   ====================================================================================== *)

(* ---- `drop_kid` commutes with every per-node edit, since none of them moves a node's id ---- *)

let rec drop_kid_rem_all (x pid y:string) (ts:list tree)
  : Lemma (ensures drop_kid x (rem_all pid y ts) == rem_all pid y (drop_kid x ts))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> drop_kid_rem_all x pid y r)

let rec drop_kid_ins_all (x q:string) (n:tree) (ts:list tree)
  : Lemma (ensures drop_kid x (ins_all q n ts) == ins_all q n (drop_kid x ts))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> drop_kid_ins_all x q n r)

let rec drop_kid_reorder_all (x q:string) (o:list string) (ts:list tree)
  : Lemma (ensures drop_kid x (reorder_all q o ts) == reorder_all q o (drop_kid x ts))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> drop_kid_reorder_all x q o r)

let rec drop_kid_upd_all (x y k:string) (ts:list tree)
  : Lemma (ensures drop_kid x (upd_all y k ts) == upd_all y k (drop_kid x ts))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> drop_kid_upd_all x y k r)

let rec rem_all_app (pid x:string) (l m:list tree)
  : Lemma (ensures rem_all pid x (app l m) == app (rem_all pid x l) (rem_all pid x m))
  = match l with
    | [] -> ()
    | _ :: r -> rem_all_app pid x r m

let rec pick_last_rem (y pid x:string) (ts:list tree)
  : Lemma (ensures pick_last y (rem_all pid x ts) == (match pick_last y ts with
                                                      | Some m -> Some (rem_at pid x m)
                                                      | None -> None))
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> pick_last_rem y pid x r)

let rec arrange_rem (o:list string) (pid x:string) (ts:list tree)
  : Lemma (ensures arrange o (rem_all pid x ts) == rem_all pid x (arrange o ts))
  = match o with
    | [] -> ()
    | y :: rest -> pick_last_rem y pid x ts; arrange_rem rest pid x ts

(* ---- the commutations ---- *)

let rec rem_rem_comm (p1 x1 p2 x2:string) (t:tree)
  : Lemma (requires p1 <> p2)
          (ensures rem_at p1 x1 (rem_at p2 x2 t) == rem_at p2 x2 (rem_at p1 x1 t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      rem_rem_comm_all p1 x1 p2 x2 cs;
      if i = p1 then drop_kid_rem_all x1 p2 x2 (rem_all p1 x1 cs)
      else if i = p2 then drop_kid_rem_all x2 p1 x1 (rem_all p2 x2 cs)
      else ()
and rem_rem_comm_all (p1 x1 p2 x2:string) (ts:list tree)
  : Lemma (requires p1 <> p2)
          (ensures rem_all p1 x1 (rem_all p2 x2 ts) == rem_all p2 x2 (rem_all p1 x1 ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> rem_rem_comm p1 x1 p2 x2 t; rem_rem_comm_all p1 x1 p2 x2 r

let rec ins_rem_comm (q:string) (n:tree) (pid x:string) (t:tree)
  : Lemma (requires q <> pid /\ not (mem pid (ids n)))
          (ensures ins q n (rem_at pid x t) == rem_at pid x (ins q n t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      ins_rem_comm_all q n pid x cs;
      if i = q then (rem_all_app pid x (ins_all q n cs) [n]; Preservation.rem_absent pid x n)
      else if i = pid then drop_kid_ins_all x q n (rem_all pid x cs)
      else ()
and ins_rem_comm_all (q:string) (n:tree) (pid x:string) (ts:list tree)
  : Lemma (requires q <> pid /\ not (mem pid (ids n)))
          (ensures ins_all q n (rem_all pid x ts) == rem_all pid x (ins_all q n ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> ins_rem_comm q n pid x t; ins_rem_comm_all q n pid x r

let rec reorder_rem_comm (q:string) (o:list string) (pid x:string) (t:tree)
  : Lemma (requires q <> pid)
          (ensures reorder_at q o (rem_at pid x t) == rem_at pid x (reorder_at q o t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      reorder_rem_comm_all q o pid x cs;
      if i = q then arrange_rem o pid x (reorder_all q o cs)
      else if i = pid then drop_kid_reorder_all x q o (rem_all pid x cs)
      else ()
and reorder_rem_comm_all (q:string) (o:list string) (pid x:string) (ts:list tree)
  : Lemma (requires q <> pid)
          (ensures reorder_all q o (rem_all pid x ts) == rem_all pid x (reorder_all q o ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> reorder_rem_comm q o pid x t; reorder_rem_comm_all q o pid x r

let rec upd_rem_comm (y k pid x:string) (t:tree)
  : Lemma (ensures upd y k (rem_at pid x t) == rem_at pid x (upd y k t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      upd_rem_comm_all y k pid x cs;
      if i = pid then drop_kid_upd_all x y k (rem_all pid x cs) else ()
and upd_rem_comm_all (y k pid x:string) (ts:list tree)
  : Lemma (ensures upd_all y k (rem_all pid x ts) == rem_all pid x (upd_all y k ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> upd_rem_comm y k pid x t; upd_rem_comm_all y k pid x r

(* ---- what a removal leaves in place, under id uniqueness ---- *)

(* The children of the source parent, after the drop: under `wf` exactly one child carries `x`,
   it is the subtree `find_in` answers with, and dropping it is dropping that one element. *)
let rec find_all_drop (y x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ has_kid x ts /\ find_all x ts == Some sub /\ not (mem y (ids sub)))
          (ensures find_all y (drop_kid x ts) == find_all y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      if tid_of t = x then begin
        (* t is the subtree: y is not in it, so the search passes over it either way *)
        Preservation.find_in_self x t;
        find_in_some_iff y t;
        (* and no later sibling carries x *)
        inter_nil_iff (ids t) (ids_all r);
        drop_kid_absent x r
      end
      else begin
        find_in_some_iff x t;
        if mem x (ids t) then begin
          (* the kid is below t? no: has_kid says a CHILD carries x, and t does not, so x is in a
             later sibling — but wf says t and r share no id, so x is not in t *)
          inter_nil_iff (ids t) (ids_all r);
          has_kid_is_mem x r;
          kid_ids_sub x r
        end
        else find_all_drop y x r sub
      end
and drop_kid_absent (x:string) (ts:list tree)
  : Lemma (requires not (mem x (ids_all ts))) (ensures drop_kid x ts == ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> tid_in_ids t; drop_kid_absent x r

(* ======================================================================================
   7. WHAT A REMOVAL LEAVES IN PLACE, and what an insert and a reorder leave in place — the
      facts under id uniqueness: every id outside the destroyed subtree is still there, found at
      the same node (its own subtree edited), under the same parent; an insert elsewhere and a
      reorder anywhere change nobody's parent.
   ====================================================================================== *)

let rec has_kid_drop (y x:string) (ts:list tree)
  : Lemma (requires y <> x) (ensures has_kid y (drop_kid x ts) == has_kid y ts)
  = match ts with
    | [] -> ()
    | t :: r -> has_kid_drop y x r

let rec has_kid_rem_all (y pid x:string) (ts:list tree)
  : Lemma (ensures has_kid y (rem_all pid x ts) == has_kid y ts)
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> has_kid_rem_all y pid x r)

let rec has_kid_ins_all (y q:string) (n:tree) (ts:list tree)
  : Lemma (ensures has_kid y (ins_all q n ts) == has_kid y ts)
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> has_kid_ins_all y q n r)

let rec has_kid_app_last (y:string) (ts:list tree) (n:tree)
  : Lemma (requires tid_of n <> y) (ensures has_kid y (app ts [n]) == has_kid y ts)
  = match ts with
    | [] -> ()
    | _ :: r -> has_kid_app_last y r n

let rec parent_all_app_last (y:string) (ts:list tree) (n:tree)
  : Lemma (requires not (mem y (ids n))) (ensures parent_all y (app ts [n]) == parent_all y ts)
  = match ts with
    | [] -> Preservation.parent_absent y n
    | t :: r -> (match parent_of y t with Some _ -> () | None -> parent_all_app_last y r n)

(* ---- the source parent's children lose exactly one subtree ---- *)

let rec ids_drop_keeps (y x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ has_kid x ts /\ find_all x ts == Some sub
                    /\ mem y (ids_all ts) /\ not (mem y (ids sub)))
          (ensures mem y (ids_all (drop_kid x ts))) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      if tid_of t = x then begin
        Preservation.find_in_self x t;
        inter_nil_iff (ids t) (ids_all r);
        drop_kid_absent x r
      end
      else begin
        find_in_some_iff x t;
        if mem x (ids t) then (inter_nil_iff (ids t) (ids_all r); has_kid_is_mem x r; kid_ids_sub x r)
        else if mem y (ids t) then ()
        else ids_drop_keeps y x r sub
      end

let rec parent_all_drop (y x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ has_kid x ts /\ find_all x ts == Some sub /\ not (mem y (ids sub)))
          (ensures parent_all y (drop_kid x ts) == parent_all y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      if tid_of t = x then begin
        Preservation.find_in_self x t;
        Preservation.parent_absent y t;
        inter_nil_iff (ids t) (ids_all r);
        drop_kid_absent x r
      end
      else begin
        find_in_some_iff x t;
        if mem x (ids t) then (inter_nil_iff (ids t) (ids_all r); has_kid_is_mem x r; kid_ids_sub x r)
        else parent_all_drop y x r sub
      end

(* ---- every id outside the destroyed subtree survives a removal ---- *)

let rec rem_keeps_id (y pid x:string) (t:tree) (sub:tree)
  : Lemma (requires wf t /\ tid_of t <> x /\ find_in x t == Some sub /\ parent_of x t == Some pid
                    /\ mem y (ids t) /\ not (mem y (ids sub)))
          (ensures mem y (ids (rem_at pid x t))) (decreases t)
  = match t with
    | TNode i _ cs ->
      if has_kid x cs then begin
        Preservation.rem_all_absent pid x cs;
        if i = y then () else ids_drop_keeps y x cs sub
      end
      else begin
        Preservation.parent_all_mem x cs pid;
        if i = y then () else rem_keeps_id_all y pid x cs sub
      end
and rem_keeps_id_all (y pid x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ not (has_kid x ts) /\ find_all x ts == Some sub
                    /\ parent_all x ts == Some pid /\ mem y (ids_all ts) /\ not (mem y (ids sub)))
          (ensures mem y (ids_all (rem_all pid x ts))) (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r ->
      find_in_some_iff x c;
      if mem x (ids c) then begin
        Preservation.parent_exists x c;
        parent_of_ids x pid c;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_all_absent pid x r;
        if mem y (ids c) then rem_keeps_id y pid x c sub else ()
      end
      else begin
        Preservation.parent_absent x c;
        Preservation.parent_all_mem x r pid;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_absent pid x c;
        if mem y (ids c) then () else rem_keeps_id_all y pid x r sub
      end

(* ---- and keeps its parent ---- *)

let rec parent_rem (y pid x:string) (t:tree) (sub:tree)
  : Lemma (requires wf t /\ tid_of t <> x /\ find_in x t == Some sub /\ parent_of x t == Some pid
                    /\ not (mem y (ids sub)))
          (ensures parent_of y (rem_at pid x t) == parent_of y t) (decreases t)
  = find_in_id x t sub;
    match t with
    | TNode i _ cs ->
      if has_kid x cs then begin
        Preservation.rem_all_absent pid x cs;
        has_kid_drop y x cs;
        if has_kid y cs then () else parent_all_drop y x cs sub
      end
      else begin
        Preservation.parent_all_mem x cs pid;
        has_kid_rem_all y pid x cs;
        if has_kid y cs then () else parent_rem_all y pid x cs sub
      end
and parent_rem_all (y pid x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ not (has_kid x ts) /\ find_all x ts == Some sub
                    /\ parent_all x ts == Some pid /\ not (mem y (ids sub)))
          (ensures parent_all y (rem_all pid x ts) == parent_all y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r ->
      find_in_some_iff x c;
      if mem x (ids c) then begin
        Preservation.parent_exists x c;
        parent_of_ids x pid c;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_all_absent pid x r;
        parent_rem y pid x c sub
      end
      else begin
        Preservation.parent_absent x c;
        Preservation.parent_all_mem x r pid;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_absent pid x c;
        parent_rem_all y pid x r sub
      end

(* ---- an insert elsewhere changes nobody's parent ---- *)

let rec parent_ins (y q:string) (n:tree) (t:tree)
  : Lemma (requires not (mem y (ids n))) (ensures parent_of y (ins q n t) == parent_of y t) (decreases t)
  = match t with
    | TNode i _ cs ->
      parent_ins_all y q n cs;
      has_kid_ins_all y q n cs;
      if i = q then begin
        tid_in_ids n;
        has_kid_app_last y (ins_all q n cs) n;
        parent_all_app_last y (ins_all q n cs) n
      end
      else ()
and parent_ins_all (y q:string) (n:tree) (ts:list tree)
  : Lemma (requires not (mem y (ids n))) (ensures parent_all y (ins_all q n ts) == parent_all y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> parent_ins y q n t; parent_ins_all y q n r

(* ---- and a reorder changes nobody's parent ---- *)

(* Under uniqueness, with no child rooted at `y`, the parent is found in the one child that holds
   `y` — so the list's order does not matter. *)
let rec parent_all_locate (y:string) (ts:list tree)
  : Lemma (requires wf_all ts /\ not (has_kid y ts))
          (ensures parent_all y ts == (match locate y ts with None -> None | Some c -> parent_of y c))
          (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      if mem y (ids t) then Preservation.parent_exists y t
      else (Preservation.parent_absent y t; parent_all_locate y r)

let parent_all_order_free (y:string) (l1 l2:list tree)
  : Lemma (requires wf_all l1 /\ wf_all l2 /\ not (has_kid y l1) /\ not (has_kid y l2)
                    /\ (forall (c:tree). mem c l1 == mem c l2))
          (ensures parent_all y l1 == parent_all y l2)
  = parent_all_locate y l1;
    parent_all_locate y l2;
    wf_all_holder_unique y l1;
    locate_order_free y l1 l2

let rec parent_reorder (y q:string) (o:list string) (t:tree)
  : Lemma (requires wf t /\ reorder_ok q o t)
          (ensures parent_of y (reorder_at q o t) == parent_of y t) (decreases t)
  = match t with
    | TNode i _ cs ->
      parent_reorder_all y q o cs;
      let cs' = reorder_all q o cs in
      has_kid_reorder_all y q o cs;
      if i = q then begin
        (* the children are the same set in another order *)
        reorder_all_wf q o cs;
        kid_ids_reorder_all q o cs;
        wf_all_kid_ids_no_dups cs';
        same_multiset_mem (kid_ids cs') o;
        arrange_elems o cs';
        Preservation.arrange_kid_ids o cs';
        has_kid_is_mem y (arrange o cs');
        has_kid_is_mem y cs';
        if has_kid y cs' then ()
        else begin
          same_multiset_no_dups (kid_ids cs') o;
          arrange_wf_all o cs';
          parent_all_order_free y (arrange o cs') cs'
        end
      end
      else ()
and parent_reorder_all (y q:string) (o:list string) (ts:list tree)
  : Lemma (requires wf_all ts /\ reorder_ok_all q o ts)
          (ensures parent_all y (reorder_all q o ts) == parent_all y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> parent_reorder y q o t; parent_reorder_all y q o r
and has_kid_reorder_all (y q:string) (o:list string) (ts:list tree)
  : Lemma (ensures has_kid y (reorder_all q o ts) == has_kid y ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> (match t with TNode _ _ _ -> has_kid_reorder_all y q o r)
and reorder_all_wf (q:string) (o:list string) (ts:list tree)
  : Lemma (requires wf_all ts /\ reorder_ok_all q o ts) (ensures wf_all (reorder_all q o ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      reorder_wf q o t;
      reorder_all_wf q o r;
      ids_reorder_mem_fa q o t;
      ids_reorder_mem_all_fa q o r;
      inter_nil_iff (ids t) (ids_all r);
      inter_nil_iff (ids (reorder_at q o t)) (ids_all (reorder_all q o r))

(* ======================================================================================
   8. THE REMOVE PAIRS — a removal beside a removal at another parent, an insert elsewhere, a
      reorder elsewhere and any rewrite, each in `wstep_in`'s shape; then the fragment widened
      to everything but a move (`no_move`), and the lift and the theorem restated over it.
   ====================================================================================== *)

(* A present removal's footprint, and an absent one's. *)
let remove_fp_in (t:tree) (x:string)
  : Lemma (ensures op_fp_in t (RemoveNode x) ==
                   (match find_in x t, parent_of x t with
                    | Some sub, Some p ->
                      { reads = [x; p]; structure_writes = [p]; content_writes = ids sub;
                        unknown_parent_writes = []; slot_reads = []; slot_writes = [] }
                    | _, _ -> op_fp (RemoveNode x)))
  = ()

(* ---- CASE R/R ---- *)

#push-options "--using_facts_from '* -DagFold.independent'"
let remove_remove_facts (x1:string) (t s1:tree) (p1:string) (x2:string) (s2:tree) (p2:string)
  : Lemma (requires find_in x1 t == Some s1 /\ parent_of x1 t == Some p1
                    /\ find_in x2 t == Some s2 /\ parent_of x2 t == Some p2
                    /\ independent (op_fp_in t (RemoveNode x1)) (op_fp_in t (RemoveNode x2)))
          (ensures p1 <> p2 /\ (forall (y:string). not (mem y (ids s1) && mem y (ids s2)))
                   /\ not (mem x2 (ids s1)) /\ not (mem p2 (ids s1))
                   /\ not (mem x1 (ids s2)) /\ not (mem p1 (ids s2)))
  = let fa = op_fp_in t (RemoveNode x1) in
    let fb = op_fp_in t (RemoveNode x2) in
    remove_fp_in t x1;
    remove_fp_in t x2;
    let clash = FStar.Classical.move_requires (clash_content fa fb) in
    FStar.Classical.move_requires (clash_structure fa fb) p1;
    FStar.Classical.forall_intro clash

let remove_remove_in (x1 x2:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (RemoveNode x1)) (op_fp_in t (RemoveNode x2)))
          (ensures wstep_in (RemoveNode x1) (RemoveNode x2) t)
  = if Ok? (apply (RemoveNode x1) t) && Ok? (apply (RemoveNode x2) t) then begin
      find_in_some_iff x1 t; find_in_some_iff x2 t;
      match find_in x1 t, parent_of x1 t, find_in x2 t, parent_of x2 t with
      | Some s1, Some p1, Some s2, Some p2 ->
        remove_remove_facts x1 t s1 p1 x2 s2 p2;
        find_in_id x1 t s1; find_in_id x2 t s2;
        tid_in_ids s1; tid_in_ids s2;
        rem_keeps_id x2 p1 x1 t s1;
        parent_rem x2 p1 x1 t s1;
        Preservation.find_rem x2 p1 x1 t;
        Preservation.rem_absent p1 x1 s2;
        Preservation.tid_rem p1 x1 t;
        rem_keeps_id x1 p2 x2 t s2;
        parent_rem x1 p2 x2 t s2;
        Preservation.find_rem x1 p2 x2 t;
        Preservation.rem_absent p2 x2 s1;
        Preservation.tid_rem p2 x2 t;
        rem_rem_comm p1 x1 p2 x2 t
      | _ -> ()
    end
    else ()
#pop-options

(* ---- CASE I/R ---- *)

let insert_remove_in (q:string) (n:tree) (x:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (InsertChild q n)) (op_fp_in t (RemoveNode x)))
          (ensures wstep_in (InsertChild q n) (RemoveNode x) t)
  = if Ok? (apply (InsertChild q n) t) && Ok? (apply (RemoveNode x) t) then begin
      match find_in x t, parent_of x t with
      | Some sub, Some p ->
        inter_nil_iff (q :: ids n) (ids sub);
        inter_nil_iff (ids n) [x; p];
        inter_nil_iff [q] [p];
        find_in_id x t sub; tid_in_ids sub;
        first_dup_none_iff n t;
        inter_nil_iff (ids n) (ids t);
        let tr = rem_at p x t in
        rem_keeps_id q p x t sub;
        Preservation.ids_rem_sub_fa p x t;
        inter_nil_iff (ids n) (ids tr);
        first_dup_none_iff n tr;
        ids_ins_mem x q n t;
        parent_ins x q n t;
        find_ins x q n t;
        ins_absent q n sub;
        ins_rem_comm q n p x t
      | _ -> ()
    end
    else ()

(* ---- CASE O/R ---- *)

let reorder_remove_in (q:string) (o:list string) (x:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (ReorderChildren q o)) (op_fp_in t (RemoveNode x)))
          (ensures wstep_in (ReorderChildren q o) (RemoveNode x) t)
  = if Ok? (apply (ReorderChildren q o) t) && Ok? (apply (RemoveNode x) t) then begin
      match find_in x t, parent_of x t, find_in q t with
      | Some sub, Some p, Some m ->
        inter_nil_iff (q :: o) (ids sub);
        inter_nil_iff [q] [p];
        find_in_id x t sub; tid_in_ids sub; find_in_id q t m;
        find_in_some_iff q t;
        wf_reorder_ok q o t;
        rem_keeps_id q p x t sub;
        Preservation.find_rem q p x t;
        (match m with TNode _ _ cs -> Preservation.kid_ids_rem_all p x cs);
        Preservation.tid_rem p x t;
        tid_reorder q o t;
        ids_reorder_mem x q o t;
        parent_reorder x q o t;
        find_reorder x q o t;
        reorder_absent q o sub;
        reorder_rem_comm q o p x t
      | _ -> ()
    end
    else ()

(* ---- CASE U/R ---- *)

let update_remove_in (n:tree) (x:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (UpdateNode n)) (op_fp_in t (RemoveNode x)))
          (ensures wstep_in (UpdateNode n) (RemoveNode x) t)
  = let y = tid_of n in
    let k = kind_of n in
    update_fp_in t n;
    find_in_some_iff y t;
    if not (has_id y t) then ()
    else if not (Ok? (apply (RemoveNode x) t)) then ()
    else begin
      find_in_some_iff x t;
      match find_in x t, parent_of x t with
      | Some sub, Some p ->
        inter_nil_iff [y] (ids sub);
        inter_nil_iff [y] [x; p];
        find_in_id x t sub; tid_in_ids sub;
        rem_keeps_id y p x t sub;
        find_in_some_iff y (rem_at p x t);
        Preservation.tid_rem p x t;
        Preservation.tid_upd y k t;
        Preservation.ids_upd y k t;
        Preservation.parent_upd x y k t;
        Preservation.find_upd x y k t;
        Preservation.upd_absent y k sub;
        upd_rem_comm y k p x t
      | _ -> ()
    end

(* ---- the fragment widened: everything but a move ---- *)

let rec no_move (o:op) : Tot bool (decreases o) =
  match o with
  | MoveNode _ _ -> false
  | Batch os -> no_move_all os
  | _ -> true
and no_move_all (os:list op) : Tot bool (decreases os) =
  match os with
  | [] -> true
  | o :: r -> no_move o && no_move_all r

let rec in_place_no_move (o:op)
  : Lemma (requires in_place o) (ensures no_move o) (decreases o)
  = match o with
    | Batch os -> in_place_no_move_all os
    | _ -> ()
and in_place_no_move_all (os:list op)
  : Lemma (requires in_place_all os) (ensures no_move_all os) (decreases os)
  = match os with
    | [] -> ()
    | o :: r -> in_place_no_move o; in_place_no_move_all r

(* ---- every leaf pair of the widened fragment ---- *)

let no_move_leaf_in (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ no_move a /\ no_move b
                    /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t)
  = match a, b with
    | RemoveNode x1, RemoveNode x2 -> remove_remove_in x1 x2 t
    | InsertChild q n, RemoveNode x -> insert_remove_in q n x t
    | RemoveNode x, InsertChild q n ->
      independent_sym (op_fp_in t a) (op_fp_in t b); insert_remove_in q n x t; wstep_in_sym b a t
    | ReorderChildren q o, RemoveNode x -> reorder_remove_in q o x t
    | RemoveNode x, ReorderChildren q o ->
      independent_sym (op_fp_in t a) (op_fp_in t b); reorder_remove_in q o x t; wstep_in_sym b a t
    | UpdateNode n, RemoveNode x -> update_remove_in n x t
    | RemoveNode x, UpdateNode n ->
      independent_sym (op_fp_in t a) (op_fp_in t b); update_remove_in n x t; wstep_in_sym b a t
    | _, _ -> in_place_leaf_in a b t

(* ---- the lift again, over the widened fragment ---- *)

let rec leaf_vs_any_nm (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ no_move a /\ no_move b
                    /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases b)
  = match b with
    | Batch os -> leaf_vs_script_nm a os t
    | _ -> no_move_leaf_in a b t
and leaf_vs_script_nm (a:op) (os:list op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ no_move a /\ no_move_all os
                    /\ independent (op_fp_in t a) (op_fp_in t (Batch os)))
          (ensures wstep_in a (Batch os) t) (decreases os)
  = match os with
    | [] -> ()
    | b1 :: bs ->
      (match apply b1 t with
       | Error _ -> ()
       | Ok t1 ->
         fp_in_cons t b1 bs t1;
         independent_union_right (op_fp_in t a) (op_fp_in t b1) (op_fp_in t1 (Batch bs));
         leaf_vs_any_nm a b1 t;
         Preservation.apply_preserves_wf b1 t;
         (match apply a t with
          | Error _ -> ()
          | Ok ta ->
            leaf_vs_script_nm a bs t1;
            (match apply (Batch bs) t1 with
             | Error _ -> ()
             | Ok tb ->
               (match apply b1 ta with
                | Ok ta1 -> fp_in_cons ta b1 bs ta1
                | Error _ -> ()))))

(* Phase 625 — the same room and the same two steps as the in-place lift above. *)
#push-options "--z3rlimit 100"
let rec any_vs_any_nm (a b:op) (t:tree)
  : Lemma (requires wf t /\ no_move a /\ no_move b /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases a)
  = match a with
    | Batch os -> script_vs_any_nm os b t
    | _ -> leaf_vs_any_nm a b t
and script_vs_any_nm (os:list op) (b:op) (t:tree)
  : Lemma (requires wf t /\ no_move_all os /\ no_move b
                    /\ independent (op_fp_in t (Batch os)) (op_fp_in t b))
          (ensures wstep_in (Batch os) b t) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      (match apply o t with
       | Error _ -> ()
       | Ok to ->
         fp_in_cons t o r to;
         independent_union_left (op_fp_in t o) (op_fp_in to (Batch r)) (op_fp_in t b);
         any_vs_any_nm o b t;
         Preservation.apply_preserves_wf o t;
         (match apply b t with
          | Error _ -> ()
          | Ok tb ->
            script_vs_any_nm r b to;
            (match apply (Batch r) to with
             | Error _ ->
               batch_refused_by_tail o r t to;
               wstep_in_of_refused (Batch os) b t
             | Ok ta ->
               (match apply o tb with
                | Ok tb1 -> batch_step_in o r b t to tb ta tb1
                | Error _ -> ()))))
#pop-options

(* ---- THE THEOREM over everything but a move (section 11 restates it over every operation) ---- *)

let footprint_in_sound_no_move (a b:op) (t:tree)
  : Lemma (requires wf t /\ no_move a /\ no_move b /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep a b t)
  = any_vs_any_nm a b t

let footprint_in_sound_no_move_scripts (a b:list op) (t:tree)
  : Lemma (requires wf t /\ no_move_all a /\ no_move_all b
                    /\ independent (fp_in_all t a) (fp_in_all t b))
          (ensures wstep (Batch a) (Batch b) t)
  = footprint_in_sound_no_move (Batch a) (Batch b) t

let footprint_in_stable_no_move (a b:op) (t:tree) (ta:tree)
  : Lemma (requires wf t /\ no_move a /\ no_move b /\ independent (op_fp_in t a) (op_fp_in t b)
                    /\ apply a t == Ok ta /\ Ok? (apply b t))
          (ensures op_fp_in ta b == op_fp_in t b)
  = any_vs_any_nm a b t

(* ======================================================================================
   9. THE MOVE FAMILY — the tree facts a move's pairs stand on.

      A move is two edits: the removal of the target from its source parent, then the graft of
      the removed subtree under the destination (`ins np sub (rem_at p x t)`). The facts come in
      three kinds: each edit DISTRIBUTES over a graft whose parent is not the edit's own anchor,
      so an edit made after a move is the move of the edit (unconditional, list by list); the
      PATH to a node is unchanged by any edit that does not relocate it, which is what keeps the
      ancestors a move's footprint reads where they were; and what a move leaves in place — every
      id, every node outside the moved subtree found at the same node, every parent but the
      target's — which needs id uniqueness, as section 7's facts did.
   ====================================================================================== *)

(* ---- each edit distributes over a graft at another parent ---- *)

let rec ins_ins_gen (q:string) (g:tree) (np:string) (s:tree) (r:tree)
  : Lemma (requires q <> np /\ not (mem np (ids g)))
          (ensures ins q g (ins np s r) == ins np (ins q g s) (ins q g r)) (decreases r)
  = match r with
    | TNode i _ cs ->
      ins_ins_gen_all q g np s cs;
      if i = np then ins_all_app q g (ins_all np s cs) [s]
      else if i = q then (ins_all_app np (ins q g s) (ins_all q g cs) [g]; ins_absent np (ins q g s) g)
      else ()
and ins_ins_gen_all (q:string) (g:tree) (np:string) (s:tree) (ts:list tree)
  : Lemma (requires q <> np /\ not (mem np (ids g)))
          (ensures ins_all q g (ins_all np s ts) == ins_all np (ins q g s) (ins_all q g ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: rr -> ins_ins_gen q g np s t; ins_ins_gen_all q g np s rr

let rec reorder_ins_gen (q:string) (o:list string) (np:string) (s:tree) (r:tree)
  : Lemma (requires q <> np)
          (ensures reorder_at q o (ins np s r) == ins np (reorder_at q o s) (reorder_at q o r)) (decreases r)
  = match r with
    | TNode i _ cs ->
      reorder_ins_gen_all q o np s cs;
      if i = np then reorder_all_app q o (ins_all np s cs) [s]
      else if i = q then arrange_ins o np (reorder_at q o s) (reorder_all q o cs)
      else ()
and reorder_ins_gen_all (q:string) (o:list string) (np:string) (s:tree) (ts:list tree)
  : Lemma (requires q <> np)
          (ensures reorder_all q o (ins_all np s ts) == ins_all np (reorder_at q o s) (reorder_all q o ts))
          (decreases ts)
  = match ts with
    | [] -> ()
    | t :: rr -> reorder_ins_gen q o np s t; reorder_ins_gen_all q o np s rr

let rec rem_ins_gen (py y:string) (np:string) (s:tree) (r:tree)
  : Lemma (requires py <> np)
          (ensures rem_at py y (ins np s r) == ins np (rem_at py y s) (rem_at py y r)) (decreases r)
  = match r with
    | TNode i _ cs ->
      rem_ins_gen_all py y np s cs;
      if i = np then rem_all_app py y (ins_all np s cs) [s]
      else if i = py then drop_kid_ins_all y np (rem_at py y s) (rem_all py y cs)
      else ()
and rem_ins_gen_all (py y:string) (np:string) (s:tree) (ts:list tree)
  : Lemma (requires py <> np)
          (ensures rem_all py y (ins_all np s ts) == ins_all np (rem_at py y s) (rem_all py y ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: rr -> rem_ins_gen py y np s t; rem_ins_gen_all py y np s rr

let rec upd_ins_gen (y k:string) (np:string) (s:tree) (r:tree)
  : Lemma (ensures upd y k (ins np s r) == ins np (upd y k s) (upd y k r)) (decreases r)
  = match r with
    | TNode i _ cs ->
      upd_ins_gen_all y k np s cs;
      if i = np then upd_all_app y k (ins_all np s cs) [s] else ()
and upd_ins_gen_all (y k:string) (np:string) (s:tree) (ts:list tree)
  : Lemma (ensures upd_all y k (ins_all np s ts) == ins_all np (upd y k s) (upd_all y k ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: rr -> upd_ins_gen y k np s t; upd_ins_gen_all y k np s rr

(* ---- the path to a node: found exactly where the node is, never empty, order-free ---- *)

let rec path_some_iff (z:string) (t:tree)
  : Lemma (ensures Some? (ix_path_walk z t) == mem z (ids t)) (decreases t)
  = match t with TNode i _ cs -> if i = z then () else path_some_iff_all z cs
and path_some_iff_all (z:string) (ts:list tree)
  : Lemma (ensures Some? (ix_path_walk_all z ts) == mem z (ids_all ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_some_iff z t; path_some_iff_all z r

let rec path_cons (z:string) (t:tree)
  : Lemma (ensures (match ix_path_walk z t with Some l -> Cons? l | None -> True)) (decreases t)
  = match t with TNode i _ cs -> if i = z then () else path_cons_all z cs
and path_cons_all (z:string) (ts:list tree)
  : Lemma (ensures (match ix_path_walk_all z ts with Some l -> Cons? l | None -> True)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_cons z t; path_cons_all z r

let rec path_all_app (z:string) (l m:list tree)
  : Lemma (ensures ix_path_walk_all z (app l m) == (match ix_path_walk_all z l with
                                                   | Some p -> Some p
                                                   | None -> ix_path_walk_all z m)) (decreases l)
  = match l with
    | [] -> ()
    | t :: r -> (match ix_path_walk z t with Some _ -> () | None -> path_all_app z r m)

let rec path_all_locate (z:string) (ts:list tree)
  : Lemma (ensures ix_path_walk_all z ts == (match locate z ts with
                                             | None -> None
                                             | Some c -> ix_path_walk z c)) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_some_iff z t; path_all_locate z r

let path_all_order_free (z:string) (l1 l2:list tree)
  : Lemma (requires wf_all l1 /\ (forall (c:tree). mem c l1 == mem c l2))
          (ensures ix_path_walk_all z l1 == ix_path_walk_all z l2)
  = path_all_locate z l1;
    path_all_locate z l2;
    wf_all_holder_unique z l1;
    locate_order_free z l1 l2

(* ---- the path through a rewrite, a graft elsewhere, a removal elsewhere and a reorder ---- *)

let rec path_upd (z y k:string) (t:tree)
  : Lemma (ensures ix_path_walk z (upd y k t) == ix_path_walk z t) (decreases t)
  = match t with TNode _ _ cs -> path_upd_all z y k cs
and path_upd_all (z y k:string) (ts:list tree)
  : Lemma (ensures ix_path_walk_all z (upd_all y k ts) == ix_path_walk_all z ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_upd z y k t; path_upd_all z y k r

let rec path_ins (z q:string) (g:tree) (t:tree)
  : Lemma (requires not (mem z (ids g)))
          (ensures ix_path_walk z (ins q g t) == ix_path_walk z t) (decreases t)
  = match t with
    | TNode i _ cs ->
      path_ins_all z q g cs;
      if i = q then (path_all_app z (ins_all q g cs) [g]; path_some_iff z g) else ()
and path_ins_all (z q:string) (g:tree) (ts:list tree)
  : Lemma (requires not (mem z (ids g)))
          (ensures ix_path_walk_all z (ins_all q g ts) == ix_path_walk_all z ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_ins z q g t; path_ins_all z q g r

let rec path_all_drop (z x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ has_kid x ts /\ find_all x ts == Some sub /\ not (mem z (ids sub)))
          (ensures ix_path_walk_all z (drop_kid x ts) == ix_path_walk_all z ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r ->
      if tid_of t = x then begin
        Preservation.find_in_self x t;
        path_some_iff z t;
        inter_nil_iff (ids t) (ids_all r);
        drop_kid_absent x r
      end
      else begin
        find_in_some_iff x t;
        if mem x (ids t) then (inter_nil_iff (ids t) (ids_all r); has_kid_is_mem x r; kid_ids_sub x r)
        else path_all_drop z x r sub
      end

let rec path_rem (z pid x:string) (t:tree) (sub:tree)
  : Lemma (requires wf t /\ tid_of t <> x /\ find_in x t == Some sub /\ parent_of x t == Some pid
                    /\ not (mem z (ids sub)))
          (ensures ix_path_walk z (rem_at pid x t) == ix_path_walk z t) (decreases t)
  = match t with
    | TNode i _ cs ->
      if has_kid x cs then begin
        Preservation.rem_all_absent pid x cs;
        path_all_drop z x cs sub
      end
      else begin
        Preservation.parent_all_mem x cs pid;
        path_rem_all z pid x cs sub
      end
and path_rem_all (z pid x:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ not (has_kid x ts) /\ find_all x ts == Some sub
                    /\ parent_all x ts == Some pid /\ not (mem z (ids sub)))
          (ensures ix_path_walk_all z (rem_all pid x ts) == ix_path_walk_all z ts) (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r ->
      find_in_some_iff x c;
      if mem x (ids c) then begin
        Preservation.parent_exists x c;
        parent_of_ids x pid c;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_all_absent pid x r;
        path_rem z pid x c sub
      end
      else begin
        Preservation.parent_absent x c;
        Preservation.parent_all_mem x r pid;
        inter_nil_iff (ids c) (ids_all r);
        Preservation.rem_absent pid x c;
        path_rem_all z pid x r sub
      end

let rec path_reorder (z q:string) (o:list string) (t:tree)
  : Lemma (requires wf t /\ reorder_ok q o t)
          (ensures ix_path_walk z (reorder_at q o t) == ix_path_walk z t) (decreases t)
  = match t with
    | TNode i _ cs ->
      path_reorder_all z q o cs;
      if i = q then begin
        let cs' = reorder_all q o cs in
        reorder_all_wf q o cs;
        kid_ids_reorder_all q o cs;
        wf_all_kid_ids_no_dups cs';
        arrange_elems o cs';
        same_multiset_no_dups (kid_ids cs') o;
        arrange_wf_all o cs';
        path_all_order_free z (arrange o cs') cs'
      end
      else ()
and path_reorder_all (z q:string) (o:list string) (ts:list tree)
  : Lemma (requires wf_all ts /\ reorder_ok_all q o ts)
          (ensures ix_path_walk_all z (reorder_all q o ts) == ix_path_walk_all z ts) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> path_reorder z q o t; path_reorder_all z q o r

(* ---- the ancestors of a node BELOW a found subtree include the subtree's root ---- *)

let rec anc_through (x z:string) (t:tree) (sub:tree)
  : Lemma (requires wf t /\ find_in x t == Some sub /\ mem z (ids sub) /\ z <> x)
          (ensures (match ix_path_walk z t with Some l -> mem x (ix_init l) | None -> False)) (decreases t)
  = match t with
    | TNode i _ cs ->
      if i = x then begin
        path_some_iff_all z cs;
        path_cons_all z cs
      end
      else begin
        find_all_sub x z cs sub;
        anc_through_all x z cs sub;
        path_cons_all z cs
      end
and anc_through_all (x z:string) (ts:list tree) (sub:tree)
  : Lemma (requires wf_all ts /\ find_all x ts == Some sub /\ mem z (ids sub) /\ z <> x)
          (ensures (match ix_path_walk_all z ts with Some l -> mem x (ix_init l) | None -> False))
          (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r ->
      (match find_in x c with
       | Some _ -> anc_through x z c sub
       | None ->
         find_all_sub x z r sub;
         inter_nil_iff (ids c) (ids_all r);
         path_some_iff z c;
         anc_through_all x z r sub)

let anc_of_through (x z:string) (t:tree) (sub:tree)
  : Lemma (requires wf t /\ find_in x t == Some sub /\ mem z (ids sub) /\ z <> x)
          (ensures mem x (anc_of z t))
  = anc_through x z t sub

(* ---- a parent is a node one of whose children carries the id (the converse of
   `Preservation.parent_kids`) ---- *)

let rec parent_of_kids (z q:string) (t:tree)
  : Lemma (requires wf t /\ parent_of z t == Some q)
          (ensures mem z (Preservation.kids_at q t)) (decreases t)
  = match t with
    | TNode i _ cs ->
      if has_kid z cs then Preservation.has_kid_mem z cs
      else begin
        Preservation.parent_all_mem z cs q;
        parent_of_kids_all z q cs
      end
and parent_of_kids_all (z q:string) (ts:list tree)
  : Lemma (requires wf_all ts /\ parent_all z ts == Some q)
          (ensures (match find_all q ts with Some n -> mem z (kid_ids (kids_of n)) | None -> False))
          (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r ->
      (match parent_of z c with
       | Some _ -> parent_of_kids z q c; Preservation.parent_of_mem z c q; find_in_some_iff q c
       | None ->
         Preservation.parent_all_mem z r q;
         inter_nil_iff (ids c) (ids_all r);
         find_in_some_iff q c;
         parent_of_kids_all z q r)

(* A reorder accepted at the tree is accepted at every found subtree. *)
let rec reorder_ok_sub (x q:string) (o:list string) (t:tree) (sub:tree)
  : Lemma (requires reorder_ok q o t /\ find_in x t == Some sub) (ensures reorder_ok q o sub) (decreases t)
  = match t with
    | TNode i _ cs -> if i = x then () else reorder_ok_sub_all x q o cs sub
and reorder_ok_sub_all (x q:string) (o:list string) (ts:list tree) (sub:tree)
  : Lemma (requires reorder_ok_all q o ts /\ find_all x ts == Some sub) (ensures reorder_ok q o sub)
          (decreases ts)
  = match ts with
    | [] -> ()
    | c :: r -> (match find_in x c with
                 | Some _ -> reorder_ok_sub x q o c sub
                 | None -> reorder_ok_sub_all x q o r sub)

(* ---- what a move leaves in place ---- *)

(* The premise every fact below shares: the move applies at `t`, with `sub` its subtree and `p`
   its source parent (`Preservation.move_accepted` is the bridge from `apply`). *)
let moves (x np:string) (t:tree) (sub:tree) (p:string) : prop =
  wf t /\ tid_of t <> x /\ find_in x t == Some sub /\ parent_of x t == Some p
  /\ mem np (ids t) /\ not (mem np (ids sub))

let move_applies (x np:string) (t sub:tree) (p:string)
  : Lemma (requires moves x np t sub p)
          (ensures apply (MoveNode x np) t == Ok (ins np sub (rem_at p x t))
                   /\ wf (ins np sub (rem_at p x t))
                   /\ tid_of (ins np sub (rem_at p x t)) == tid_of t)
  = find_in_some_iff x t;
    Preservation.move_accepted x np t;
    Preservation.apply_preserves_wf (MoveNode x np) t;
    tid_ins np sub (rem_at p x t);
    Preservation.tid_rem p x t

(* The source parent is not inside the subtree it parents. *)
let parent_outside (x:string) (t sub:tree) (p:string)
  : Lemma (requires wf t /\ find_in x t == Some sub /\ parent_of x t == Some p)
          (ensures not (mem p (ids sub)))
  = Preservation.rem_keeps_parent p x t;
    Preservation.rem_kills p x t sub

(* The ids of a grafted-and-pruned node come from the node or the graft. *)
let graft_ids (np:string) (s:tree) (p x:string) (m:tree) (y:string)
  : Lemma (requires mem y (ids (ins np s (rem_at p x m)))) (ensures mem y (ids m) \/ mem y (ids s))
  = ids_ins_mem y np s (rem_at p x m);
    Preservation.ids_rem_sub y p x m

(* Every other node is found after the move, with the move applied to its own subtree. *)
let move_find (x np:string) (t sub:tree) (p:string) (z:string) (m:tree)
  : Lemma (requires moves x np t sub p /\ z <> x /\ find_in z t == Some m)
          (ensures find_in z (ins np sub (rem_at p x t)) == Some (ins np sub (rem_at p x m)))
  = let r = rem_at p x t in
    Preservation.rem_wf p x t;
    Preservation.rem_survives np p x t sub;
    find_in_some_iff z t;
    if mem z (ids sub) then begin
      Preservation.rem_kills p x t sub;
      Preservation.find_ins_inside z np sub r;
      Preservation.find_in_trans x z t sub;
      parent_outside x t sub p;
      (if mem p (ids m) then find_in_sub z p sub m else ());
      (if mem np (ids m) then find_in_sub z np sub m else ());
      Preservation.rem_absent p x m;
      ins_absent np sub m
    end
    else begin
      Preservation.rem_survives z p x t sub;
      Preservation.find_rem z p x t;
      find_ins z np sub r
    end

(* Every node but the target keeps its parent. *)
let move_parent (x np:string) (t sub:tree) (p:string) (z:string)
  : Lemma (requires moves x np t sub p /\ z <> x /\ mem z (ids t) /\ tid_of t <> z)
          (ensures parent_of z (ins np sub (rem_at p x t)) == parent_of z t)
  = let tm = ins np sub (rem_at p x t) in
    move_applies x np t sub p;
    Preservation.parent_exists z t;
    match parent_of z t with
    | Some q ->
      parent_of_kids z q t;
      Preservation.parent_of_mem z t q;
      Preservation.move_view x np t p sub q;
      Preservation.drop_id_mem z x (Preservation.kids_at q t);
      mem_app z (Preservation.drop_id x (Preservation.kids_at q t)) (if q = np then [x] else []);
      (match find_in q tm with
       | Some n -> Preservation.parent_kids q z tm n
       | None -> ())
    | None -> ()

(* And the path to a node outside the moved subtree is what it was: the removal keeps it (the
   node is not in the destroyed subtree) and the graft keeps it (the node is not in the graft). *)
let move_path (x np:string) (t sub:tree) (p:string) (z:string)
  : Lemma (requires moves x np t sub p /\ not (mem z (ids sub)))
          (ensures ix_path_walk z (ins np sub (rem_at p x t)) == ix_path_walk z t)
  = path_rem z p x t sub;
    path_ins z np sub (rem_at p x t)

(* Every id of the tree survives a move, quantified. *)
let move_ids_fa (x np:string) (t sub:tree) (p:string)
  : Lemma (requires moves x np t sub p)
          (ensures forall (y:string). mem y (ids (ins np sub (rem_at p x t))) == mem y (ids t))
  = let aux (y:string) : Lemma (mem y (ids (ins np sub (rem_at p x t))) == mem y (ids t))
      = Preservation.move_ids x np t p sub y
    in
    FStar.Classical.forall_intro aux

(* What an accepted move says, as the premise section 9's facts take. *)
let move_ok (x np:string) (t:tree) (sub:tree) (p:string)
  : Lemma (requires wf t /\ Ok? (apply (MoveNode x np) t) /\ find_in x t == Some sub /\ parent_of x t == Some p)
          (ensures moves x np t sub p)
  = ()

(* ======================================================================================
   10. THE MOVE PAIRS — a move beside a rewrite, an insert, a reorder, a removal and a move,
       each in `wstep_in`'s shape. Each pair is three small facts and their join: what the two
       footprints' independence says of the ids (the `_facts` lemma); that the move applies at
       the other operation's result, to the edited subtree, with its footprint unchanged (the
       `move_after_` lemma — the other operation keeps the target found, parented and its
       destination present, by sections 7 and 9); and that the other operation applies at the
       moved tree with its footprint unchanged (the `_after_move` lemma). The join is then the
       distribution of the other operation over the graft (section 9) and its commutation with
       the removal (section 6). Kept in small lemmas on purpose: the join as one query sat at
       the pinned rlimit's edge.
   ====================================================================================== *)

(* A present move's footprint, and an absent one's. *)
let move_fp_in (t:tree) (x np:string)
  : Lemma (ensures op_fp_in t (MoveNode x np) ==
                   (match find_in x t, parent_of x t with
                    | Some _, Some p ->
                      if has_id np t
                      then { reads = x :: np :: p :: anc_of np t; structure_writes = [p; np];
                             content_writes = [x]; unknown_parent_writes = []; slot_reads = []; slot_writes = [] }
                      else op_fp (MoveNode x np)
                    | _, _ -> op_fp (MoveNode x np)))
  = ()

(* ---- CASE M/U ---- *)

let move_after_update (x np:string) (t sub:tree) (p:string) (n:tree)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (UpdateNode n) t))
          (ensures (let tu = upd (tid_of n) (kind_of n) t in
                    apply (MoveNode x np) tu == Ok (ins np (upd (tid_of n) (kind_of n) sub) (rem_at p x tu))
                    /\ op_fp_in tu (MoveNode x np) == op_fp_in t (MoveNode x np)))
  = let y = tid_of n in
    let k = kind_of n in
    let tu = upd y k t in
    Preservation.upd_wf y k t;
    Preservation.tid_upd y k t;
    Preservation.ids_upd y k t;
    Preservation.ids_upd y k sub;
    find_upd x y k t;
    Preservation.parent_upd x y k t;
    move_applies x np tu (upd y k sub) p;
    move_fp_in t x np;
    move_fp_in tu x np;
    path_upd np y k t

let update_after_move (x np:string) (t sub:tree) (p:string) (n:tree)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (UpdateNode n) t))
          (ensures (let tm = ins np sub (rem_at p x t) in
                    apply (UpdateNode n) tm == Ok (upd (tid_of n) (kind_of n) tm)
                    /\ op_fp_in tm (UpdateNode n) == op_fp_in t (UpdateNode n)))
  = let y = tid_of n in
    let tm = ins np sub (rem_at p x t) in
    find_in_some_iff y t;
    Preservation.move_ids x np t p sub y;
    find_in_some_iff y tm;
    update_fp_in t n;
    update_fp_in tm n

let move_update_in (x np:string) (n:tree) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (UpdateNode n)))
          (ensures wstep_in (MoveNode x np) (UpdateNode n) t)
  = if Ok? (apply (MoveNode x np) t) && Ok? (apply (UpdateNode n) t) then begin
      match find_in x t, parent_of x t with
      | Some sub, Some p ->
        move_ok x np t sub p;
        move_applies x np t sub p;
        move_after_update x np t sub p n;
        update_after_move x np t sub p n;
        upd_ins_gen (tid_of n) (kind_of n) np sub (rem_at p x t);
        upd_rem_comm (tid_of n) (kind_of n) p x t
      | _ -> ()
    end
    else ()

(* ---- CASE M/I ---- *)

#push-options "--using_facts_from '* -DagFold.independent'"
let move_insert_facts (x np:string) (t sub:tree) (p:string) (q:string) (g:tree)
  : Lemma (requires find_in x t == Some sub /\ parent_of x t == Some p /\ has_id np t
                    /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (InsertChild q g)))
          (ensures q <> p /\ q <> np /\ x <> q
                   /\ not (mem x (ids g)) /\ not (mem np (ids g)) /\ not (mem p (ids g)))
  = let fa = op_fp_in t (MoveNode x np) in
    let fb = op_fp_in t (InsertChild q g) in
    move_fp_in t x np;
    FStar.Classical.move_requires (clash_structure fa fb) q;
    let clash = FStar.Classical.move_requires (clash_content fa fb) in
    clash x; clash np; clash p
#pop-options

let move_after_insert (x np:string) (t sub:tree) (p:string) (q:string) (g:tree)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (InsertChild q g) t)
                    /\ not (mem x (ids g)) /\ not (mem np (ids g)))
          (ensures (let ti = ins q g t in
                    apply (MoveNode x np) ti == Ok (ins np (ins q g sub) (rem_at p x ti))
                    /\ op_fp_in ti (MoveNode x np) == op_fp_in t (MoveNode x np)))
  = let ti = ins q g t in
    Preservation.apply_preserves_wf (InsertChild q g) t;
    tid_ins q g t;
    find_ins x q g t;
    parent_ins x q g t;
    ids_ins_mem np q g t;
    ids_ins_mem np q g sub;
    move_applies x np ti (ins q g sub) p;
    move_fp_in t x np;
    move_fp_in ti x np;
    path_ins np q g t

let insert_after_move (x np:string) (t sub:tree) (p:string) (q:string) (g:tree)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (InsertChild q g) t))
          (ensures (let tm = ins np sub (rem_at p x t) in
                    apply (InsertChild q g) tm == Ok (ins q g tm)))
  = let tm = ins np sub (rem_at p x t) in
    first_dup_none_iff g t;
    move_ids_fa x np t sub p;
    inter_nil_iff (ids g) (ids t);
    inter_nil_iff (ids g) (ids tm);
    first_dup_none_iff g tm

let move_insert_in (x np:string) (q:string) (g:tree) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (InsertChild q g)))
          (ensures wstep_in (MoveNode x np) (InsertChild q g) t)
  = if Ok? (apply (MoveNode x np) t) && Ok? (apply (InsertChild q g) t) then begin
      match find_in x t, parent_of x t with
      | Some sub, Some p ->
        move_ok x np t sub p;
        move_applies x np t sub p;
        move_insert_facts x np t sub p q g;
        move_after_insert x np t sub p q g;
        insert_after_move x np t sub p q g;
        ins_ins_gen q g np sub (rem_at p x t);
        ins_rem_comm q g p x t
      | _ -> ()
    end
    else ()

(* ---- CASE M/O ---- *)

let move_reorder_facts (x np:string) (t sub:tree) (p:string) (q:string) (o:list string)
  : Lemma (requires find_in x t == Some sub /\ parent_of x t == Some p /\ has_id np t
                    /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (ReorderChildren q o)))
          (ensures q <> p /\ q <> np /\ x <> q)
  = let fa = op_fp_in t (MoveNode x np) in
    let fb = op_fp_in t (ReorderChildren q o) in
    move_fp_in t x np;
    inter_nil_iff fa.structure_writes fb.structure_writes;
    inter_nil_iff fa.content_writes fb.reads

let move_after_reorder (x np:string) (t sub:tree) (p:string) (q:string) (o:list string)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (ReorderChildren q o) t))
          (ensures (let tr = reorder_at q o t in
                    apply (MoveNode x np) tr == Ok (ins np (reorder_at q o sub) (rem_at p x tr))
                    /\ op_fp_in tr (MoveNode x np) == op_fp_in t (MoveNode x np)))
  = let tr = reorder_at q o t in
    wf_reorder_ok q o t;
    Preservation.apply_preserves_wf (ReorderChildren q o) t;
    tid_reorder q o t;
    find_reorder x q o t;
    parent_reorder x q o t;
    ids_reorder_mem np q o t;
    Preservation.find_in_wf x t sub;
    reorder_ok_sub x q o t sub;
    ids_reorder_mem np q o sub;
    move_applies x np tr (reorder_at q o sub) p;
    move_fp_in t x np;
    move_fp_in tr x np;
    path_reorder np q o t

(* The reorder's parent keeps its children through a move elsewhere, so the reorder is accepted. *)
let reorder_after_move (x np:string) (t sub:tree) (p:string) (q:string) (o:list string)
  : Lemma (requires moves x np t sub p /\ Ok? (apply (ReorderChildren q o) t) /\ q <> p /\ q <> np)
          (ensures (let tm = ins np sub (rem_at p x t) in
                    apply (ReorderChildren q o) tm == Ok (reorder_at q o tm)))
  = let tm = ins np sub (rem_at p x t) in
    find_in_some_iff q t;
    match find_in q t with
    | Some m ->
      Preservation.move_ids x np t p sub q;
      find_in_some_iff q tm;
      Preservation.move_view x np t p sub q;
      app_nil_r (Preservation.drop_id x (Preservation.kids_at q t));
      (if mem x (Preservation.kids_at q t) then Preservation.parent_kids q x t m else ());
      Preservation.drop_id_absent x (Preservation.kids_at q t)
    | None -> ()

let move_reorder_in (x np:string) (q:string) (o:list string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (ReorderChildren q o)))
          (ensures wstep_in (MoveNode x np) (ReorderChildren q o) t)
  = if Ok? (apply (MoveNode x np) t) && Ok? (apply (ReorderChildren q o) t) then begin
      match find_in x t, parent_of x t with
      | Some sub, Some p ->
        move_ok x np t sub p;
        move_applies x np t sub p;
        move_reorder_facts x np t sub p q o;
        move_after_reorder x np t sub p q o;
        reorder_after_move x np t sub p q o;
        reorder_ins_gen q o np sub (rem_at p x t);
        reorder_rem_comm q o p x t
      | _ -> ()
    end
    else ()

(* ---- CASE M/R ---- *)

#push-options "--using_facts_from '* -DagFold.independent'"
let move_remove_facts (x np:string) (t sub:tree) (p:string) (y:string) (suby:tree) (py:string)
  : Lemma (requires find_in x t == Some sub /\ parent_of x t == Some p /\ has_id np t
                    /\ find_in y t == Some suby /\ parent_of y t == Some py
                    /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (RemoveNode y)))
          (ensures py <> p /\ py <> np /\ x <> y /\ x <> py
                   /\ not (mem x (ids suby)) /\ not (mem np (ids suby)) /\ not (mem p (ids suby)))
  = let fa = op_fp_in t (MoveNode x np) in
    let fb = op_fp_in t (RemoveNode y) in
    move_fp_in t x np;
    remove_fp_in t y;
    FStar.Classical.move_requires (clash_structure fa fb) py;
    let clash = FStar.Classical.move_requires (clash_content fa fb) in
    clash x; clash np; clash p
#pop-options

let move_after_remove (x np:string) (t sub:tree) (p:string) (y:string) (suby:tree) (py:string)
  : Lemma (requires moves x np t sub p /\ tid_of t <> y /\ find_in y t == Some suby /\ parent_of y t == Some py
                    /\ not (mem x (ids suby)) /\ not (mem np (ids suby)))
          (ensures (let tr = rem_at py y t in
                    apply (MoveNode x np) tr == Ok (ins np (rem_at py y sub) (rem_at p x tr))
                    /\ op_fp_in tr (MoveNode x np) == op_fp_in t (MoveNode x np)))
  = let tr = rem_at py y t in
    find_in_some_iff x t;
    Preservation.rem_wf py y t;
    Preservation.tid_rem py y t;
    Preservation.rem_survives x py y t suby;
    Preservation.find_rem x py y t;
    parent_rem x py y t suby;
    Preservation.rem_survives np py y t suby;
    Preservation.ids_rem_sub np py y sub;
    move_applies x np tr (rem_at py y sub) p;
    move_fp_in t x np;
    move_fp_in tr x np;
    path_rem np py y t suby

let remove_after_move (x np:string) (t sub:tree) (p:string) (y:string) (suby:tree) (py:string)
  : Lemma (requires moves x np t sub p /\ tid_of t <> y /\ find_in y t == Some suby /\ parent_of y t == Some py
                    /\ x <> y /\ not (mem np (ids suby)) /\ not (mem p (ids suby)))
          (ensures (let tm = ins np sub (rem_at p x t) in
                    apply (RemoveNode y) tm == Ok (rem_at py y tm)
                    /\ op_fp_in tm (RemoveNode y) == op_fp_in t (RemoveNode y)))
  = let tm = ins np sub (rem_at p x t) in
    move_applies x np t sub p;
    Preservation.parent_of_mem y t py;
    Preservation.move_ids x np t p sub y;
    move_parent x np t sub p y;
    remove_fp_in t y;
    remove_fp_in tm y;
    move_find x np t sub p y suby;
    Preservation.rem_absent p x suby;
    ins_absent np sub suby

let move_remove_in (x np:string) (y:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (MoveNode x np)) (op_fp_in t (RemoveNode y)))
          (ensures wstep_in (MoveNode x np) (RemoveNode y) t)
  = if Ok? (apply (MoveNode x np) t) && Ok? (apply (RemoveNode y) t) then begin
      find_in_some_iff y t;
      match find_in x t, parent_of x t, find_in y t, parent_of y t with
      | Some sub, Some p, Some suby, Some py ->
        move_ok x np t sub p;
        move_applies x np t sub p;
        move_remove_facts x np t sub p y suby py;
        move_after_remove x np t sub p y suby py;
        remove_after_move x np t sub p y suby py;
        rem_ins_gen py y np sub (rem_at p x t);
        rem_rem_comm py y p x t
      | _, _, _, _ -> ()
    end
    else ()

(* ---- CASE M/M ---- *)

(* Neither destination is inside the other's subtree, because the move READS its destination's
   ancestors and the other move content-writes its target. *)
#push-options "--using_facts_from '* -DagFold.independent'"
let move_move_facts (x1 np1:string) (t sub1:tree) (p1:string) (x2 np2:string) (sub2:tree) (p2:string)
  : Lemma (requires wf t /\ find_in x1 t == Some sub1 /\ parent_of x1 t == Some p1 /\ has_id np1 t
                    /\ find_in x2 t == Some sub2 /\ parent_of x2 t == Some p2 /\ has_id np2 t
                    /\ independent (op_fp_in t (MoveNode x1 np1)) (op_fp_in t (MoveNode x2 np2)))
          (ensures p1 <> p2 /\ p1 <> np2 /\ np1 <> p2 /\ np1 <> np2 /\ x1 <> x2
                   /\ not (mem np2 (ids sub1)) /\ not (mem np1 (ids sub2)))
  = let fa = op_fp_in t (MoveNode x1 np1) in
    let fb = op_fp_in t (MoveNode x2 np2) in
    move_fp_in t x1 np1;
    move_fp_in t x2 np2;
    let clash = FStar.Classical.move_requires (clash_structure fa fb) in
    let clash' = FStar.Classical.move_requires (clash_content fa fb) in
    clash p1; clash np1; clash' x1; clash' x2;
    (if mem np2 (ids sub1) then anc_of_through x1 np2 t sub1 else ());
    (if mem np1 (ids sub2) then anc_of_through x2 np1 t sub2 else ())
#pop-options

(* The first move at the second's result: it applies, to its subtree with the second move
   applied inside it, and its footprint stands. *)
let move_after_move (x1 np1:string) (t sub1:tree) (p1:string) (x2 np2:string) (sub2:tree) (p2:string)
  : Lemma (requires moves x1 np1 t sub1 p1 /\ moves x2 np2 t sub2 p2 /\ x1 <> x2
                    /\ not (mem np1 (ids sub2)) /\ not (mem np2 (ids sub1)))
          (ensures (let tm2 = ins np2 sub2 (rem_at p2 x2 t) in
                    let s1 = ins np2 sub2 (rem_at p2 x2 sub1) in
                    apply (MoveNode x1 np1) tm2 == Ok (ins np1 s1 (rem_at p1 x1 tm2))
                    /\ op_fp_in tm2 (MoveNode x1 np1) == op_fp_in t (MoveNode x1 np1)))
  = let tm2 = ins np2 sub2 (rem_at p2 x2 t) in
    let s1 = ins np2 sub2 (rem_at p2 x2 sub1) in
    move_applies x2 np2 t sub2 p2;
    find_in_some_iff x1 t;
    move_find x2 np2 t sub2 p2 x1 sub1;
    move_parent x2 np2 t sub2 p2 x1;
    Preservation.move_ids x2 np2 t p2 sub2 np1;
    (if mem np1 (ids s1) then graft_ids np2 sub2 p2 x2 sub1 np1 else ());
    move_applies x1 np1 tm2 s1 p1;
    move_fp_in t x1 np1;
    move_fp_in tm2 x1 np1;
    move_path x2 np2 t sub2 p2 np1

(* The tree equation of two moves, given what the footprint and the two applications say. *)
let move_move_commute (x1 np1 p1:string) (sub1:tree) (x2 np2 p2:string) (sub2:tree) (t:tree)
  : Lemma (requires p1 <> p2 /\ p1 <> np2 /\ np1 <> p2 /\ np1 <> np2
                    /\ not (mem np1 (ids sub1)) /\ not (mem np1 (ids sub2))
                    /\ not (mem np2 (ids sub1)) /\ not (mem np2 (ids sub2)))
          (ensures (let r1 = rem_at p1 x1 t in
                    let r2 = rem_at p2 x2 t in
                    ins np2 (ins np1 sub1 (rem_at p1 x1 sub2)) (rem_at p2 x2 (ins np1 sub1 r1)) ==
                    ins np1 (ins np2 sub2 (rem_at p2 x2 sub1)) (rem_at p1 x1 (ins np2 sub2 r2))))
  = let r1 = rem_at p1 x1 t in
    let r2 = rem_at p2 x2 t in
    let sub1' = rem_at p2 x2 sub1 in
    let sub2' = rem_at p1 x1 sub2 in
    Preservation.ids_rem_sub np2 p2 x2 sub1;
    Preservation.ids_rem_sub np1 p1 x1 sub2;
    (* the subtrees each move finds at the other's result are the pruned ones *)
    ins_absent np1 sub1 sub2';
    ins_absent np2 sub2 sub1';
    (* move 2 after move 1 *)
    rem_ins_gen p2 x2 np1 sub1 r1;
    ins_ins_gen np2 sub2' np1 sub1' (rem_at p2 x2 r1);
    ins_absent np2 sub2' sub1';
    (* move 1 after move 2 *)
    rem_ins_gen p1 x1 np2 sub2 r2;
    rem_rem_comm p1 x1 p2 x2 t

let move_move_in (x1 np1 x2 np2:string) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (MoveNode x1 np1)) (op_fp_in t (MoveNode x2 np2)))
          (ensures wstep_in (MoveNode x1 np1) (MoveNode x2 np2) t)
  = if Ok? (apply (MoveNode x1 np1) t) && Ok? (apply (MoveNode x2 np2) t) then begin
      match find_in x1 t, parent_of x1 t, find_in x2 t, parent_of x2 t with
      | Some sub1, Some p1, Some sub2, Some p2 ->
        move_ok x1 np1 t sub1 p1;
        move_ok x2 np2 t sub2 p2;
        move_applies x1 np1 t sub1 p1;
        move_applies x2 np2 t sub2 p2;
        move_move_facts x1 np1 t sub1 p1 x2 np2 sub2 p2;
        move_after_move x1 np1 t sub1 p1 x2 np2 sub2 p2;
        move_after_move x2 np2 t sub2 p2 x1 np1 sub1 p1;
        move_move_commute x1 np1 p1 sub1 x2 np2 p2 sub2 t
      | _, _, _, _ -> ()
    end
    else ()

(* ---- every leaf pair ---- *)

let all_leaf_in (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t)
  = match a, b with
    | MoveNode x1 np1, MoveNode x2 np2 -> move_move_in x1 np1 x2 np2 t
    | MoveNode x np, InsertChild q g -> move_insert_in x np q g t
    | InsertChild q g, MoveNode x np ->
      independent_sym (op_fp_in t a) (op_fp_in t b); move_insert_in x np q g t; wstep_in_sym b a t
    | MoveNode x np, ReorderChildren q o -> move_reorder_in x np q o t
    | ReorderChildren q o, MoveNode x np ->
      independent_sym (op_fp_in t a) (op_fp_in t b); move_reorder_in x np q o t; wstep_in_sym b a t
    | MoveNode x np, UpdateNode n -> move_update_in x np n t
    | UpdateNode n, MoveNode x np ->
      independent_sym (op_fp_in t a) (op_fp_in t b); move_update_in x np n t; wstep_in_sym b a t
    | MoveNode x np, RemoveNode y -> move_remove_in x np y t
    | RemoveNode y, MoveNode x np ->
      independent_sym (op_fp_in t a) (op_fp_in t b); move_remove_in x np y t; wstep_in_sym b a t
    | _, _ -> no_move_leaf_in a b t

(* ======================================================================================
   11. THE LIFT, over every operation — section 5's two moves with no fragment predicate — and
       THE THEOREM, as the module header states it. `footprint_in_sound_no_move` (section 8) and
       `footprint_in_sound_in_place` (section 5) are the same theorem over the fragments the
       proof grew through.
   ====================================================================================== *)

let rec leaf_vs_any_all (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases b)
  = match b with
    | Batch os -> leaf_vs_script_all a os t
    | _ -> all_leaf_in a b t
and leaf_vs_script_all (a:op) (os:list op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ independent (op_fp_in t a) (op_fp_in t (Batch os)))
          (ensures wstep_in a (Batch os) t) (decreases os)
  = match os with
    | [] -> ()
    | b1 :: bs ->
      (match apply b1 t with
       | Error _ -> ()
       | Ok t1 ->
         fp_in_cons t b1 bs t1;
         independent_union_right (op_fp_in t a) (op_fp_in t b1) (op_fp_in t1 (Batch bs));
         leaf_vs_any_all a b1 t;
         Preservation.apply_preserves_wf b1 t;
         (match apply a t with
          | Error _ -> ()
          | Ok ta ->
            leaf_vs_script_all a bs t1;
            (match apply (Batch bs) t1 with
             | Error _ -> ()
             | Ok tb ->
               (match apply b1 ta with
                | Ok ta1 -> fp_in_cons ta b1 bs ta1
                | Error _ -> ()))))

(* Phase 625 — the same room and the same two steps as the in-place lift above. *)
#push-options "--z3rlimit 100"
let rec any_vs_any_all (a b:op) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep_in a b t) (decreases a)
  = match a with
    | Batch os -> script_vs_any_all os b t
    | _ -> leaf_vs_any_all a b t
and script_vs_any_all (os:list op) (b:op) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t (Batch os)) (op_fp_in t b))
          (ensures wstep_in (Batch os) b t) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      (match apply o t with
       | Error _ -> ()
       | Ok to ->
         fp_in_cons t o r to;
         independent_union_left (op_fp_in t o) (op_fp_in to (Batch r)) (op_fp_in t b);
         any_vs_any_all o b t;
         Preservation.apply_preserves_wf o t;
         (match apply b t with
          | Error _ -> ()
          | Ok tb ->
            script_vs_any_all r b to;
            (match apply (Batch r) to with
             | Error _ ->
               batch_refused_by_tail o r t to;
               wstep_in_of_refused (Batch os) b t
             | Ok ta ->
               (match apply o tb with
                | Ok tb1 -> batch_step_in o r b t to tb ta tb1
                | Error _ -> ()))))
#pop-options

let footprint_in_sound (a b:op) (t:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t a) (op_fp_in t b))
          (ensures wstep a b t)
  = any_vs_any_all a b t

let footprint_in_sound_scripts (a b:list op) (t:tree)
  : Lemma (requires wf t /\ independent (fp_in_all t a) (fp_in_all t b))
          (ensures wstep (Batch a) (Batch b) t)
  = footprint_in_sound (Batch a) (Batch b) t

let footprint_in_stable (a b:op) (t:tree) (ta:tree)
  : Lemma (requires wf t /\ independent (op_fp_in t a) (op_fp_in t b)
                    /\ apply a t == Ok ta /\ Ok? (apply b t))
          (ensures op_fp_in ta b == op_fp_in t b)
  = any_vs_any_all a b t

(* ======================================================================================
   12. THE SAME PROMISE UNDER A POLICY (Phase 676) — a grammar, and references.

       `Ops.apply` under a policy refuses more than the plain engine does, and what it refuses
       reads more than the arms above name: whether a rewritten node is legal under its parent
       reads the parent, and whether a dropped declaration still has a referrer reads every
       reference in the tree. `Ops.footprintIn` names each of those (`beyond`), and this section
       models the policy, the engine under it and the footprint, and proves over all of them what
       sections 2 and 11 prove of the plain engine: refinement, soundness and stability, at every
       policy.

       WHAT THE MODEL ASSUMES. A policy is a grammar over kinds and two readings of a node, what it
       refers to and what it declares; both readings are functions of the node's id and kind, so
       they are blind to its children, as `Ops.footprintIn` asks of a domain's witnesses. The
       policy itself is a parameter, and nothing is assumed of it. A keyed scope is NOT modelled.
   ====================================================================================== *)

(* F#: `Policy<'Node, 'Id>`. *)
noeq type policy = {
  grammar : option (string -> option (list string));
  refs    : option ((string -> string -> list string) & (string -> string -> list string)) }

let no_policy : policy = { grammar = None; refs = None }

let refs_of (p:policy) (i k:string) : Tot (list string) =
  match p.refs with | Some (r, _) -> r i k | None -> []

let decls_of (p:policy) (i k:string) : Tot (list string) =
  match p.refs with | Some (_, d) -> d i k | None -> []

(* What every node of a tree declares, or refers to: `Tree.preorder |> List.collect`. *)
let rec lab (f:string -> string -> list string) (t:tree) : Tot (list string) (decreases t) =
  match t with
  | TNode i k cs -> app (f i k) (lab_all f cs)
and lab_all (f:string -> string -> list string) (ts:list tree) : Tot (list string) (decreases ts) =
  match ts with
  | [] -> []
  | t :: r -> app (lab f t) (lab_all f r)

(* F#: `Ops.isLegalChild` under an optional grammar. *)
let legal (p:policy) (pk ck:string) : Tot bool =
  match p.grammar with
  | None -> true
  | Some g -> Preservation.legal_child g pk ck

let rec legal_kids (p:policy) (pk:string) (cs:list tree) : Tot bool (decreases cs) =
  match cs with
  | [] -> true
  | c :: r -> legal p pk (kind_of c) && legal_kids p pk r

(* The pairs a graft brings in with it. *)
let grafts_legal (p:policy) (n:tree) : Tot bool =
  match p.grammar with
  | None -> true
  | Some g -> Preservation.grammatical g n

(* F#: `grammarRefusal`, over the pairs `createdPairs` lists for the step. *)
let step_legal (p:policy) (o:op) (t:tree) : Tot bool =
  match o with
  | InsertChild q n ->
    (match find_in q t with
     | Some h -> legal p (kind_of h) (kind_of n) && grafts_legal p n
     | None -> true)
  | MoveNode x np ->
    (match find_in np t, find_in x t with
     | Some h, Some m -> legal p (kind_of h) (kind_of m)
     | _, _ -> true)
  | UpdateNode n ->
    (match find_in (tid_of n) t with
     | Some e ->
       (match parent_of (tid_of n) t with
        | Some q -> (match find_in q t with
                     | Some h -> legal p (kind_of h) (kind_of n)
                     | None -> true)
        | None -> true)
       && legal_kids p (kind_of n) (kids_of e)
     | None -> true)
  | _ -> true

(* F#: `referenceRefusal` — a declaration the step drops from the whole tree, still referred to. *)
let step_refs_ok (p:policy) (o:op) (t t':tree) : Tot bool =
  match o with
  | RemoveNode _ | UpdateNode _ ->
    disjoint (diff (lab (decls_of p) t) (lab (decls_of p) t')) (lab (refs_of p) t')
  | _ -> true

let refused_by_policy : rejection = Rejected "policy" "a check beyond the engine's own"

(* F#: `Ops.applyWithPolicy` — `stepOnce`, and a `Batch` threaded all-or-nothing. *)
let rec papply (p:policy) (o:op) (t:tree) : Tot (outcome tree rejection) (decreases o) =
  match o with
  | Batch os -> papply_all p os t
  | _ ->
    (match apply o t with
     | Error e -> Error e
     | Ok t' -> if step_legal p o t && step_refs_ok p o t t' then Ok t' else Error refused_by_policy)
and papply_all (p:policy) (os:list op) (t:tree) : Tot (outcome tree rejection) (decreases os) =
  match os with
  | [] -> Ok t
  | o :: r -> (match papply p o t with
               | Ok t' -> papply_all p r t'
               | Error e -> Error e)

(* What a clause adds: reads and content-writes, and no structure. *)
let touch (r w:list string) : Tot footprint =
  { reads = r; structure_writes = []; content_writes = w;
    unknown_parent_writes = []; slot_reads = []; slot_writes = [] }

(* F#: `referenceReads` — the references an op's payload carries in. *)
let ref_reads (p:policy) (o:op) : Tot (list string) =
  match o with
  | InsertChild _ n -> lab (refs_of p) n
  | UpdateNode n -> refs_of p (tid_of n) (kind_of n)
  | _ -> []

(* F#: `beyondPlain`, with the reference reads beside it. *)
let beyond (p:policy) (t:tree) (o:op) : Tot footprint =
  match o with
  | UpdateNode n ->
    let x = tid_of n in
    (match find_in x t with
     | None -> touch (ref_reads p o) []
     | Some e ->
       touch (app (match p.grammar, parent_of x t with | Some _, Some q -> [q] | _, _ -> [])
                  (ref_reads p o))
             (diff (decls_of p x (kind_of e)) (decls_of p x (kind_of n))))
  | RemoveNode x ->
    (match find_in x t with
     | None -> touch [] []
     | Some sub -> touch [] (lab (decls_of p) sub))
  | _ -> touch (ref_reads p o) []

(* F#: `Ops.footprint policy ops` is `pfp_all`; `Ops.footprintIn policy scope t ops` is
   `pfp_in_all`, threaded through the plain engine as the F# threads its state. *)
let rec pfp (p:policy) (o:op) : Tot footprint (decreases o) =
  match o with
  | Batch os -> pfp_all p os
  | _ -> union_fp (op_fp o) (touch (ref_reads p o) [])
and pfp_all (p:policy) (os:list op) : Tot footprint (decreases os) =
  match os with
  | [] -> empty_fp
  | o :: r -> union_fp (pfp p o) (pfp_all p r)

let rec pfp_in (p:policy) (t:tree) (o:op) : Tot footprint (decreases o) =
  match o with
  | Batch os -> pfp_in_all p t os
  | _ -> union_fp (op_fp_in t o) (beyond p t o)
and pfp_in_all (p:policy) (t:tree) (os:list op) : Tot footprint (decreases os) =
  match os with
  | [] -> empty_fp
  | o :: r ->
    (match apply o t with
     | Ok t' -> union_fp (pfp_in p t o) (pfp_in_all p t' r)
     | Error _ -> union_fp (pfp_in p t o) (pfp_all p r))

(* ---- 12.1 with no policy it is the plain engine and the plain footprint ---- *)

let rec lab_nil (f:string -> string -> list string) (t:tree)
  : Lemma (requires forall i k. f i k == []) (ensures lab f t == []) (decreases t)
  = match t with TNode _ _ cs -> lab_all_nil f cs
and lab_all_nil (f:string -> string -> list string) (ts:list tree)
  : Lemma (requires forall i k. f i k == []) (ensures lab_all f ts == []) (decreases ts)
  = match ts with
    | [] -> ()
    | t :: r -> lab_nil f t; lab_all_nil f r

let rec legal_kids_free (p:policy) (k:string) (cs:list tree)
  : Lemma (requires None? p.grammar) (ensures legal_kids p k cs) (decreases cs)
  = match cs with
    | [] -> ()
    | _ :: r -> legal_kids_free p k r

let rec papply_none (o:op) (t:tree)
  : Lemma (ensures papply no_policy o t == apply o t) (decreases o)
  = match o with
    | Batch os -> papply_none_all os t
    | _ ->
      (match apply o t with
       | Error _ -> ()
       | Ok t' ->
         lab_nil (decls_of no_policy) t;
         lab_nil (refs_of no_policy) t';
         (match o with
          | UpdateNode n -> (match find_in (tid_of n) t with
                             | Some e -> legal_kids_free no_policy (kind_of n) (kids_of e)
                             | None -> ())
          | _ -> ()))
and papply_none_all (os:list op) (t:tree)
  : Lemma (ensures papply_all no_policy os t == apply_all os t) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      papply_none o t;
      (match apply o t with Ok t' -> papply_none_all r t' | Error _ -> ())

let union_nothing (f:footprint) : Lemma (ensures union_fp f (touch [] []) == f) = ()

let beyond_none (t:tree) (o:op)
  : Lemma (ensures beyond no_policy t o == touch [] [] /\ touch (ref_reads no_policy o) [] == touch [] [])
  = (match o with
     | InsertChild _ n -> lab_nil (refs_of no_policy) n
     | RemoveNode x -> (match find_in x t with
                        | Some sub -> lab_nil (decls_of no_policy) sub
                        | None -> ())
     | _ -> ())

let rec pfp_none (o:op)
  : Lemma (ensures pfp no_policy o == op_fp o) (decreases o)
  = match o with
    | Batch os -> pfp_none_all os
    | _ -> beyond_none (TNode "" "" []) o; union_nothing (op_fp o)
and pfp_none_all (os:list op)
  : Lemma (ensures pfp_all no_policy os == fp_all os) (decreases os)
  = match os with
    | [] -> ()
    | o :: r -> pfp_none o; pfp_none_all r

let rec pfp_in_none (t:tree) (o:op)
  : Lemma (ensures pfp_in no_policy t o == op_fp_in t o) (decreases o)
  = match o with
    | Batch os -> pfp_in_none_all t os
    | _ -> beyond_none t o; union_nothing (op_fp_in t o)
and pfp_in_none_all (t:tree) (os:list op)
  : Lemma (ensures pfp_in_all no_policy t os == fp_in_all t os) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      pfp_in_none t o;
      (match apply o t with
       | Ok t' -> pfp_in_none_all t' r
       | Error _ -> pfp_none_all r)

(* ---- 12.2 the policy engine only refuses more ---- *)

let rec papply_refines (p:policy) (o:op) (t:tree)
  : Lemma (ensures (match papply p o t with Ok t' -> apply o t == Ok t' | Error _ -> True)) (decreases o)
  = match o with
    | Batch os -> papply_refines_all p os t
    | _ -> ()
and papply_refines_all (p:policy) (os:list op) (t:tree)
  : Lemma (ensures (match papply_all p os t with Ok t' -> apply_all os t == Ok t' | Error _ -> True))
          (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      papply_refines p o t;
      (match papply p o t with Ok t' -> papply_refines_all p r t' | Error _ -> ())

(* ---- 12.3 REFINEMENT, at every policy ---- *)

(* A footprint whose every address the other holds is independent of whatever the other is. *)
let sub_fp (f g:footprint) : prop =
  (forall (x:string). mem x f.reads ==> mem x g.reads) /\
  (forall (x:string). mem x f.structure_writes ==> mem x g.structure_writes) /\
  (forall (x:string). mem x f.content_writes ==> mem x g.content_writes) /\
  (forall (x:string). mem x f.unknown_parent_writes ==> mem x g.unknown_parent_writes) /\
  f.slot_reads == [] /\ f.slot_writes == []

let rec op_fp_slotless (o:op)
  : Lemma (ensures (op_fp o).slot_reads == [] /\ (op_fp o).slot_writes == []) (decreases o)
  = match o with
    | Batch os -> fp_all_slotless os
    | _ -> ()
and fp_all_slotless (os:list op)
  : Lemma (ensures (fp_all os).slot_reads == [] /\ (fp_all os).slot_writes == []) (decreases os)
  = match os with
    | [] -> ()
    | o :: r -> op_fp_slotless o; fp_all_slotless r

(* `independent` over two footprints that name no slot, by membership. *)
let independent_slotless (f g:footprint)
  : Lemma (requires f.slot_reads == [] /\ f.slot_writes == [] /\ g.slot_reads == [] /\ g.slot_writes == [])
          (ensures independent f g ==
                   (disjoint f.content_writes g.content_writes && disjoint f.content_writes g.reads &&
                    disjoint g.content_writes f.reads && disjoint f.structure_writes g.structure_writes &&
                    not (not (is_empty f.unknown_parent_writes) && writes_structure g) &&
                    not (not (is_empty g.unknown_parent_writes) && writes_structure f)))
  = inter_nil_iff (child_slots f.structure_writes) (union g.slot_writes g.slot_reads);
    inter_nil_iff (union f.slot_writes f.slot_reads) (child_slots g.structure_writes)

let rec pfp_pure (p:policy) (o:op)
  : Lemma (ensures (let f = op_fp o in let g = pfp p o in
                    sub_fp f g /\ g.slot_reads == [] /\ g.slot_writes == [] /\
                    g.structure_writes == f.structure_writes /\ g.content_writes == f.content_writes /\
                    g.unknown_parent_writes == f.unknown_parent_writes)) (decreases o)
  = match o with
    | Batch os -> pfp_pure_all p os
    | _ -> ()
and pfp_pure_all (p:policy) (os:list op)
  : Lemma (ensures (let f = fp_all os in let g = pfp_all p os in
                    sub_fp f g /\ g.slot_reads == [] /\ g.slot_writes == [] /\
                    g.structure_writes == f.structure_writes /\ g.content_writes == f.content_writes /\
                    g.unknown_parent_writes == f.unknown_parent_writes)) (decreases os)
  = match os with
    | [] -> ()
    | o :: r -> pfp_pure p o; pfp_pure_all p r

let pure_independent (p:policy) (a b:op)
  : Lemma (requires independent (pfp p a) (pfp p b)) (ensures independent (op_fp a) (op_fp b))
  = pfp_pure p a; pfp_pure p b;
    independent_slotless (pfp p a) (pfp p b);
    independent_slotless (op_fp a) (op_fp b);
    inter_nil_iff (op_fp a).content_writes (pfp p b).reads;
    inter_nil_iff (op_fp a).content_writes (op_fp b).reads;
    inter_nil_iff (op_fp b).content_writes (pfp p a).reads;
    inter_nil_iff (op_fp b).content_writes (op_fp a).reads

let rec no_reloc_pfp (p:policy) (t:tree) (o:op)
  : Lemma (requires no_reloc o) (ensures pfp_in p t o == pfp p o) (decreases o)
  = match o with
    | Batch os -> no_reloc_pfp_all p t os
    | _ -> ()
and no_reloc_pfp_all (p:policy) (t:tree) (os:list op)
  : Lemma (requires no_reloc_all os) (ensures pfp_in_all p t os == pfp_all p os) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      no_reloc_pfp p t o;
      (match apply o t with Ok t' -> no_reloc_pfp_all p t' r | Error _ -> ())

let rec inert_pfp (p:policy) (t:tree) (o:op)
  : Lemma (requires inert o) (ensures pfp_in p t o == empty_fp) (decreases o)
  = match o with
    | Batch os -> inert_pfp_all p t os
    | _ -> ()
and inert_pfp_all (p:policy) (t:tree) (os:list op)
  : Lemma (requires inert_all os) (ensures pfp_in_all p t os == empty_fp) (decreases os)
  = match os with
    | [] -> ()
    | o :: r -> inert_pfp p t o; inert_is_identity o t; inert_pfp_all p t r

(* Section 2's argument unchanged: the base-aware arms of an insert and a reorder are the pure ones
   under every policy, and a relocating side is independent only of an inert one. *)
let footprint_in_policy_refines (p:policy) (t:tree) (a b:op)
  : Lemma (requires independent (pfp p a) (pfp p b))
          (ensures independent (pfp_in p t a) (pfp_in p t b))
  = pure_independent p a b;
    if relocating a then begin
      relocating_forces_inert a b;
      inert_pfp p t b;
      independent_empty_right (pfp_in p t a)
    end
    else if relocating b then begin
      independent_sym (op_fp a) (op_fp b);
      relocating_forces_inert b a;
      inert_pfp p t a;
      independent_empty_left (pfp_in p t b)
    end
    else begin
      relocating_iff_not_no_reloc a;
      relocating_iff_not_no_reloc b;
      no_reloc_pfp p t a;
      no_reloc_pfp p t b
    end

(* ---- 12.4 labels, read through the per-node view ---- *)

(* The labels of the node `t` holds under an id, and of a list of them. *)
let labs_at (f:string -> string -> list string) (t:tree) (i:string) : Tot (list string) =
  match Preservation.kind_at i t with
  | Some k -> f i k
  | None -> []

let rec labs (f:string -> string -> list string) (t:tree) (l:list string) : Tot (list string) =
  match l with
  | [] -> []
  | i :: r -> app (labs_at f t i) (labs f t r)

let rec labs_app (f:string -> string -> list string) (t:tree) (l m:list string)
  : Lemma (ensures labs f t (app l m) == app (labs f t l) (labs f t m)) (decreases l)
  = match l with
    | [] -> ()
    | _ :: r -> labs_app f t r m

let rec labs_agree (f:string -> string -> list string) (s t:tree) (l:list string)
  : Lemma (requires forall (i:string). mem i l ==> Preservation.kind_at i s == Preservation.kind_at i t)
          (ensures labs f s l == labs f t l) (decreases l)
  = match l with
    | [] -> ()
    | _ :: r -> labs_agree f s t r

let rec labs_mem (f:string -> string -> list string) (t:tree) (l:list string) (d:string)
  : Lemma (ensures mem d (labs f t l) <==> (exists (i:string). mem i l /\ mem d (labs_at f t i)))
          (decreases l)
  = match l with
    | [] -> ()
    | _ :: r -> labs_mem f t r d

(* A tree all of whose nodes `t` finds as they stand has the labels `t` shows at its ids. *)
let rec lab_is_labs (f:string -> string -> list string) (t s:tree)
  : Lemma (requires wf s /\ (forall (i:string). mem i (ids s) ==>
                              Preservation.kind_at i s == Preservation.kind_at i t))
          (ensures lab f s == labs f t (ids s)) (decreases s)
  = match s with
    | TNode i k cs ->
      let aux (j:string) : Lemma (requires mem j (ids_all cs))
                                 (ensures find_in j s == find_all j cs /\ Some? (find_all j cs))
        = find_all_some_iff j cs in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      assert (Preservation.kind_at i s == Some k);
      lab_all_is_labs f t cs
and lab_all_is_labs (f:string -> string -> list string) (t:tree) (ts:list tree)
  : Lemma (requires wf_all ts /\ (forall (i:string). mem i (ids_all ts) ==>
                              (match find_all i ts with
                               | Some n -> Preservation.kind_at i t == Some (kind_of n)
                               | None -> False)))
          (ensures lab_all f ts == labs f t (ids_all ts)) (decreases ts)
  = match ts with
    | [] -> ()
    | s :: r ->
      inter_nil_iff (ids s) (ids_all r);
      let aux (j:string) : Lemma (requires mem j (ids s))
                                 (ensures Preservation.kind_at j s == Preservation.kind_at j t)
        = find_in_some_iff j s in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      let aux2 (j:string) : Lemma (requires mem j (ids_all r)) (ensures find_all j (s :: r) == find_all j r)
        = find_in_some_iff j s in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux2);
      lab_is_labs f t s;
      lab_all_is_labs f t r;
      labs_app f t (ids s) (ids_all r)

(* A node of `t` declares (or refers to) `d`. *)
let carries (f:string -> string -> list string) (t:tree) (d i:string) : Tot bool =
  mem i (ids t) && mem d (labs_at f t i)

let lab_mem (f:string -> string -> list string) (t:tree) (d:string)
  : Lemma (requires wf t) (ensures mem d (lab f t) <==> (exists (i:string). carries f t d i))
  = lab_is_labs f t t; labs_mem f t (ids t) d

(* ---- 12.5 what one accepted leaf step leaves of the per-node view ---- *)

let dropped_by (o:op) (t:tree) (i:string) : Tot bool =
  match o with
  | RemoveNode x -> (match find_in x t with Some sub -> mem i (ids sub) | None -> false)
  | _ -> false

let kind_after (o:op) (t:tree) (i:string) : Tot (option string) =
  match o with
  | UpdateNode n -> if i = tid_of n then Some (kind_of n) else Preservation.kind_at i t
  | _ -> Preservation.kind_at i t

let leaf_view_prop (o:op) (t t':tree) (i:string) : prop =
  (mem i (ids t) ==>
    (if dropped_by o t i then not (mem i (ids t'))
     else mem i (ids t') /\ Preservation.kind_at i t' == kind_after o t i)) /\
  (mem i (ids t') ==> not (mem i (ids t)) ==>
    (match o with
     | InsertChild _ n -> mem i (ids n) /\ Preservation.kind_at i t' == Preservation.kind_at i n
     | _ -> False))

(* The view of the tree a leaf step leaves: a node it does not destroy is there with its kind, or
   the kind a rewrite gave it; a node it brings in is the payload's. *)
let view_insert (q:string) (n:tree) (t t':tree) (i:string)
  : Lemma (requires wf t /\ apply (InsertChild q n) t == Ok t')
          (ensures leaf_view_prop (InsertChild q n) t t' i)
  = first_dup_none_iff n t;
    inter_nil_iff (ids n) (ids t);
    ids_ins_mem i q n t;
    if mem i (ids t) then Preservation.ins_view q n t i
    else if mem i (ids n) then Preservation.ins_view_inside q n t i
    else ()

let view_remove (x:string) (t t':tree) (i:string)
  : Lemma (requires wf t /\ apply (RemoveNode x) t == Ok t')
          (ensures leaf_view_prop (RemoveNode x) t t' i)
  = find_in_some_iff x t;
    match find_in x t, parent_of x t with
    | Some sub, Some pid ->
      Preservation.rem_kills pid x t sub;
      Preservation.ids_rem_sub i pid x t;
      if mem i (ids t) && not (mem i (ids sub)) then Preservation.rem_view pid x t sub i else ()
    | _, _ -> ()

let view_move (x np:string) (t t':tree) (i:string)
  : Lemma (requires wf t /\ apply (MoveNode x np) t == Ok t')
          (ensures leaf_view_prop (MoveNode x np) t t' i)
  = match find_in x t, parent_of x t with
    | Some sub, Some pid ->
      Preservation.move_ids x np t pid sub i;
      if mem i (ids t) then Preservation.move_view x np t pid sub i else ()
    | _, _ -> ()

let view_reorder (q:string) (ord:list string) (t t':tree) (i:string)
  : Lemma (requires wf t /\ apply (ReorderChildren q ord) t == Ok t')
          (ensures leaf_view_prop (ReorderChildren q ord) t t' i)
  = find_in_some_iff q t;
    Preservation.reorder_view q ord t i

let view_update (n:tree) (t t':tree) (i:string)
  : Lemma (requires wf t /\ apply (UpdateNode n) t == Ok t')
          (ensures leaf_view_prop (UpdateNode n) t t' i)
  = Preservation.ids_upd (tid_of n) (kind_of n) t;
    find_in_some_iff i t;
    Preservation.upd_view (tid_of n) (kind_of n) t i

let leaf_view (o:op) (t t':tree) (i:string)
  : Lemma (requires wf t /\ is_leaf o /\ apply o t == Ok t') (ensures leaf_view_prop o t t' i)
  = match o with
    | InsertChild q n -> view_insert q n t t' i
    | RemoveNode x -> view_remove x t t' i
    | MoveNode x np -> view_move x np t t' i
    | ReorderChildren q ord -> view_reorder q ord t t' i
    | UpdateNode n -> view_update n t t' i

(* A node the step does not content-write is still there, with its kind. *)
let unwritten (o:op) (t t':tree) (i:string)
  : Lemma (requires wf t /\ is_leaf o /\ apply o t == Ok t' /\ mem i (ids t) /\
                    not (mem i (op_fp_in t o).content_writes))
          (ensures mem i (ids t') /\ Preservation.kind_at i t' == Preservation.kind_at i t)
  = leaf_view o t t' i;
    match o with
    | RemoveNode x -> find_in_some_iff x t
    | _ -> ()

let sub_labels (f:string -> string -> list string) (x:string) (t sub:tree)
  : Lemma (requires wf t /\ find_in x t == Some sub)
          (ensures lab f sub == labs f t (ids sub) /\ wf sub)
  = Preservation.find_in_wf x t sub;
    let aux (i:string) : Lemma (requires mem i (ids sub))
                               (ensures Preservation.kind_at i sub == Preservation.kind_at i t)
      = Preservation.find_in_trans x i t sub in
    FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
    lab_is_labs f t sub

(* ---- L: a declaration a step drops from the whole tree is one its footprint writes ---- *)

let loss_at (p:policy) (o:op) (s s':tree) (d i:string)
  : Lemma (requires wf s /\ wf s' /\ is_leaf o /\ apply o s == Ok s' /\
                    carries (decls_of p) s d i /\ not (mem d (lab (decls_of p) s')))
          (ensures mem d (beyond p s o).content_writes)
  = leaf_view o s s' i;
    lab_mem (decls_of p) s' d;
    assert (not (carries (decls_of p) s' d i));
    match o with
    | RemoveNode x ->
      (match find_in x s with
       | Some sub -> sub_labels (decls_of p) x s sub; labs_mem (decls_of p) s (ids sub) d
       | None -> ())
    | _ -> ()

let losses (p:policy) (o:op) (s s':tree) (d:string)
  : Lemma (requires wf s /\ is_leaf o /\ apply o s == Ok s' /\
                    mem d (lab (decls_of p) s) /\ not (mem d (lab (decls_of p) s')))
          (ensures mem d (beyond p s o).content_writes)
  = Preservation.apply_preserves_wf o s;
    lab_mem (decls_of p) s d;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (loss_at p o s s' d))

(* What `beyond` writes is declared in the tree it is read at. *)
let written_was_declared (p:policy) (o:op) (s s':tree) (d:string)
  : Lemma (requires wf s /\ is_leaf o /\ apply o s == Ok s' /\ mem d (beyond p s o).content_writes)
          (ensures mem d (lab (decls_of p) s))
  = lab_mem (decls_of p) s d;
    match o with
    | RemoveNode x ->
      (match find_in x s with
       | Some sub ->
         sub_labels (decls_of p) x s sub;
         labs_mem (decls_of p) s (ids sub) d;
         let aux (i:string) : Lemma (requires mem i (ids sub)) (ensures mem i (ids s)) = find_in_sub x i s sub in
         FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
       | None -> ())
    | UpdateNode n ->
      find_in_some_iff (tid_of n) s;
      assert (carries (decls_of p) s d (tid_of n))
    | _ -> ()

(* ---- G: a reference a step brings into the tree is one its footprint reads ---- *)

let gain_at (p:policy) (o:op) (s s':tree) (d i:string)
  : Lemma (requires wf s /\ wf s' /\ is_leaf o /\ apply o s == Ok s' /\
                    carries (refs_of p) s' d i /\ not (mem d (lab (refs_of p) s)))
          (ensures mem d (beyond p s o).reads)
  = leaf_view o s s' i;
    lab_mem (refs_of p) s d;
    assert (not (carries (refs_of p) s d i));
    match o with
    | InsertChild q n ->
      first_dup_none_iff n s;
      wf_iff_no_dups n;
      lab_mem (refs_of p) n d
    | UpdateNode n -> find_in_some_iff (tid_of n) s
    | _ -> ()

let gains (p:policy) (o:op) (s s':tree) (d:string)
  : Lemma (requires wf s /\ is_leaf o /\ apply o s == Ok s' /\
                    mem d (lab (refs_of p) s') /\ not (mem d (lab (refs_of p) s)))
          (ensures mem d (beyond p s o).reads)
  = Preservation.apply_preserves_wf o s;
    lab_mem (refs_of p) s' d;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (gain_at p o s s' d))

(* ---- 12.6 what a rewrite reads of its neighbourhood stays put beside an independent step ---- *)

let root_unparented (t:tree)
  : Lemma (requires wf t) (ensures parent_of (tid_of t) t == None)
  = match t with
    | TNode i _ cs ->
      (if has_kid i cs then Preservation.has_kid_mem i cs else ());
      (if mem i (kid_ids cs) then kid_ids_sub i cs else ());
      Preservation.parent_all_absent i cs

let kids_at_in (q c:string) (t:tree)
  : Lemma (requires mem c (Preservation.kids_at q t)) (ensures mem c (ids t))
  = match find_in q t with
    | Some m -> kid_ids_sub c (kids_of m); find_in_sub q c t m
    | None -> ()

(* The children of a node `b` neither writes nor structure-writes, listed by id. *)
let kids_still (x:string) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ apply b t == Ok tb /\ mem x (ids t) /\
                    not (mem x (op_fp_in t b).content_writes) /\ not (mem x (op_fp_in t b).reads))
          (ensures Preservation.kids_at x tb == Preservation.kids_at x t)
  = match b with
    | InsertChild q n ->
      first_dup_none_iff n t;
      inter_nil_iff (ids n) (ids t);
      Preservation.ins_view q n t x
    | RemoveNode z ->
      find_in_some_iff z t;
      (match find_in z t, parent_of z t, find_in x t with
       | Some sub, Some pid, Some m ->
         Preservation.rem_view pid z t sub x;
         (if mem z (Preservation.kids_at x t) then Preservation.parent_kids x z t m else ());
         Preservation.drop_id_absent z (Preservation.kids_at x t)
       | _, _, _ -> find_in_some_iff x t)
    | MoveNode z np ->
      (match find_in z t, parent_of z t, find_in x t with
       | Some sub, Some pid, Some m ->
         Preservation.move_view z np t pid sub x;
         (if mem z (Preservation.kids_at x t) then Preservation.parent_kids x z t m else ());
         Preservation.drop_id_absent z (Preservation.kids_at x t)
       | _, _, _ -> find_in_some_iff x t)
    | ReorderChildren q ord ->
      find_in_some_iff q t;
      Preservation.reorder_view q ord t x
    | UpdateNode n -> Preservation.upd_view (tid_of n) (kind_of n) t x

let parent_still (x:string) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ apply b t == Ok tb /\ mem x (ids t) /\
                    not (mem x (op_fp_in t b).content_writes))
          (ensures parent_of x tb == parent_of x t)
  = match b with
    | InsertChild q n ->
      first_dup_none_iff n t;
      inter_nil_iff (ids n) (ids t);
      parent_ins x q n t
    | RemoveNode z ->
      find_in_some_iff z t;
      (match find_in z t, parent_of z t with
       | Some sub, Some pid -> parent_rem x pid z t sub
       | _, _ -> ())
    | MoveNode z np ->
      (match find_in z t, parent_of z t with
       | Some sub, Some pid ->
         move_ok z np t sub pid;
         move_applies z np t sub pid;
         if tid_of t = x then begin root_unparented t; root_unparented tb end
         else move_parent z np t sub pid x
       | _, _ -> ())
    | ReorderChildren q ord ->
      find_in_some_iff q t;
      wf_reorder_ok q ord t;
      parent_reorder x q ord t
    | UpdateNode n -> Preservation.parent_upd x (tid_of n) (kind_of n) t

(* ---- 12.7 a node's children are legal exactly when the per-node view says so ---- *)

let kid_legal (p:policy) (k:string) (t:tree) (c:string) : Tot bool =
  match Preservation.kind_at c t with
  | Some kc -> legal p k kc
  | None -> false

let rec legal_kids_list (p:policy) (k:string) (t:tree) (cs:list tree)
  : Lemma (requires forall (c:tree). mem c cs ==> find_in (tid_of c) t == Some c)
          (ensures legal_kids p k cs <==> (forall (c:string). mem c (kid_ids cs) ==> kid_legal p k t c))
          (decreases cs)
  = match cs with
    | [] -> ()
    | c :: r ->
      assert (mem c cs);
      legal_kids_list p k t r

let legal_kids_view (p:policy) (k x:string) (t e:tree)
  : Lemma (requires wf t /\ find_in x t == Some e)
          (ensures legal_kids p k (kids_of e) <==>
                   (forall (c:string). mem c (Preservation.kids_at x t) ==> kid_legal p k t c))
  = Preservation.find_in_wf x t e;
    find_in_id x t e;
    let aux (c:tree) : Lemma (requires mem c (kids_of e)) (ensures find_in (tid_of c) t == Some c)
      = (match e with
         | TNode _ _ cs ->
           Preservation.find_all_kid cs c;
           kid_ids_of_mem c cs;
           kid_ids_sub (tid_of c) cs);
        Preservation.find_in_trans x (tid_of c) t e in
    FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
    legal_kids_list p k t (kids_of e)

(* ---- 12.8 the pair, clause by clause ---- *)

let split_fp (p:policy) (a b:op) (t:tree)
  : Lemma (requires is_leaf a /\ is_leaf b /\ independent (pfp_in p t a) (pfp_in p t b))
          (ensures independent (op_fp_in t a) (op_fp_in t b) /\ independent (beyond p t a) (op_fp_in t b) /\
                   independent (op_fp_in t a) (beyond p t b) /\ independent (beyond p t a) (beyond p t b))
  = independent_union_left (op_fp_in t a) (beyond p t a) (pfp_in p t b);
    independent_union_right (op_fp_in t a) (op_fp_in t b) (beyond p t b);
    independent_union_right (beyond p t a) (op_fp_in t b) (beyond p t b)

(* `beyond` is what it was, beside an independent step. *)
#push-options "--using_facts_from '* -DagFold.independent'"
let beyond_still (p:policy) (a b:op) (t ta tb:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ apply a t == Ok ta /\ apply b t == Ok tb /\
                    independent (pfp_in p t a) (pfp_in p t b))
          (ensures beyond p tb a == beyond p t a)
  = split_fp p a b t;
    all_leaf_in a b t;
    Preservation.apply_preserves_wf b t;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (clash_content (op_fp_in t a) (op_fp_in t b)));
    match a with
    | UpdateNode n ->
      let x = tid_of n in
      find_in_some_iff x t;
      unwritten b t tb x;
      find_in_some_iff x tb;
      parent_still x b t tb
    | RemoveNode x ->
      find_in_some_iff x t;
      unwritten b t tb x;
      find_in_some_iff x tb;
      (match find_in x t, find_in x tb with
       | Some sub, Some sub' ->
         assert (ids sub' == ids sub);
         sub_labels (decls_of p) x t sub;
         sub_labels (decls_of p) x tb sub';
         let aux (i:string) : Lemma (requires mem i (ids sub))
                                    (ensures Preservation.kind_at i tb == Preservation.kind_at i t)
           = find_in_sub x i t sub; unwritten b t tb i in
         FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
         labs_agree (decls_of p) tb t (ids sub)
       | _, _ -> ())
    | _ -> ()
#pop-options

(* A child of `x` keeps its kind beside a step that neither writes nor reads `x`: under a grammar a
   rewrite of the child would read `x`, its parent. *)
let kid_still (p:policy) (x c:string) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ Some? p.grammar /\ apply b t == Ok tb /\ mem x (ids t) /\
                    not (mem x (op_fp_in t b).content_writes) /\ not (mem x (op_fp_in t b).reads) /\
                    not (mem x (beyond p t b).reads) /\ mem c (Preservation.kids_at x t))
          (ensures mem c (Preservation.kids_at x tb) /\
                   Preservation.kind_at c tb == Preservation.kind_at c t)
  = kids_still x b t tb;
    kids_at_in x c t;
    kids_at_in x c tb;
    leaf_view b t tb c;
    match b with
    | UpdateNode m ->
      (match find_in x t with
       | Some e -> Preservation.parent_kids x c t e
       | None -> ());
      find_in_some_iff c t
    | _ -> ()

(* So the kinds beneath a rewritten node, which the rewrite must hold, are as they were. *)
let kids_legal_still (p:policy) (k x:string) (b:op) (t tb e e':tree)
  : Lemma (requires wf t /\ wf tb /\ is_leaf b /\ Some? p.grammar /\ apply b t == Ok tb /\
                    find_in x t == Some e /\ find_in x tb == Some e' /\ mem x (ids t) /\
                    not (mem x (op_fp_in t b).content_writes) /\ not (mem x (op_fp_in t b).reads) /\
                    not (mem x (beyond p t b).reads) /\ legal_kids p k (kids_of e))
          (ensures legal_kids p k (kids_of e'))
  = legal_kids_view p k x t e;
    legal_kids_view p k x tb e';
    kids_still x b t tb;
    let aux (c:string) : Lemma (requires mem c (Preservation.kids_at x tb)) (ensures kid_legal p k tb c)
      = kid_still p x c b t tb in
    FStar.Classical.forall_intro (FStar.Classical.move_requires aux)

(* The parent's side of a rewrite's check. *)
let parent_legal (p:policy) (n t:tree) : Tot bool =
  match parent_of (tid_of n) t with
  | Some q -> (match find_in q t with
               | Some h -> legal p (kind_of h) (kind_of n)
               | None -> true)
  | None -> true

let parent_legal_still (p:policy) (n:tree) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ apply b t == Ok tb /\ mem (tid_of n) (ids t) /\
                    not (mem (tid_of n) (op_fp_in t b).content_writes) /\
                    (match parent_of (tid_of n) t with
                     | Some q -> not (mem q (op_fp_in t b).content_writes)
                     | None -> True) /\ parent_legal p n t)
          (ensures parent_legal p n tb)
  = parent_still (tid_of n) b t tb;
    match parent_of (tid_of n) t with
    | Some q ->
      Preservation.parent_of_mem (tid_of n) t q;
      find_in_some_iff q t;
      unwritten b t tb q
    | None -> ()

let update_legal (p:policy) (n t e:tree)
  : Lemma (requires find_in (tid_of n) t == Some e)
          (ensures step_legal p (UpdateNode n) t == (parent_legal p n t && legal_kids p (kind_of n) (kids_of e)))
  = ()

#push-options "--using_facts_from '* -DagFold.independent'"
let legal_still_update (p:policy) (n:tree) (b:op) (t ta tb:tree)
  : Lemma (requires wf t /\ wf tb /\ is_leaf b /\ apply (UpdateNode n) t == Ok ta /\ apply b t == Ok tb /\
                    independent (pfp_in p t (UpdateNode n)) (pfp_in p t b) /\ step_legal p (UpdateNode n) t)
          (ensures step_legal p (UpdateNode n) tb)
  = let a = UpdateNode n in
    let x = tid_of n in
    split_fp p a b t;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (clash_content (op_fp_in t a) (op_fp_in t b)));
    FStar.Classical.forall_intro (FStar.Classical.move_requires (clash_content (beyond p t a) (op_fp_in t b)));
    FStar.Classical.forall_intro (FStar.Classical.move_requires (clash_content (op_fp_in t a) (beyond p t b)));
    find_in_some_iff x t;
    unwritten b t tb x;
    find_in_some_iff x tb;
    match find_in x t, find_in x tb with
    | Some e, Some e' ->
      update_legal p n t e;
      update_legal p n tb e';
      if None? p.grammar then legal_kids_free p (kind_of n) (kids_of e')
      else begin
        parent_legal_still p n b t tb;
        kids_legal_still p (kind_of n) x b t tb e e'
      end
    | _, _ -> ()
#pop-options

let legal_still_insert (p:policy) (q:string) (n:tree) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ apply b t == Ok tb /\ mem q (ids t) /\
                    not (mem q (op_fp_in t b).content_writes) /\ step_legal p (InsertChild q n) t)
          (ensures step_legal p (InsertChild q n) tb)
  = find_in_some_iff q t; unwritten b t tb q

let legal_still_move (p:policy) (x np:string) (b:op) (t tb:tree)
  : Lemma (requires wf t /\ is_leaf b /\ apply b t == Ok tb /\ mem x (ids t) /\ mem np (ids t) /\
                    not (mem x (op_fp_in t b).content_writes) /\ not (mem np (op_fp_in t b).content_writes) /\
                    step_legal p (MoveNode x np) t)
          (ensures step_legal p (MoveNode x np) tb)
  = find_in_some_iff x t; find_in_some_iff np t;
    unwritten b t tb x; unwritten b t tb np

(* A step the policy finds legal at `t` is legal after an independent one. *)
#push-options "--using_facts_from '* -DagFold.independent'"
let legal_still (p:policy) (a b:op) (t ta tb:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ apply a t == Ok ta /\ apply b t == Ok tb /\
                    independent (pfp_in p t a) (pfp_in p t b) /\ step_legal p a t)
          (ensures step_legal p a tb)
  = Preservation.apply_preserves_wf b t;
    split_fp p a b t;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (clash_content (op_fp_in t a) (op_fp_in t b)));
    match a with
    | InsertChild q n -> legal_still_insert p q n b t tb
    | MoveNode x np -> move_fp_in t x np; legal_still_move p x np b t tb
    | UpdateNode n -> legal_still_update p n b t ta tb
    | _ -> ()
#pop-options

(* And a step that leaves no reference hanging at `t` leaves none after an independent one: a
   declaration it drops there is one its footprint writes, so the other neither drops it too nor
   brings in a reference to it. *)
let refs_still (p:policy) (a b:op) (t ta tb tab:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ apply a t == Ok ta /\ apply b t == Ok tb /\
                    apply a tb == Ok tab /\ apply b ta == Ok tab /\
                    independent (pfp_in p t a) (pfp_in p t b) /\ step_refs_ok p a t ta)
          (ensures step_refs_ok p a tb tab)
  = let df = decls_of p in
    let rf = refs_of p in
    split_fp p a b t;
    independent_sym (pfp_in p t a) (pfp_in p t b);
    beyond_still p a b t ta tb;
    beyond_still p b a t tb ta;
    Preservation.apply_preserves_wf a t;
    Preservation.apply_preserves_wf b t;
    inter_nil_iff (beyond p t a).content_writes (beyond p t b).content_writes;
    inter_nil_iff (beyond p t a).content_writes (beyond p t b).reads;
    inter_nil_iff (diff (lab df t) (lab df ta)) (lab rf ta);
    inter_nil_iff (diff (lab df tb) (lab df tab)) (lab rf tab);
    match a with
    | RemoveNode _ | UpdateNode _ ->
      let aux (d:string) : Lemma (requires mem d (lab df tb) /\ not (mem d (lab df tab)) /\ mem d (lab rf tab))
                                 (ensures False)
        = losses p a tb tab d;
          (if mem d (lab df ta) then losses p b ta tab d else ());
          (if mem d (lab rf ta) then () else gains p b ta tab d);
          written_was_declared p a t ta d in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
    | _ -> ()

(* ---- 12.9 the leaf pair, and section 11's lift over the policy engine ---- *)

let pstep_in (p:policy) (a b:op) (t:tree) : prop =
  match papply p a t, papply p b t with
  | Ok ta, Ok tb ->
    Ok? (papply p b ta) /\ papply p b ta == papply p a tb /\
    pfp_in p ta b == pfp_in p t b /\ pfp_in p tb a == pfp_in p t a
  | _, _ -> True

let leaf_pair (p:policy) (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ is_leaf b /\ independent (pfp_in p t a) (pfp_in p t b))
          (ensures pstep_in p a b t)
  = match papply p a t, papply p b t with
    | Ok ta, Ok tb ->
      split_fp p a b t;
      all_leaf_in a b t;
      independent_sym (pfp_in p t a) (pfp_in p t b);
      beyond_still p a b t ta tb;
      beyond_still p b a t tb ta;
      legal_still p a b t ta tb;
      legal_still p b a t tb ta;
      (match apply a tb with
       | Ok tab ->
         refs_still p a b t ta tb tab;
         refs_still p b a t tb ta tab
       | Error _ -> ())
    | _, _ -> ()

let pfp_cons (p:policy) (t:tree) (o:op) (r:list op) (t1:tree)
  : Lemma (requires papply p o t == Ok t1)
          (ensures pfp_in p t (Batch (o :: r)) == union_fp (pfp_in p t o) (pfp_in p t1 (Batch r)))
  = papply_refines p o t

let papply_wf (p:policy) (o:op) (t:tree)
  : Lemma (requires wf t) (ensures (match papply p o t with Ok t' -> wf t' | Error _ -> True))
  = papply_refines p o t; Preservation.apply_preserves_wf o t

let rec leaf_vs_any_pol (p:policy) (a b:op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ independent (pfp_in p t a) (pfp_in p t b))
          (ensures pstep_in p a b t) (decreases b)
  = match b with
    | Batch os -> leaf_vs_script_pol p a os t
    | _ -> leaf_pair p a b t
and leaf_vs_script_pol (p:policy) (a:op) (os:list op) (t:tree)
  : Lemma (requires wf t /\ is_leaf a /\ independent (pfp_in p t a) (pfp_in p t (Batch os)))
          (ensures pstep_in p a (Batch os) t) (decreases os)
  = match os with
    | [] -> ()
    | b1 :: bs ->
      (match papply p b1 t with
       | Error _ -> ()
       | Ok t1 ->
         pfp_cons p t b1 bs t1;
         independent_union_right (pfp_in p t a) (pfp_in p t b1) (pfp_in p t1 (Batch bs));
         leaf_vs_any_pol p a b1 t;
         papply_wf p b1 t;
         (match papply p a t with
          | Error _ -> ()
          | Ok ta ->
            leaf_vs_script_pol p a bs t1;
            (match papply p (Batch bs) t1 with
             | Error _ -> ()
             | Ok tb ->
               (match papply p b1 ta with
                | Ok ta1 -> pfp_cons p ta b1 bs ta1
                | Error _ -> ()))))

let pbatch_step (p:policy) (o:op) (r:list op) (b:op) (t to tb ta tb1:tree)
  : Lemma (requires papply p o t == Ok to /\ papply p b t == Ok tb
                    /\ papply p (Batch r) to == Ok ta /\ papply p o tb == Ok tb1
                    /\ pstep_in p o b t /\ pstep_in p (Batch r) b to)
          (ensures pstep_in p (Batch (o :: r)) b t)
  = pfp_cons p t o r to;
    pfp_cons p tb o r tb1

let pbatch_refused (p:policy) (o:op) (r:list op) (b:op) (t to:tree)
  : Lemma (requires papply p o t == Ok to /\ Error? (papply p (Batch r) to))
          (ensures pstep_in p (Batch (o :: r)) b t)
  = ()

#push-options "--z3rlimit 100"
let rec any_vs_any_pol (p:policy) (a b:op) (t:tree)
  : Lemma (requires wf t /\ independent (pfp_in p t a) (pfp_in p t b))
          (ensures pstep_in p a b t) (decreases a)
  = match a with
    | Batch os -> script_vs_any_pol p os b t
    | _ -> leaf_vs_any_pol p a b t
and script_vs_any_pol (p:policy) (os:list op) (b:op) (t:tree)
  : Lemma (requires wf t /\ independent (pfp_in p t (Batch os)) (pfp_in p t b))
          (ensures pstep_in p (Batch os) b t) (decreases os)
  = match os with
    | [] -> ()
    | o :: r ->
      (match papply p o t with
       | Error _ -> ()
       | Ok to ->
         pfp_cons p t o r to;
         independent_union_left (pfp_in p t o) (pfp_in p to (Batch r)) (pfp_in p t b);
         any_vs_any_pol p o b t;
         papply_wf p o t;
         (match papply p b t with
          | Error _ -> ()
          | Ok tb ->
            script_vs_any_pol p r b to;
            (match papply p (Batch r) to with
             | Error _ -> pbatch_refused p o r b t to
             | Ok ta ->
               (match papply p o tb with
                | Ok tb1 -> pbatch_step p o r b t to tb ta tb1
                | Error _ -> ()))))
#pop-options

(* THE THEOREM. Two operations each accepted from `t` under `p`, and independent there, are both
   accepted in either order and reach the same tree. It says nothing of an operation refused alone. *)
let pstep (p:policy) (a b:op) (t:tree) : prop =
  Ok? (papply p a t) ==> Ok? (papply p b t) ==>
  (Ok? (bind (papply p a t) (papply p b)) /\
   bind (papply p a t) (papply p b) == bind (papply p b t) (papply p a))

let footprint_in_policy_sound (p:policy) (a b:op) (t:tree)
  : Lemma (requires wf t /\ independent (pfp_in p t a) (pfp_in p t b)) (ensures pstep p a b t)
  = any_vs_any_pol p a b t

let footprint_in_policy_sound_scripts (p:policy) (a b:list op) (t:tree)
  : Lemma (requires wf t /\ independent (pfp_in_all p t a) (pfp_in_all p t b))
          (ensures pstep p (Batch a) (Batch b) t)
  = footprint_in_policy_sound p (Batch a) (Batch b) t

let footprint_in_policy_stable (p:policy) (a b:op) (t ta:tree)
  : Lemma (requires wf t /\ independent (pfp_in p t a) (pfp_in p t b)
                    /\ papply p a t == Ok ta /\ Ok? (papply p b t))
          (ensures pfp_in p ta b == pfp_in p t b)
  = any_vs_any_pol p a b t

(* ---- 12.10 the pairs the plain arms freed ---- *)

(* D262.3's first pair: under a grammar, a rewrite of a node and one of its parent. *)
let grammar_parent_child_dependent (p:policy) (n m:tree) (t:tree)
  : Lemma (requires Some? p.grammar /\ has_id (tid_of m) t /\ has_id (tid_of n) t /\
                    parent_of (tid_of n) t == Some (tid_of m))
          (ensures not (independent (pfp_in p t (UpdateNode n)) (pfp_in p t (UpdateNode m))))
  = find_in_some_iff (tid_of n) t; find_in_some_iff (tid_of m) t;
    inter_nil_iff (pfp_in p t (UpdateNode m)).content_writes (pfp_in p t (UpdateNode n)).reads

(* The other two it names, and the one it does not: an operation that drops a declaration beside
   one that refers to it, and beside one that drops the same name. *)
let dropper_dependent (p:policy) (a b:op) (t:tree) (d:string)
  : Lemma (requires is_leaf a /\ is_leaf b /\ mem d (beyond p t a).content_writes /\
                    (mem d (beyond p t b).reads \/ mem d (beyond p t b).content_writes))
          (ensures not (independent (pfp_in p t a) (pfp_in p t b)))
  = inter_nil_iff (pfp_in p t a).content_writes (pfp_in p t b).reads;
    inter_nil_iff (pfp_in p t a).content_writes (pfp_in p t b).content_writes
