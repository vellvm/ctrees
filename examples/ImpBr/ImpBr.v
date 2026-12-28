
From Stdlib Require Import
     Arith.PeanoNat
     Lists.List
     Strings.String
     Morphisms
     Setoid
     RelationClasses.

From Coinduction Require Import all.

From CTree Require Import
     CTree
     Eq
     Interp.Fold
     Interp.FoldCTree
     Interp.FoldStateT.

From CTreeExampleUtils Require StringEnv.

Import ListNotations.
Import CTreeNotations.
Local Open Scope ctree_scope.
Local Open Scope string_scope.

(*|
Imp manipulates a countable set of variables represented as [string]s:
|*)
Definition var : Set := string.

(*|
For simplicity, the language manipulates [nat]s as values.
|*)
Definition value : Type := nat.

Inductive expr : Type :=
| Var (_ : var)
| Lit (_ : value)
| Plus  (_ _ : expr)
| Minus (_ _ : expr)
| Mult  (_ _ : expr).

(*|
Imp with a non-deterministic branching statement
|*)
Inductive stmt : Type :=
| Assign (x : var) (e : expr)    (* x = e *)
| Seq    (a b : stmt)            (* a ; b *)
| If     (i : expr) (t e : stmt) (* if (i) then { t } else { e } *)
| While  (t : expr) (b : stmt)   (* while (t) { b } *)
| Branch (a b : stmt)            (* br { a } or { b } *)
| Skip                           (* ; *)
| Block
.

Variant MemE : Type -> Type :=
| rd (x : var) : MemE value
| wr (x : var) (v : value) : MemE unit.

Section Semantics.

  Abbreviation computation := (ctree MemE B2).

  Fixpoint denote_expr (e : expr) : computation value :=
    match e with
    | Var v     => trigger (rd v)
    | Lit n     => Ret n
    | Plus a b  => l <- denote_expr a ;; r <- denote_expr b ;; Ret (l + r)
    | Minus a b => l <- denote_expr a ;; r <- denote_expr b ;; Ret (l - r)
    | Mult a b  => l <- denote_expr a ;; r <- denote_expr b ;; Ret (l * r)
    end.

  Definition while (step : computation (unit + unit)) : computation unit :=
    CTree.iter (fun _ => step) tt.

  Definition is_true (v : value) : bool := if (v =? 0)%nat then false else true.

  Fixpoint denote_imp (s : stmt) : computation unit :=
    match s with
    | Assign x e =>  v <- denote_expr e ;; trigger (wr x v)
    | Seq a b    =>  denote_imp a ;; denote_imp b
    | If i t e   =>
      v <- denote_expr i ;;
      if is_true v then denote_imp t else denote_imp e

    | While t b =>
      while (v <- denote_expr t ;;
	         if is_true v
             then denote_imp b ;; Ret (inl tt)
             else Ret (inr tt))

    | Branch a b => br2 (denote_imp a) (denote_imp b)

    | Skip => Ret tt

    | Block => Stuck

    end.

  (* list of key value pairs *)
  Definition env := list (var * value)%type.

  Definition handle_imp : MemE ~> Monads.stateT env (ctree void1 B2) :=
    fun _ e s =>
      match e with
      | rd x => Ret (s, StringEnv.lookup x s)
      | wr x v => Ret (StringEnv.update x v s, tt)
      end.

  Definition interp_imp (t : computation _) : Monads.stateT env (ctree void1 B2) unit :=
    interp_state handle_imp t.

End Semantics.
Notation "⟦ c ⟧" := (denote_imp c).
Notation "'ℑ' c" := (interp_imp (denote_imp c)) (at level 10).

Section Theory.

(*|
  Given the direct translation of the [Branch] construction, the
  primitive equational theory that we have at the [ctree] level is
  straightforwardly lifted to the language level, more specifically
  at the level of uninterpreted ctrees.
|*)
  Lemma branch_commut : forall (a b : stmt),
      ⟦Branch a b⟧ ≃ ⟦Branch b a⟧.
  Proof.
    intros; apply br2_commut.
  Qed.

  Lemma branch_assoc : forall (a b c : stmt),
      ⟦Branch a (Branch b c)⟧ ≃ ⟦Branch (Branch a b) c⟧.
  Proof.
    intros; cbn.
    now rewrite br2_assoc.
  Qed.

  Lemma branch_idem : forall a : stmt,
      ⟦Branch a a⟧ ≃ ⟦a⟧.
  Proof.
    intros; apply br2_idem.
  Qed.

  Lemma branch_congr : forall a a' b b',
      ⟦a⟧ ≃ ⟦a'⟧ ->
      ⟦b⟧ ≃ ⟦b'⟧ ->
      ⟦Branch a b⟧ ≃ ⟦Branch a' b'⟧.
  Proof.
    intros. cbn. apply sbisim_br_id.
    intro; destruct x; rewrite ?H, ?H0; reflexivity.
  Qed.

  Lemma branch_block_l : forall a : stmt,
      ⟦Branch Block a⟧ ≃ ⟦a⟧.
  Proof.
    intros; apply br2_stuck_l.
  Qed.

  Lemma branch_block_r : forall a : stmt,
      ⟦Branch a Block⟧ ≃ ⟦a⟧.
  Proof.
    intros; apply br2_stuck_r.
  Qed.

(*|
  Strong bisimilarity at the uninterpreted level can be transported
  freely after interpretation via [interp_state_sbisim].
  For instance here transporting [branch_block_r].
|*)

  Lemma branch_block_r_interp : forall (a : stmt) s,
    ℑ (Branch a Block) s ≃
    ℑ a s.
  Proof.
    intros.
    unfold interp_imp.
    rewrite branch_block_r. reflexivity.
  Qed.

(*|
Finally, we can put bits together to prove that the programs [p3] and [br p2 or p3]
from Section 2 are indeed equivalent.
|*)
  Example branch_ex : forall s : env,
      ℑ (Branch
           (Seq
              (Assign "x" (Lit 0))
              (Assign "x" (Lit 1)))
           Block) s ≃
        ℑ (Assign "x" (Lit 1)) s.
  Proof with (unfold interp_imp).
    intros...
    rewrite branch_block_r_interp...
    rewrite 2 unfold_interp_state.
    cbn.
    repeat setoid_rewrite bind_ret_l.
    repeat setoid_rewrite sb_guard.
    cbn.
    rewrite interp_state_ret.
    unfold trigger. rewrite interp_state_vis.
    cbn. rewrite bind_ret_l, sbisim_guard.  
    cbn. rewrite interp_state_ret. 
    apply sbisim_gguard, sbisim_ret. 
    now rewrite StringEnv.update_update.
  Qed.

End Theory.
