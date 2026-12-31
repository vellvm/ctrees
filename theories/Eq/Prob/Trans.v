(*|
=======================================================
Probabilistic transition relation over concurrent trees
=======================================================

[Eq.Main.Trans] reads [Br c k] as a nondeterministic choice: a tree steps by
picking one branch. Here branches are random draws, whose meaning in a carrier
[M] of subdistributions (see [Event.Prob]) is given by [MonadBr B M]. A tree
steps by taking every branch, and the result of a transition is a
subdistribution over pairs of a label and the state that follows it. States and
labels are those of [Eq.Main.Trans].

The subdistribution is joint over labels and states, rather than one per label:
relating returned values by a relation that is not functional needs the joint
one.

.. coq:: none
|*)

From Stdlib Require Import Setoid Morphisms.

From CTree Require Import
     CTree
     Eq.Equ
     Eq.Main.Trans
     Event.Sum
     Event.Prob
     Utils.Classes.

Import CTree.
Import ProbNotations.

Set Implicit Arguments.

(*|
.. coq::
|*)
Section PTrans.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M} {X : Type}.

  Abbreviation move := (label E X * S E B X)%type.

(*|
Derivations
-----------
A derivation crosses finitely many layers of [Guard] and [Br], and may cut off
any branch with weight zero. Cutting is needed: a tree such as a loop that
retries until a draw succeeds has an infinite silent path, so no derivation
finishes all of its branches. Nothing is lost, since the transition of a tree is
the supremum of its derivations.
|*)
  Inductive ptransR : ctree' E B X -> M move -> Prop :=
  | PTranscut ot : ptransR ot pzero
  | PTransval r : ptransR (RetF r) (ret (val r, Active Stuck))
  | PTransstep t : ptransR (StepF t) (ret (τ, Active t))
  | PTransask {Y} (e : E Y) k : ptransR (VisF e k) (ret (ask e, Passive e k))
  | PTransguard t μ : ptransR (observe t) μ -> ptransR (GuardF t) μ
  | PTransbr {Y} (c : B Y) k ν :
      (forall y, ptransR (observe (k y)) (ν y)) ->
      ptransR (BrF c k) (mbr c >>=p ν).

(*|
The transition as a function
----------------------------
[pnext_n n t] crosses at most [n] layers and cuts off what lies below, and
[pnext t] is the limit.
|*)
  Definition pnextF (f : ctree E B X -> M move) (ot : ctree' E B X) : M move :=
    match ot with
    | RetF r => ret (val r, Active Stuck)
    | StuckF => pzero
    | StepF t => ret (τ, Active t)
    | VisF e k => ret (ask e, Passive e k)
    | GuardF t => f t
    | BrF c k => mbr c >>=p (fun y => f (k y))
    end.

  Fixpoint pnext_n (n : nat) (t : ctree E B X) : M move :=
    match n with
    | O => pzero
    | Datatypes.S n => pnextF (pnext_n n) (observe t)
    end.

  Lemma pnextF_mono (f g : ctree E B X -> M move) ot :
    (forall t, f t <=p g t) -> pnextF f ot <=p pnextF g ot.
  Proof.
    intro H. destruct ot; cbn; try reflexivity; [apply H|].
    apply pbind_mono; [reflexivity | intro; apply H].
  Qed.

  Lemma pnext_chain t : pchain (fun n => pnext_n n t).
  Proof.
    intro n; revert t; induction n as [|n IH]; intro t; [apply pzero_le | now apply pnextF_mono].
  Qed.

  Definition pnext (t : ctree E B X) : M move := plub _ (pnext_chain t).

  Lemma pnext_ub n t : pnext_n n t <=p pnext t.
  Proof. exact (plub_ub (pnext_chain t) n). Qed.

  Lemma pnext_least t z : (forall n, pnext_n n t <=p z) -> pnext t <=p z.
  Proof. apply plub_least. Qed.

(*|
The transition relation
-----------------------
A tree has one transition, the supremum of its derivations. A state that waits
for an answer has one per answer.
|*)
  Definition ptrans (s : S E B X) (μ : M move) : Prop :=
    match s with
    | Active t =>
        (forall ν, ptransR (observe t) ν -> ν <=p μ) /\
        (forall ξ, (forall ν, ptransR (observe t) ν -> ν <=p ξ) -> μ <=p ξ)
    | Passive e k => exists y, μ ==p ret (rcv e y, Active (k y))
    end.

  Theorem pnext_unfold t : pnext t ==p pnextF pnext (observe t).
  Proof.
    split.
    - apply pnext_least; intros [|n]; [apply pzero_le | apply pnextF_mono, pnext_ub].
    - assert (H : forall n, pnextF (pnext_n n) (observe t) <=p pnext t)
        by (intro n; exact (pnext_ub (Datatypes.S n) t)).
      destruct (observe t); cbn in *; try exact (H O).
      + apply pnext_least, H.
      + apply pbind_lub_r, H.
  Qed.

  Lemma pnext_observe t u : observe t = observe u -> pnext t ==p pnext u.
  Proof. intro H. now rewrite pnext_unfold, H, <- pnext_unfold. Qed.

  Lemma pnext_ret x : pnext (Ret x) ==p ret (val x, Active Stuck).
  Proof. exact (pnext_unfold (Ret x)). Qed.

  Lemma pnext_guard t : pnext (Guard t) ==p pnext t.
  Proof. exact (pnext_unfold (Guard t)). Qed.

  Lemma pnext_br {Y} (c : B Y) k : pnext (Br c k) ==p mbr c >>=p (fun y => pnext (k y)).
  Proof. exact (pnext_unfold (Br c k)). Qed.

  Lemma ptransR_pnext_n n t : ptransR (observe t) (pnext_n n t).
  Proof.
    revert t; induction n as [|n IH]; intro t; [constructor|].
    cbn. destruct (observe t); cbn; constructor; intros; apply IH.
  Qed.

  Lemma ptransR_pnext ot μ : ptransR ot μ -> μ <=p pnextF pnext ot.
  Proof.
    induction 1 as [ot | | | | t μ _ IH | Y c k ν _ IH]; cbn; try reflexivity.
    - apply pzero_le.
    - now rewrite pnext_unfold.
    - apply pbind_mono; [reflexivity | intro y]. now rewrite pnext_unfold.
  Qed.

(*|
Hence a tree has exactly one transition, up to [==p].
|*)
  Theorem ptrans_active t μ : ptrans (Active t) μ <-> μ ==p pnext t.
  Proof.
    assert (UB : forall ν, ptransR (observe t) ν -> ν <=p pnext t)
      by (intros ν H; rewrite pnext_unfold; now apply ptransR_pnext).
    assert (LUB : forall ξ, (forall ν, ptransR (observe t) ν -> ν <=p ξ) -> pnext t <=p ξ)
      by (intros ξ H; apply pnext_least; intro n; apply H, ptransR_pnext_n).
    split.
    - intros [Hu Hl]. split; auto.
    - intro H. split; intros; rewrite H; auto.
  Qed.
End PTrans.

(*|
Sequencing
----------
|*)
Section Bind.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

  Definition bindS {E B X Y} (s : S E B X) (k : X -> ctree E B Y) : S E B Y :=
    match s with
    | Active t => Active (CTree.bind t k)
    | Passive e h => Passive e (fun a => CTree.bind (h a) k)
    end.

(*|
What becomes of a move of [t] in [CTree.bind t k].
|*)
  Definition bind_move {E B X Y} {W : MonadBr B M} (k : X -> ctree E B Y) (p : label E X * S E B X) :
    M (label E Y * S E B Y) :=
    match fst p with
    | val x => pnext (k x)
    | τ => ret (τ, bindS (snd p) k)
    | ask e => ret (ask e, bindS (snd p) k)
    | rcv e a => ret (rcv e a, bindS (snd p) k)
    end.

  Context {E B : Type -> Type} {W : MonadBr B M} {X Y : Type}.

  Lemma observe_bind (t : ctree E B X) (k : X -> ctree E B Y) :
    observe (CTree.bind t k) =
    match observe t with
    | RetF r => observe (k r)
    | StuckF => StuckF
    | StepF t => StepF (CTree.bind t k)
    | GuardF t => GuardF (CTree.bind t k)
    | VisF e h => VisF e (fun x => CTree.bind (h x) k)
    | BrF c h => BrF c (fun x => CTree.bind (h x) k)
    end.
  Proof. unfold observe; cbn; unfold observe. now destruct (_observe t). Qed.

(*|
The continuation gets at most the fuel of the whole.
|*)
  Lemma pnext_n_bind n (t : ctree E B X) (k : X -> ctree E B Y) :
    pnext_n n (CTree.bind t k) <=p
    pnext t >>=p (fun p => match fst p with val x => pnext_n n (k x) | _ => bind_move k p end).
  Proof.
    revert t; induction n as [|n IH]; intro t; [apply pzero_le|].
    assert (Fuel : forall t, pnext_n n (CTree.bind t k) <=p
      pnext t >>=p (fun p => match fst p with val x => pnext_n (Datatypes.S n) (k x) | _ => bind_move k p end)).
    { intro u. etransitivity; [apply IH|]. apply pbind_mono; [reflexivity|].
      intros [[] ?]; cbn [fst]; try reflexivity. apply pnext_chain. }
    rewrite (pnext_unfold t). cbn [pnext_n]. rewrite observe_bind.
    destruct (observe t); cbn [pnextF]; try (rewrite pbind_ret_l; reflexivity).
    - apply pzero_le.
    - apply Fuel.
    - rewrite pbind_assoc. apply pbind_mono; [reflexivity | intro; apply Fuel].
  Qed.

  Theorem pnext_bind (t : ctree E B X) (k : X -> ctree E B Y) :
    pnext (CTree.bind t k) ==p pnext t >>=p bind_move k.
  Proof.
    split.
    - apply pnext_least; intro n. etransitivity; [apply pnext_n_bind|].
      apply pbind_mono; [reflexivity|]. intros [[] ?]; cbn; try reflexivity. apply pnext_ub.
    - apply pbind_lub_l. intro n. revert t; induction n as [|n IH]; intro t; cbn [pnext_n].
      { rewrite pbind_zero. apply pzero_le. }
      rewrite (pnext_unfold (CTree.bind t k)), observe_bind.
      destruct (observe t); cbn [pnextF]; try (rewrite pbind_ret_l; reflexivity).
      + rewrite pbind_ret_l. cbn. now rewrite pnext_unfold.
      + apply pbind_zero.
      + apply IH.
      + rewrite pbind_assoc. apply pbind_mono; [reflexivity | intro; apply IH].
  Qed.

  Lemma ptrans_bind (s : S E B X) (k : X -> ctree E B Y) μ :
    ptrans s μ -> ptrans (bindS s k) (μ >>=p bind_move k).
  Proof.
    destruct s as [t | A e h].
    - intros H%ptrans_active. apply ptrans_active. now rewrite H, pnext_bind.
    - intros [y H]. exists y. now rewrite H, pbind_ret_l.
  Qed.

  Lemma ptrans_bind_inv (s : S E B X) (k : X -> ctree E B Y) ν :
    ptrans (bindS s k) ν -> exists μ, ptrans s μ /\ ν ==p μ >>=p bind_move k.
  Proof.
    destruct s as [t | A e h].
    - intros H%ptrans_active. exists (pnext t).
      split; [now apply ptrans_active | now rewrite H, pnext_bind].
    - intros [y H]. exists (ret (rcv e y, Active (h y))).
      split; [exists y; reflexivity | now rewrite H, pbind_ret_l].
  Qed.
End Bind.

(*|
Loops
-----
|*)
Section Iter.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M} {I R : Type} (step : I -> ctree E B (I + R)).

  Definition iter_k (lr : I + R) : ctree E B R :=
    match lr with inl i => Guard (CTree.iter step i) | inr r => Ret r end.

  Lemma pnext_iter i : pnext (CTree.iter step i) ==p (pnext (step i) >>=p bind_move iter_k : M _).
  Proof.
    rewrite <- pnext_bind. now apply pnext_observe.
  Qed.

(*|
The transition of a loop is below everything that absorbs one more round.
|*)
  Theorem pnext_iter_least (v : I -> M (label E R * S E B R)) :
    (forall i, pnext (step i) >>=p (fun p => match fst p with val (inl i) => v i | _ => bind_move iter_k p end) <=p v i) ->
    forall i, pnext (CTree.iter step i) <=p v i.
  Proof.
    intros H i. apply pnext_least; intro n. revert i.
    induction n as [|n IH]; intro i; [apply pzero_le|].
    transitivity (pnext_n (Datatypes.S n) (CTree.bind (step i) iter_k)); [reflexivity|].
    etransitivity; [apply pnext_n_bind|]. etransitivity; [|apply H].
    apply pbind_mono; [reflexivity|]. intros [[| | |[j|r]] ?]; cbn [fst]; try reflexivity.
    - apply IH.
    - apply (pnext_ub (Datatypes.S n) (iter_k (inr r))).
  Qed.
End Iter.
