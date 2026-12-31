(*|
==========================
Probabilistic bisimilarity
==========================

The analogue of [Eq.Main.SBisim] for the transitions of [Eq.Prob.Trans]. The
game is the usual one, but a transition leads to a subdistribution over moves
rather than to one move, so an answer has to be related by the lifting [prel]:

    pb L R s u  ≜  every transition [μ] of [s] is answered by a transition [ν]
                   of [u] such that [prel (moveR L R) μ ν], and conversely

Its greatest fixed point is [pbisim L], and [pbisimT L] is its restriction to
trees, written [t ≃p u] at the label relation [Leq]. A tree has exactly one
transition, [pnext t], hence [pbisim_active]: two trees are related when their
transitions are.

.. coq:: none
|*)

From Stdlib Require Import Setoid Morphisms.

From Coinduction Require Import all.

From CTree Require Import
     CTree
     Eq.Equ
     Eq.Main.Trans
     Event.Sum
     Event.Prob
     Utils.Classes
     Eq.Prob.Trans.

From RelationAlgebra Require Import
     rel srel.

Import CTree.
Import ProbNotations.

Set Implicit Arguments.

(*|
Definition
----------
|*)
Section PBisim.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E F C D : Type -> Type} {WC : MonadBr C M} {WD : MonadBr D M} {X Y : Type}.

  Definition moveR (L : hrel (label E X) (label F Y)) (R : hrel (S E C X) (S F D Y)) :
    hrel (label E X * S E C X) (label F Y * S F D Y) :=
    fun m n => L (fst m) (fst n) /\ R (snd m) (snd n).

  Definition pbF (L : lrel E F X Y) (R : S E C X -> S F D Y -> Prop) (s : S E C X) (u : S F D Y) : Prop :=
    (forall μ, ptrans s μ -> exists ν, ptrans (M := M) u ν /\ prel (moveR L R) μ ν) /\
    (forall ν, ptrans u ν -> exists μ, ptrans (M := M) s μ /\ prel (moveR L R) μ ν).

  Lemma prel_moveR_mono (L : hrel (label E X) (label F Y)) (R R' : S E C X -> S F D Y -> Prop)
      (μ : M _) (ν : M _) :
    (forall s u, R s u -> R' s u) -> prel (moveR L R) μ ν -> prel (moveR L R') μ ν.
  Proof. intro H. apply prel_mono. intros m n [? ?]; split; auto. Qed.

  Lemma pbF_mono L (R R' : S E C X -> S F D Y -> Prop) :
    (forall s u, R s u -> R' s u) -> forall s u, pbF L R s u -> pbF L R' s u.
  Proof.
    intros H s u [Fw Bw]; split.
    - intros μ (ν & ? & ?)%Fw. exists ν. split; [assumption | eapply prel_moveR_mono; eauto].
    - intros ν (μ & ? & ?)%Bw. exists μ. split; [assumption | eapply prel_moveR_mono; eauto].
  Qed.

  Definition pb (L : lrel E F X Y) : mon (S E C X -> S F D Y -> Prop) :=
    {| body := pbF L; Hbody := @pbF_mono L |}.

  Definition pbisim (L : lrel E F X Y) : S E C X -> S F D Y -> Prop := gfp (pb L).

  Definition pbisimT (L : lrel E F X Y) (t : ctree E C X) (u : ctree F D Y) : Prop :=
    pbisim L (Active t) (Active u).

  Lemma pbisim_unfold L s u : pbisim L s u <-> pbF L (pbisim L) s u.
  Proof. split; apply (gfp_fp (pb L)). Qed.

  Lemma pbisim_coind L (R : S E C X -> S F D Y -> Prop) :
    (forall s u, R s u -> pbF L R s u) -> forall s u, R s u -> pbisim L s u.
  Proof. intro H. exact (leq_gfp (pb L) R H). Qed.

  Lemma pbF_active L R (t : ctree E C X) (u : ctree F D Y) :
    pbF L R (Active t) (Active u) <-> prel (moveR L R) (pnext t) (pnext u).
  Proof.
    split.
    - intros [Fw _]. destruct (Fw (pnext t)) as (ν & Hν%ptrans_active & H); [now apply ptrans_active|].
      eapply prel_proper; [reflexivity | exact Hν | exact H].
    - intro H. split; intros μ Hμ%ptrans_active.
      + exists (pnext u). split; [now apply ptrans_active|].
        eapply prel_proper; [symmetry; exact Hμ | reflexivity | exact H].
      + exists (pnext t). split; [now apply ptrans_active|].
        eapply prel_proper; [reflexivity | symmetry; exact Hμ | exact H].
  Qed.

  Lemma pbF_passive (L : lrel E F X Y) (R : S E C X -> S F D Y -> Prop) {A} (e : E A) (f : F A) k h :
    (forall a, L (rcv e a) (rcv f a) /\ R (Active (k a)) (Active (h a))) ->
    pbF L R (Passive e k) (Passive f h).
  Proof.
    intro H.
    assert (Ha : forall a, prel (moveR L R)
      (ret (rcv e a, Active (k a)) : M _) (ret (rcv f a, Active (h a)))) by (intro a; apply prel_ret, H).
    split; intros μ [a Hμ]; [exists (ret (rcv f a, Active (h a))) | exists (ret (rcv e a, Active (k a)))];
      (split; [exists a; reflexivity|]).
    - eapply prel_proper; [symmetry; exact Hμ | reflexivity | apply Ha].
    - eapply prel_proper; [reflexivity | symmetry; exact Hμ | apply Ha].
  Qed.

  Theorem pbisim_active L (t : ctree E C X) (u : ctree F D Y) :
    pbisimT L t u <-> prel (moveR L (pbisim L)) (pnext t) (pnext u).
  Proof. unfold pbisimT. now rewrite pbisim_unfold, pbF_active. Qed.
End PBisim.

Module PBisimNotations.
  Infix "≃p" := (pbisimT Leq) (at level 70).
End PBisimNotations.
Import PBisimNotations.

(*|
Equivalence
-----------
|*)
Section Homogeneous.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M} {X : Type}.

  Lemma prel_ret_eq (R : S E B X -> S E B X -> Prop) l s u :
    R s u -> prel (moveR (@Leq E X) R) (ret (l, s) : M _) (ret (l, u)).
  Proof. intro H. apply prel_ret. split; [now apply Leq_eq | exact H]. Qed.

  #[global] Instance pbisim_equiv : Equivalence (pbisim (M := M) (@Leq E X) : relation (S E B X)).
  Proof.
    split.
    - intro s. apply pbisim_coind with (R := eq); [clear s | reflexivity]. intros s ? <-.
      assert (H : forall μ : M _, prel (moveR (@Leq E X) (@eq (S E B X))) μ μ).
      { intro μ. apply prel_mono with (R := eq); [| now apply prel_eq].
        intros m ? <-. split; [now apply Leq_eq | reflexivity]. }
      split; intros μ Hμ; exists μ; auto.
    - intros s u H. apply pbisim_coind with (R := fun u s => pbisim (M := M) Leq s u); [| exact H].
      clear s u H. intros u s [Fw Bw]%pbisim_unfold.
      assert (H : forall μ ν : M _, prel (moveR (@Leq E X) (pbisim (M := M) Leq)) μ ν ->
        prel (moveR (@Leq E X) (fun u s : S E B X => pbisim (M := M) Leq s u)) ν μ).
      { intros μ ν H%prel_sym. revert H. apply prel_mono.
        intros m n [Hl Hs]. split; [now apply Leq_eq; symmetry; apply Leq_eq | exact Hs]. }
      split.
      + intros μ (ν & ? & ?)%Bw. exists ν; auto.
      + intros μ (ν & ? & ?)%Fw. exists ν; auto.
    - intros s u v H1 H2.
      apply pbisim_coind with (R := fun s v => exists u, pbisim (M := M) Leq s u /\ pbisim (M := M) Leq u v);
        [| now exists u].
      clear s u v H1 H2. intros s v (u & [Fw1 Bw1]%pbisim_unfold & [Fw2 Bw2]%pbisim_unfold).
      assert (H : forall μ ν ξ : M _, prel (moveR (@Leq E X) (pbisim (M := M) Leq)) μ ν ->
        prel (moveR (@Leq E X) (pbisim (M := M) Leq)) ν ξ ->
        prel (moveR (@Leq E X)
          (fun s v : S E B X => exists u, pbisim (M := M) Leq s u /\ pbisim (M := M) Leq u v)) μ ξ).
      { intros μ ν ξ Hμ Hξ. eapply prel_mono; [| exact (prel_comp _ _ _ _ _ Hμ Hξ)].
        intros m n (p & [Hl1%Leq_eq ?] & [Hl2%Leq_eq ?]). split; [apply Leq_eq; congruence | eauto]. }
      split.
      + intros μ (ν & (ξ & ? & ?)%Fw2 & ?)%Fw1. exists ξ; eauto.
      + intros ξ (ν & (μ & ? & ?)%Bw1 & ?)%Bw2. exists μ; eauto.
  Qed.

  Lemma pnext_pbisim (t u : ctree E B X) : pnext t ==p pnext u -> pbisimT (M := M) Leq t u.
  Proof.
    intros H%prel_eq. apply pbisim_active. revert H. apply prel_mono.
    intros m ? <-. split; [now apply Leq_eq | reflexivity].
  Qed.

(*|
[pbisim] contains the structural equality of trees.
|*)
  Lemma Seq_pbisim (s u : S E B X) : Seq s u -> pbisim (M := M) Leq s u.
  Proof.
    apply pbisim_coind. clear s u. intros s u [t t' EQ | A e k g EQ].
    - apply (proj2 (pbF_active _ _ _ _)), prel_lub. intro n.
      revert t t' EQ; induction n as [|n IH]; intros t t' EQ; [apply prel_zero|].
      apply (gfp_fp (fequ eq)) in EQ. cbn in *.
      destruct EQ as [x ? <- | | | | |]; cbn; try apply prel_zero; try apply prel_ret_eq.
      + reflexivity.
      + now apply IH.
      + now constructor.
      + now constructor.
      + eapply prel_bind; [now apply prel_eq|]. intros x ? <-. apply IH, REL.
    - apply pbF_passive. intro a. split; [now apply Leq_eq | constructor; apply EQ].
  Qed.
End Homogeneous.

(*|
Silent nodes
------------
A branch signature has no unit nor sequencing of its own, so each law about
draws asks for the one equation between meanings that it relies on.
|*)
Section Silent.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M}.

  Lemma pbisim_guard {X} (t : ctree E B X) : pbisimT (M := M) Leq (Guard t) t.
  Proof. apply pnext_pbisim, pnext_guard. Qed.

  Lemma pbisim_br_ret {X Y} (c : B Y) (y : Y) (k : Y -> ctree E B X) :
    mbr c ==p (ret y : M Y) -> pbisimT (M := M) Leq (Br c k) (k y).
  Proof. intro H. apply pnext_pbisim. now rewrite pnext_br, H, pbind_ret_l. Qed.

  Lemma pbisim_br_bind {X Y Z} (c : B Y) (f : Y -> B Z) (d : B Z) (k : Z -> ctree E B X) :
    mbr d ==p (mbr c >>=p (fun y => mbr (f y)) : M Z) ->
    pbisimT (M := M) Leq (Br d k) (Br c (fun y => Br (f y) k)).
  Proof.
    intro H. apply pnext_pbisim. rewrite !pnext_br, H, pbind_assoc.
    apply pbind_proper; [reflexivity | intro y]. now rewrite pnext_br.
  Qed.
End Silent.

(*|
Congruence
----------
Two draws may differ, and even range over different types, as long as they can
be related.
|*)
Section Congruence.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E F C D : Type -> Type} {WC : MonadBr C M} {WD : MonadBr D M} {X Y : Type}.
  Implicit Type L : lrel E F X Y.

  Lemma pbisim_stuck L : pbisimT (M := M) L (Stuck : ctree E C X) (Stuck : ctree F D Y).
  Proof.
    apply pbisim_active. eapply prel_proper; [symmetry; apply pnext_unfold .. | apply prel_zero].
  Qed.

  Lemma pbisim_ret L x y : RR L x y -> pbisimT (M := M) L (Ret x : ctree E C X) (Ret y : ctree F D Y).
  Proof.
    intro H. apply pbisim_active. eapply prel_proper; [symmetry; apply pnext_ret .. |].
    apply prel_ret. split; [now constructor | apply pbisim_stuck].
  Qed.

  Lemma pbisim_step L (t : ctree E C X) (u : ctree F D Y) :
    pbisimT (M := M) L t u -> pbisimT (M := M) L (Step t) (Step u).
  Proof.
    intro H. apply pbisim_active. eapply prel_proper; [symmetry; apply pnext_unfold .. |].
    apply prel_ret. split; [constructor | exact H].
  Qed.

  Lemma pbisim_vis (Q : rel X Y) {A} (e : E A) (k : A -> ctree E C X) (h : A -> ctree E D Y) :
    (forall a, pbisimT (M := M) (Lvrel Q) (k a) (h a)) -> pbisimT (M := M) (Lvrel Q) (Vis e k) (Vis e h).
  Proof.
    intro H. apply pbisim_active. eapply prel_proper; [symmetry; apply pnext_unfold .. |].
    apply prel_ret. split; [constructor; constructor|]. apply pbisim_unfold. cbn [snd].
    apply pbF_passive. intro a. split; [constructor; constructor | apply H].
  Qed.

  Lemma pbisim_br L {A A'} (Q : A -> A' -> Prop) (c : C A) (d : D A')
      (k : A -> ctree E C X) (h : A' -> ctree F D Y) :
    prel Q (mbr c : M A) (mbr d) -> (forall a b, Q a b -> pbisimT (M := M) L (k a) (h b)) ->
    pbisimT (M := M) L (Br c k) (Br d h).
  Proof.
    intros Hc Hk. apply pbisim_active. eapply prel_proper; [symmetry; apply pnext_br .. |].
    eapply prel_bind; [exact Hc|]. intros a b Hab. now apply pbisim_active, Hk.
  Qed.

(*|
Sequencing is proved on states, where the candidate is closed under transitions.
|*)
  Section Bind.
    Context {X' Y' : Type} (L : lrel E F X' Y') (Q : rel X Y).
    Context (k : X -> ctree E C X') (h : Y -> ctree F D Y').
    Hypothesis Hkh : forall x y, Q x y -> pbisimT (M := M) L (k x) (h y).

    Let R (s' : S E C X') (u' : S F D Y') : Prop :=
      pbisim (M := M) L s' u' \/
      exists s u, pbisim (M := M) (upd_rel L Q) s u /\ s' = bindS s k /\ u' = bindS u h.

    Lemma bind_move_rel p q : moveR (upd_rel L Q) (pbisim (M := M) (upd_rel L Q)) p q ->
      prel (moveR L R) (bind_move k p : M _) (bind_move h q).
    Proof.
      destruct p as [l s], q as [l' u]. intros [Hl Hs]; cbn [fst snd] in *.
      assert (HR : R (bindS s k) (bindS u h)) by (right; eauto).
      destruct Hl as [| | | x y Hxy]; cbn.
      - apply prel_ret. split; [constructor | exact HR].
      - apply prel_ret. split; [now constructor | exact HR].
      - apply prel_ret. split; [now constructor | exact HR].
      - eapply prel_moveR_mono; [| now apply pbisim_active, Hkh]. now left.
    Qed.

    Lemma pbisim_bindS s u : pbisim (M := M) (upd_rel L Q) s u -> pbisim (M := M) L (bindS s k) (bindS u h).
    Proof.
      intro H. apply pbisim_coind with (R := R); [| right; eauto]. clear s u H.
      intros s' u' [H | (s & u & H & -> & ->)].
      - eapply pbF_mono; [| now apply pbisim_unfold]. now left.
      - apply pbisim_unfold in H as [Fw Bw]. split.
        + intros μ' (μ & (ν & Hν & H)%Fw & Hμ')%ptrans_bind_inv.
          exists (ν >>=p bind_move h). split; [now apply ptrans_bind|].
          eapply prel_proper; [symmetry; exact Hμ' | reflexivity |].
          exact (prel_bind _ _ _ _ _ _ H bind_move_rel).
        + intros ν' (ν & (μ & Hμ & H)%Bw & Hν')%ptrans_bind_inv.
          exists (μ >>=p bind_move k). split; [now apply ptrans_bind|].
          eapply prel_proper; [reflexivity | symmetry; exact Hν' |].
          exact (prel_bind _ _ _ _ _ _ H bind_move_rel).
    Qed.
  End Bind.

  Lemma pbisimT_bind {X' Y'} (L : lrel E F X' Y') (Q : rel X Y) (t : ctree E C X) (u : ctree F D Y)
      (k : X -> ctree E C X') (h : Y -> ctree F D Y') :
    pbisimT (M := M) (upd_rel L Q) t u -> (forall x y, Q x y -> pbisimT (M := M) L (k x) (h y)) ->
    pbisimT (M := M) L (CTree.bind t k) (CTree.bind u h).
  Proof. intros Htu Hkh. exact (pbisim_bindS _ _ Hkh Htu). Qed.
End Congruence.

(*|
Related trees have the same distribution over their next labels. This is how to
tell trees apart.
|*)
Theorem pbisim_labels {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}
    {E C D : Type -> Type} {WC : MonadBr C M} {WD : MonadBr D M} {X : Type}
    (t : ctree E C X) (u : ctree E D X) :
  pbisimT (M := M) Leq t u ->
  pnext t >>=p (fun m => ret (fst m)) ==p (pnext u >>=p (fun m => ret (fst m)) : M (label E X)).
Proof.
  intros H%pbisim_active. apply prel_eq. eapply prel_bind; [exact H|].
  intros m n [Hl%Leq_eq _]. now apply prel_ret.
Qed.

(*|
Rewriting
---------
|*)
Section Rewriting.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M}.

  #[global] Instance pbisimT_equiv {X} : Equivalence (pbisimT (M := M) (@Leq E X) : relation (ctree E B X)).
  Proof.
    unfold pbisimT; split; red; intros.
    - reflexivity.
    - now symmetry.
    - etransitivity; eauto.
  Qed.

  #[global] Instance equ_pbisimT {X} :
    subrelation (equ eq) (pbisimT (M := M) (@Leq E X) : relation (ctree E B X)).
  Proof. intros t u EQ. apply Seq_pbisim. now constructor. Qed.

  #[global] Instance bind_pbisimT {X Y} :
    Proper (pbisimT (M := M) Leq ==> pointwise_relation X (pbisimT (M := M) Leq) ==> pbisimT (M := M) Leq)
      (@CTree.bind E B X Y).
  Proof.
    intros t t' Ht k k' Hk. apply pbisimT_bind with (Q := eq); [exact Ht | intros x ? <-; apply Hk].
  Qed.
End Rewriting.

(*|
Trees that draw from the carrier
--------------------------------
Here the unit and the sequencing of the carrier are laws of the tree.
|*)
Section Draw.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

  Corollary pbisim_draw_ret {E X Y} (y : Y) (k : Y -> ctree E (draw M) X) : Br (ret y : M Y) k ≃p k y.
  Proof. now apply pbisim_br_ret. Qed.

  Corollary pbisim_draw_bind {E X Y Z} (m : M Y) (f : Y -> M Z) (k : Z -> ctree E (draw M) X) :
    Br (m >>=p f : M Z) k ≃p Br m (fun y => Br (f y) k).
  Proof. now apply pbisim_br_bind. Qed.
End Draw.
