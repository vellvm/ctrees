(*|
==========================================================
Strong simulation with demonic and angelic non-determinism
==========================================================
[trans] (see [Main.Trans]) resolves every [Br] node existentially: all
internal choices are demonic, and [ssim] (see [Main.SSim]) is the
corresponding simulation.

This file splits the branching effect in two, [Dem +' Ang]: [Br (inl1 d) k]
is a demonic choice, [Br (inr1 a) k] an angelic one. The LTS is generalised
accordingly, once: [atrans s P] states that the demonic choices of the state
[s] can be resolved so that every resolution of its angelic choices performs
a transition [(l, s')] satisfying [P]. Both polarities share every rule of
[atrans] but the one for [Br], and [trans] is the instance without angelic
choice ([atrans_trans]). The answer of the environment to a request
([rcv] transitions out of a [Passive] state) is resolved demonically, as in
[trans].

[ads] has the quantifier alternation of alternating simulation (Alur,
Henzinger, Kupferman, Vardi, CONCUR'98) and of the simulation of DimSum
(Sammler et al., POPL'23), in a strong form, one transition against one
transition: a demonic resolution of the left state is answered by a demonic
resolution of the right state, then every angelic choice of the right state
is answered by an angelic choice of the left state. Its greatest fixpoint
[adsim] is a preorder for which demonic choice is a join and angelic choice a
meet; it coincides with [ssim] on trees without angelic choice
([adsim_ssim]).

[sbisim] and [ssim] read every [Br] as demonic: they do not respect [adsim]
on trees with angelic choices, hence there is no up-to-[sbisim] principle.

.. coq::none
|*)
From Stdlib Require Import
     Basics
     RelationClasses
     Program.Equality.

From Coinduction Require Import all.

From ITree Require Import
     Indexed.Sum.

From CTree Require Import
     CTree
     Utils
     Eq.Equ
     Eq.Shallow
     Eq.Main.Trans
     Eq.Main.SSim.

From RelationAlgebra Require Export
     rel srel.

Import CoindNotations.
Import CTree.
Import CTreeNotations.
Import EquNotations.
Set Implicit Arguments.

#[local] Tactic Notation "step" := __step_equ || step.
#[local] Tactic Notation "step" "in" ident(H) := __step_in_equ H || step in H.

(*|
The transition relation
-----------------------
|*)
Section ATrans.

  Context {E Dem Ang : Type -> Type} {X : Type}.

  Abbreviation St := (@S E (Dem +' Ang) X).

(*|
[atransR P s]: the state [s] can reach [P]. It
- picks one branch of a demonic [Br];
- follows all branches of an angelic [Br];
- crawls through [Guard];
- picks one answer of the environment in a [Passive] state;
- stops at [Step], [Vis] and [Ret] nodes like [transR] does, the label and
  the target being in [P].
As for [transR], nodes are matched up to [equ].
|*)
  Inductive atransR (P : label E X -> St -> Prop) : St -> Prop :=

  | ATransBrD {Z} (d : Dem Z) x k t :
    t ≅ Br (inl1 d) k ->
    atransR P (Active (k x)) ->
    atransR P (Active t)

  | ATransBrA {Z} (a : Ang Z) k t :
    t ≅ Br (inr1 a) k ->
    (forall x, atransR P (Active (k x))) ->
    atransR P (Active t)

  | ATransGuard t t' :
    t ≅ Guard t' ->
    atransR P (Active t') ->
    atransR P (Active t)

  | ATransStep t t' u :
    t ≅ Step t' ->
    u ≅ t' ->
    P τ (Active u) ->
    atransR P (Active t)

  | ATransAsk {Z} (e : E Z) k t :
    t ≅ Vis e k ->
    P (ask e) (Passive e k) ->
    atransR P (Active t)

  | ATransRcv {Z} (e : E Z) x k u :
    u ≅ k x ->
    P (rcv e x) (Active u) ->
    atransR P (Passive e k)

  | ATransVal r t u :
    t ≅ Ret r ->
    u ≅ Stuck ->
    P (val r) (Active u) ->
    atransR P (Active t).

  Definition atrans (s : St) (P : label E X -> St -> Prop) : Prop :=
    atransR P s.

  Lemma atransR_equ P (t t' : ctree E (Dem +' Ang) X) :
    t ≅ t' -> atransR P (Active t) -> atransR P (Active t').
  Proof.
    intros EQ TR; dependent destruction TR;
      match goal with h : t ≅ _ |- _ => rewrite EQ in h end.
    - eapply ATransBrD; eassumption.
    - eapply ATransBrA; eassumption.
    - eapply ATransGuard; eassumption.
    - eapply ATransStep; eassumption.
    - eapply ATransAsk; eassumption.
    - eapply ATransVal; eassumption.
  Qed.

  Lemma atransR_seq P (s s' : St) :
    s ⩸ s' -> atransR P s -> atransR P s'.
  Proof.
    intros EQ TR; destruct EQ as [t u EQ | A e k g EQ].
    - now apply atransR_equ with t.
    - dependent destruction TR.
      eapply ATransRcv; [| eassumption].
      rewrite H. apply EQ.
  Qed.

(*|
[atrans] is closed under [Seq] (hence under [equ] on active states), and
upward closed.
|*)
  #[global] Instance atrans_seq : Proper (Seq ==> eq ==> iff) atrans.
  Proof.
    intros s s' EQ P ? <-. split; apply atransR_seq; [assumption | now symmetry].
  Qed.

  Lemma atrans_mono (s : St) (P Q : label E X -> St -> Prop) :
    (forall l s', P l s' -> Q l s') -> atrans s P -> atrans s Q.
  Proof.
    intros PQ TR; induction TR.
    - eapply ATransBrD; eauto.
    - eapply ATransBrA; eauto.
    - eapply ATransGuard; eauto.
    - eapply ATransStep; eauto.
    - eapply ATransAsk; eauto.
    - eapply ATransRcv; eauto.
    - eapply ATransVal; eauto.
  Qed.

(*|
The shape of a target is determined by its label.
|*)
  Variant wf_target : label E X -> St -> Prop :=
    | WfTau t : wf_target τ (Active t)
    | WfAsk {Z} (e : E Z) k : wf_target (ask e) (Passive e k)
    | WfRcv {Z} (e : E Z) x t : wf_target (rcv e x) (Active t)
    | WfVal r t : wf_target (val r) (Active t).

  Lemma atrans_wf (s : St) P :
    atrans s P -> atrans s (fun l s' => P l s' /\ wf_target l s').
  Proof.
    unfold atrans. induction 1.
    - eapply ATransBrD; eauto.
    - eapply ATransBrA; eauto.
    - eapply ATransGuard; eauto.
    - eapply ATransStep; eauto. split; auto. constructor.
    - eapply ATransAsk; eauto. split; auto. constructor.
    - eapply ATransRcv; eauto. split; auto. constructor.
    - eapply ATransVal; eauto. split; auto. constructor.
  Qed.

(*|
Backward reasoning
|*)
  Lemma atrans_brD {Z} (d : Dem Z) x (k : Z -> ctree E (Dem +' Ang) X) P :
    atrans (k x) P -> atrans (Br (inl1 d) k) P.
  Proof.
    intros. eapply ATransBrD; [reflexivity | eassumption].
  Qed.

  Lemma atrans_brA {Z} (a : Ang Z) (k : Z -> ctree E (Dem +' Ang) X) P :
    (forall x, atrans (k x) P) -> atrans (Br (inr1 a) k) P.
  Proof.
    intros. eapply ATransBrA; [reflexivity | eassumption].
  Qed.

  Lemma atrans_guard (t : ctree E (Dem +' Ang) X) P :
    atrans t P -> atrans (Guard t) P.
  Proof.
    intros. eapply ATransGuard; [reflexivity | eassumption].
  Qed.

  Lemma atrans_step (t : ctree E (Dem +' Ang) X) (P : label E X -> St -> Prop) :
    P τ (Active t) -> atrans (Step t) P.
  Proof.
    intros. eapply ATransStep; [reflexivity | reflexivity | eassumption].
  Qed.

  Lemma atrans_ask {Z} (e : E Z) (k : Z -> ctree E (Dem +' Ang) X) (P : label E X -> St -> Prop) :
    P (ask e) (Passive e k) -> atrans (Vis e k) P.
  Proof.
    intros. eapply ATransAsk; [reflexivity | eassumption].
  Qed.

  Lemma atrans_rcv {Z} (e : E Z) x (k : Z -> ctree E (Dem +' Ang) X) (P : label E X -> St -> Prop) :
    P (rcv e x) (Active (k x)) -> atrans (Passive e k) P.
  Proof.
    intros. eapply ATransRcv; [reflexivity | eassumption].
  Qed.

  Lemma atrans_ret (r : X) (P : label E X -> St -> Prop) :
    P (val r) (Active Stuck) -> atrans (Ret r) P.
  Proof.
    intros. eapply ATransVal; [reflexivity | reflexivity | eassumption].
  Qed.

(*|
Forward reasoning
|*)
  Lemma atrans_brD_inv {Z} (d : Dem Z) (k : Z -> ctree E (Dem +' Ang) X) P :
    atrans (Br (inl1 d) k) P -> exists x, atrans (k x) P.
  Proof.
    intros TR; inv TR; inv_equ; inv EQe.
    eexists. eapply atransR_equ; [| eassumption]. symmetry. apply EQ.
  Qed.

  Lemma atrans_brA_inv {Z} (a : Ang Z) (k : Z -> ctree E (Dem +' Ang) X) P :
    atrans (Br (inr1 a) k) P -> forall x, atrans (k x) P.
  Proof.
    intros TR x; inv TR; inv_equ; inv EQe.
    eapply atransR_equ; [| eauto]. symmetry. apply EQ.
  Qed.

  Lemma atrans_guard_inv (t : ctree E (Dem +' Ang) X) P :
    atrans (Guard t) P -> atrans t P.
  Proof.
    intros TR; inv TR; inv_equ.
    eapply atransR_equ; [| eassumption]. now symmetry.
  Qed.

  Lemma atrans_step_inv (t : ctree E (Dem +' Ang) X) P :
    atrans (Step t) P -> exists s, s ⩸ (Active t) /\ P τ s.
  Proof.
    intros TR; inv TR; inv_equ.
    eexists; split; [| eassumption].
    constructor. etransitivity; [eassumption | now symmetry].
  Qed.

  Lemma atrans_ask_inv {Z} (e : E Z) (k : Z -> ctree E (Dem +' Ang) X) P :
    atrans (Vis e k) P -> exists s, s ⩸ (Passive e k) /\ P (ask e) s.
  Proof.
    intros TR; inv TR; inv_equ.
    eexists; split; [| eassumption].
    constructor. intros. symmetry. apply EQ.
  Qed.

  Lemma atrans_rcv_inv {Z} (e : E Z) (k : Z -> ctree E (Dem +' Ang) X) P :
    atrans (Passive e k) P -> exists x s, s ⩸ (Active (k x)) /\ P (rcv e x) s.
  Proof.
    intros TR; dependent destruction TR.
    exists x, (Active u); split; [now constructor | assumption].
  Qed.

  Lemma atrans_ret_inv (r : X) P :
    atrans (Ret r) P -> exists s, s ⩸ (Active Stuck) /\ P (val r) s.
  Proof.
    intros TR; inv TR; inv_equ.
    eexists; split; [| eassumption]. now constructor.
  Qed.

  Lemma atrans_stuck_inv P : ~ atrans (Stuck : ctree E (Dem +' Ang) X) P.
  Proof.
    intros TR; inv TR; inv_equ.
  Qed.

  Lemma atransR_spin P s :
    atransR P s -> forall t, s = Active t -> ~ t ≅ spin.
  Proof.
    induction 1; intros t0 EQs EQ; inv EQs; rewrite EQ, unfold_spin in H; inv_equ.
    eapply IHatransR; [reflexivity | now symmetry].
  Qed.

  Lemma atrans_spin_inv P : ~ atrans (spin : ctree E (Dem +' Ang) X) P.
  Proof.
    intros TR. eapply atransR_spin; [exact TR | reflexivity | reflexivity].
  Qed.

End ATrans.

#[global] Arguments atrans : simpl never.

(*|
[atrans] and [bind]: a transition of [t >>= k] is either a [τ] or [ask]
transition of [t], or a transition of some [k x] where [t] returns [x].
|*)
Section ATransBind.

  Context {E Dem Ang : Type -> Type} {X Y : Type}.

  Variant bindP (k : X -> ctree E (Dem +' Ang) Y) (P : label E Y -> @S E (Dem +' Ang) Y -> Prop) :
    label E X -> @S E (Dem +' Ang) X -> Prop :=
  | BindTau t u :
    u ≅ t >>= k -> P τ (Active u) -> bindP k P τ (Active t)
  | BindAsk {Z} (e : E Z) g k0 :
    (forall x, k0 x ≅ g x >>= k) -> P (ask e) (Passive e k0) -> bindP k P (ask e) (Passive e g)
  | BindVal x s :
    atrans (k x) P -> bindP k P (val x) s.

  Lemma atrans_bind_inv_aux (k : X -> ctree E (Dem +' Ang) Y) P s :
    atransR P s ->
    forall u (t : ctree E (Dem +' Ang) X), s = Active u -> u ≅ t >>= k -> atrans t (bindP k P).
  Proof.
    induction 1; intros v t0 EQs EQ; inv EQs; rewrite EQ in H; clear EQ.
    - apply br_equ_bind in H as [(r & EQt & EQk) | (kt & EQt & EQk)]; rewrite EQt.
      + apply atrans_ret, BindVal. rewrite EQk. now apply atrans_brD with x.
      + apply atrans_brD with x. eapply IHatransR; [reflexivity | apply EQk].
    - apply br_equ_bind in H as [(r & EQt & EQk) | (kt & EQt & EQk)]; rewrite EQt.
      + apply atrans_ret, BindVal. rewrite EQk. now apply atrans_brA.
      + apply atrans_brA. intros x. eapply H1; [reflexivity | apply EQk].
    - apply guard_equ_bind in H as [(r & EQt & EQk) | (t1 & EQt & EQk)]; rewrite EQt.
      + apply atrans_ret, BindVal. rewrite EQk. now apply atrans_guard.
      + apply atrans_guard. eapply IHatransR; [reflexivity | now symmetry].
    - apply step_equ_bind in H as [(r & EQt & EQk) | (t1 & EQt & EQk)]; rewrite EQt.
      + apply atrans_ret, BindVal. rewrite EQk. eapply ATransStep; [reflexivity | eassumption | eassumption].
      + apply atrans_step. econstructor; [| eassumption]. rewrite H0. now symmetry.
    - apply vis_equ_bind in H as [(r & EQt & EQk) | (kt & EQt & EQk)]; rewrite EQt.
      + apply atrans_ret, BindVal. rewrite EQk. now apply atrans_ask.
      + apply atrans_ask. econstructor; [exact EQk | eassumption].
    - apply ret_equ_bind in H as (r1 & EQt & EQk); rewrite EQt.
      apply atrans_ret, BindVal. rewrite EQk. eapply ATransVal; [reflexivity | eassumption | eassumption].
  Qed.

  Lemma atrans_bind_inv (t : ctree E (Dem +' Ang) X) (k : X -> ctree E (Dem +' Ang) Y) P :
    atrans (t >>= k) P -> atrans t (bindP k P).
  Proof.
    intros TR. eapply atrans_bind_inv_aux; [exact TR | reflexivity | reflexivity].
  Qed.

  Lemma atrans_bind_aux (k : X -> ctree E (Dem +' Ang) Y) P s :
    atransR (bindP k P) s -> forall t, s = Active t -> atrans (t >>= k) P.
  Proof.
    induction 1; intros t0 EQs; inv EQs; rewrite H.
    - rewrite bind_br. eapply atrans_brD. now apply IHatransR.
    - rewrite bind_br. apply atrans_brA. intros x. now apply (H1 x).
    - rewrite bind_guard. apply atrans_guard. now apply IHatransR.
    - rewrite bind_step. dependent destruction H1.
      eapply ATransStep; [reflexivity | | eassumption]. now rewrite <- H0.
    - rewrite bind_vis. dependent destruction H0.
      eapply ATransAsk; [| eassumption].
      step. constructor. intros x. symmetry. apply H0.
    - rewrite bind_ret_l. now dependent destruction H1.
  Qed.

  Lemma atrans_bind (t : ctree E (Dem +' Ang) X) (k : X -> ctree E (Dem +' Ang) Y) P :
    atrans t (bindP k P) -> atrans (t >>= k) P.
  Proof.
    intros TR. eapply atrans_bind_aux; [exact TR | reflexivity].
  Qed.

End ATransBind.

(*|
Without angelic choice, [atrans] is [trans].
|*)
Section ATransTrans.

  Context {E Dem : Type -> Type} {X : Type}.

  Lemma atrans_trans (s : @S E (Dem +' void1) X) P :
    atrans s P <-> exists l s', trans l s s' /\ P l s'.
  Proof.
    split.
    - induction 1.
      + destruct IHatransR as (l & s' & TR & HP).
        exists l, s'; split; auto. eapply Transbr; [eassumption | reflexivity | exact TR].
      + destruct a.
      + destruct IHatransR as (l & s' & TR & HP).
        exists l, s'; split; auto. eapply Transguard; [eassumption | exact TR].
      + exists τ, (Active u); split; auto. eapply Transstep; eassumption.
      + exists (ask e), (Passive e k); split; auto. eapply Transask; eassumption.
      + exists (rcv e x), (Active u); split; auto. eapply Transrcv. now symmetry.
      + exists (val r), (Active u); split; auto. eapply Transval; eassumption.
    - intros (l & s' & TR & HP). revert HP. cbn in TR. induction TR; intros HP; unfold atrans in *.
      + destruct c as [d | a]; [| exfalso; clear - a; destruct a].
        eapply ATransBrD; [eassumption |].
        eapply atransR_equ; [eassumption | auto].
      + eapply ATransGuard; eauto.
      + eapply ATransStep; eauto.
      + eapply ATransAsk; eauto.
      + eapply ATransRcv; [symmetry; eassumption | eassumption].
      + eapply ATransVal; eauto.
  Qed.

End ATransTrans.

(*|
The simulation
--------------
|*)
Section DualStrongSim.
(*|
The function defining strong simulations with dual non-determinism: an
[atrans] play of the left state is answered by an [atrans] play of the right
state, each transition of which is matched by a transition of the left play.
|*)
  Program Definition ads {E F Dem Ang Dem' Ang' : Type -> Type} {X Y : Type}
    (L : lrel E F X Y) :
    mon (@S E (Dem +' Ang) X -> @S F (Dem' +' Ang') Y -> Prop) :=
    {| body R s u :=
      forall P, atrans s P ->
      exists Q, atrans u Q /\
           forall l' u', Q l' u' -> exists l s', P l s' /\ R s' u' /\ L l l'
    |}.
  Next Obligation.
    destruct (H0 _ H1) as (Q & TR & HQ).
    exists Q; split; auto.
    intros l' u' HQ'. destruct (HQ _ _ HQ') as (l & s' & ? & ? & ?). eauto 6.
  Qed.

  #[global] Instance lequiv_ads : forall {E F Dem Ang Dem' Ang' X Y},
    Proper (lequiv ==> weq) (@ads E F Dem Ang Dem' Ang' X Y).
  Proof.
    cbn. intros * EQ *. split; intros HS P TR;
      destruct (HS _ TR) as (Q & TRQ & HQ); exists Q; (split; [assumption |]);
      intros l' u' HQ'; destruct (HQ _ _ HQ') as (l & s' & ? & ? & HL);
      exists l, s'; repeat split; auto.
    - now rewrite <- EQ.
    - now rewrite EQ.
  Qed.

End DualStrongSim.

Definition adsim {E F Dem Ang Dem' Ang' X Y} L :=
  (gfp (@ads E F Dem Ang Dem' Ang' X Y L): hrel _ _).

Definition adsimT {E F Dem Ang Dem' Ang' X Y} (L : lrel E F X Y)
  (t : ctree E (Dem +' Ang) X) (u : ctree F (Dem' +' Ang') Y) : Prop :=
  adsim L (Active t) (Active u).

Module ADSimNotations.

  Infix "≾" := (adsimT Leq) (at level 70).
  Notation "t (≾ [ Q ] ) u" := (adsimT (Lvrel Q) t u) (at level 79).
  Notation "t (≾ Q ) u" := (adsimT Q t u) (at level 79).

  Notation "t '[≾]' u" := (ads Leq (` _) t u) (at level 90, only printing).
  Notation "t '[≾' [ R ] ']' u" := (ads (Lvrel R) (` _) t u) (at level 90, only printing).
  Notation "t '[≾' R ']' u" := (ads R (` _) t u) (at level 90, only printing).

End ADSimNotations.

Import ADSimNotations.

(* No refold after [step]: Chain-level lemmas unify [` R] with [gfp (ads L)], not with [adsim L]. *)
Tactic Notation "__step_adsim" :=
  (try unfold adsimT);
  match goal with
  | |- context[@adsim _ _ _ _ _ _ _ _ _] => unfold adsim; step
  end.

#[local] Tactic Notation "step" := __step_adsim || step.

Ltac __step_in_adsim H :=
  (try unfold adsimT in H);
  match type of H with
  | context[@adsim _ _ _ _ _ _ _ _ _] => unfold adsim in H; step in H
  end.

#[local] Tactic Notation "step" "in" ident(H) := __step_in_adsim H || step in H.

Tactic Notation "__coinduction_adsim" simple_intropattern(r) simple_intropattern(cih) :=
  (try unfold adsimT);
  first [unfold adsim at 4 | unfold adsim at 3 | unfold adsim at 2 | unfold adsim at 1]; coinduction r cih.
#[local] Tactic Notation "coinduction" simple_intropattern(r) simple_intropattern(cih) :=
  __coinduction_adsim r cih || coinduction r cih.

Ltac __play_adsim := __step_adsim; cbn; intros ?P ?TR.

#[local] Tactic Notation "play" := __play_adsim.

(*|
[adsim] is a preorder
|*)
Section adsim_homogenous_theory.
  Context {E Dem Ang: Type -> Type} {X: Type}
          {L: lrel E E X X}.

  Abbreviation ads := (@ads E E Dem Ang Dem Ang X X).

  #[global] Instance refl_adst {LR: Reflexive L} {C: Chain (ads L)}: Reflexive `C.
  Proof.
    apply Reflexive_chain.
    cbn; intros R HR s P TR. exists P; split; auto.
    intros l' u' HP. exists l', u'; split3; auto.
  Qed.

  #[global] Instance square_adst {LT: Transitive L} {C: Chain (ads L)}: Transitive `C.
  Proof.
    apply Transitive_chain.
    cbn. intros R HR x y z xy yz P TR.
    destruct (xy _ TR) as (Q & TRQ & HQ).
    destruct (yz _ TRQ) as (Q' & TRQ' & HQ').
    exists Q'; split; auto.
    intros l'' z' HZ.
    destruct (HQ' _ _ HZ) as (l' & y' & Hy & Ryz & Ll).
    destruct (HQ _ _ Hy) as (l & x' & Hx & Rxy & Ll').
    exists l, x'; split3; eauto.
  Qed.

  (*| PreOrder |*)
  #[global] Instance PreOrder_adst {LPO: PreOrder L} {C: Chain (ads L)}: PreOrder `C.
  Proof. split; typeclasses eauto. Qed.

End adsim_homogenous_theory.

#[global] Instance adsimT_preorder {E Dem Ang X} : PreOrder (@adsimT E E Dem Ang Dem Ang X X Leq).
Proof.
  unfold adsimT; split; red; intros.
  - reflexivity.
  - etransitivity; eauto.
Qed.

(*|
Parametric theory of [ads] with heterogenous [L]
|*)
Section adsim_heterogenous_theory.
  Context {E F Dem Ang Dem' Ang': Type -> Type} {X Y: Type}.

  Abbreviation ads := (@ads E F Dem Ang Dem' Ang' X Y).
  Abbreviation adsim  := (@adsim E F Dem Ang Dem' Ang' X Y).

  Lemma adsim_mono :
    Proper (sub_lrel ==> leq) adsim.
  Proof.
    cbn; intros L L' SUB.
    coinduction R cih.
    intros s u HS P TR.
    step in HS. destruct (HS _ TR) as (Q & TRQ & HQ).
    exists Q; split; auto.
    intros l' u' HQ'. destruct (HQ _ _ HQ') as (l & s' & ? & ? & ?).
    exists l, s'; split3; auto.
    eapply sub_lrel_subrel; eauto.
  Qed.

  Context {L: lrel E F X Y}.

(*|
   Simulation up-to [Seq] (hence [equ]) is valid
   ---------------------------------------------
|*)

  #[global] Instance seq_adst_goal {c: Chain (ads L)} :
    Proper (Seq ==> Seq ==> flip impl) `c.
  Proof.
    apply tower.
    - intros ? INC t t' HP' ? ? HP'' ?? HP'''.
      red.
      eapply INC; eauto.
      apply leq_infx in HP'''.
      now apply HP'''.
    - intros ? INC t t' EQt u u' EQu HS P TR.
      rewrite EQt in TR.
      destruct (HS _ TR) as (Q & TRQ & HQ).
      exists Q; split; [now rewrite EQu | exact HQ].
  Qed.

  #[global] Instance seq_adst_ctx {c: Chain (ads L)} :
    Proper (Seq ==> Seq ==> impl) `c.
  Proof.
    apply tower.
    - intros ? INC t t' HP' ? ? HP'' ?? HP'''.
      red.
      eapply INC; eauto.
      apply leq_infx in HP'''.
      now apply HP'''.
    - intros ? INC t t' EQt u u' EQu HS P TR.
      rewrite <- EQt in TR.
      destruct (HS _ TR) as (Q & TRQ & HQ).
      exists Q; split; [now rewrite <- EQu | exact HQ].
  Qed.

  #[global] Instance seq_ads_goal {r} :
    Proper (Seq ==> Seq ==> flip impl) (ads L r).
  Proof.
    intros t t' tt' u u' uu'; cbn; intros HS P TR.
    rewrite tt' in TR. destruct (HS _ TR) as (Q & TRQ & HQ).
    exists Q; split; [now rewrite uu' | exact HQ].
  Qed.

  #[global] Instance seq_ads_ctx {r} :
    Proper (Seq ==> Seq ==> impl) (ads L r).
  Proof.
    intros t t' tt' u u' uu'; cbn; intros HS P TR.
    rewrite <- tt' in TR. destruct (HS _ TR) as (Q & TRQ & HQ).
    exists Q; split; [now rewrite <- uu' | exact HQ].
  Qed.

(*|
  Trees without [atrans] transition are simulated by anything.
|*)
  Lemma Stuck_ads (R : rel _ _) (u : @S F (Dem' +' Ang') Y) : ads L R (Active Stuck) u.
  Proof.
    intros P TR. now apply atrans_stuck_inv in TR.
  Qed.

  Lemma Stuck_adsim (u : @S F (Dem' +' Ang') Y) : adsim L (Active Stuck) u.
  Proof.
    step. apply Stuck_ads.
  Qed.

  Lemma spin_ads (R : rel _ _) (u : @S F (Dem' +' Ang') Y) : ads L R (Active spin) u.
  Proof.
    intros P TR. now apply atrans_spin_inv in TR.
  Qed.

  Lemma spin_adsim (u : @S F (Dem' +' Ang') Y) : adsim L (Active spin) u.
  Proof.
    step. apply spin_ads.
  Qed.

End adsim_heterogenous_theory.

#[global] Instance equ_adsimT {E F Dem Ang Dem' Ang' X Y L} :
  Proper (equ eq ==> equ eq ==> iff) (@adsimT E F Dem Ang Dem' Ang' X Y L).
Proof.
  intros t t' EQt u u' EQu. unfold adsimT, adsim.
  split; intros H; (eapply seq_adst_ctx; [constructor | constructor | exact H]);
    first [exact EQt | exact EQu | symmetry; exact EQt | symmetry; exact EQu].
Qed.

#[global] Instance weq_adsim : forall {E F Dem Ang Dem' Ang' X Y},
  Proper (lequiv ==> weq) (@adsim E F Dem Ang Dem' Ang' X Y).
Proof.
  cbn -[ads weq]. intros. apply gfp_weq. now apply lequiv_ads.
Qed.

(*|
Up-to [bind] context simulations
----------------------------------
|*)

Section bind.

(*|
[bind_chain_gen] closes each [R : Chain ads] element under bind: prefixes are
related by [adsim (upd_rel L SS)], continuations pointwise by [elem R] under
[SS].
|*)
  Lemma bind_chain_gen
    {E F Dem Ang Dem' Ang': Type -> Type} {X X' Y Y': Type}
    (L : lrel E F X' Y') (SS : rel X Y)
    {R : Chain (@ads E F Dem Ang Dem' Ang' X' Y' L)} :
    forall (t : ctree E (Dem +' Ang) X) (t' : ctree F (Dem' +' Ang') Y)
      (k : X -> ctree E (Dem +' Ang) X') (k' : Y -> ctree F (Dem' +' Ang') Y'),
      adsimT (upd_rel L SS) t t' ->
      (forall x y, SS x y -> ` R (k x) (k' y)) ->
      ` R (t >>= k) (t' >>= k').
  Proof.
    apply tower.
    - intros ? INC ? ? ? ? tt' kk' ? ?.
      apply INC. apply H. apply tt'.
      intros x x' xx'. apply leq_infx in H. apply H. now apply kk'.
    - intros c IH t t' k k' tt' kk'.
      step in tt'.
      cbn; intros P TR.
      apply atrans_bind_inv in TR.
      destruct (tt' _ TR) as (Q0 & TRQ & HQ).
      apply atrans_wf in TRQ.
      exists (fun l' u'' => exists l s, P l s /\ `c s u'' /\ L l l'); split; [| auto].
      apply atrans_bind. eapply atrans_mono; [| exact TRQ].
      cbn. intros l' u' [HQ' WF].
      destruct (HQ _ _ HQ') as (l & s & HB & HS & HL).
      destruct HB as [t0 u0 EQ HP | Z e g k0 EQk HP | x s TRk];
        destruct WF as [tr | Zr f gr | Zr f y tr | r tr];
        dependent destruction HL.
      + apply BindTau with (u := tr >>= k'); [reflexivity |].
        exists τ, (Active u0); split3; auto.
        * rewrite EQ. apply IH; [exact HS |].
          intros. apply (b_chain c). now apply kk'.
        * constructor.
      + apply BindAsk with (k0 := fun x => gr x >>= k'); [reflexivity |].
        exists (ask e), (Passive e k0); split3; auto.
        * assert (SEQ : (Passive e k0) ⩸ (Passive e (fun x => g x >>= k))) by now constructor.
          rewrite SEQ. clear SEQ.
          apply (b_chain c). intros P' TR'.
          apply atrans_rcv_inv in TR' as (x & s1 & SEQ1 & HP').
          step in HS.
          destruct (HS (fun l s => l = rcv e x /\ s = Active (g x))) as (Q1 & TRQ1 & HQ1).
          { apply atrans_rcv with x. now split. }
          apply atrans_rcv_inv in TRQ1 as (y & s2 & SEQ2 & HQ1').
          destruct (HQ1 _ _ HQ1') as (? & ? & [-> ->] & HS' & HL').
          exists (fun l s => l = rcv f y /\ s = Active (gr y >>= k')); split.
          { apply atrans_rcv with y. now split. }
          intros ? ? [-> ->]. exists (rcv e x), s1; split3; auto.
          -- rewrite SEQ1. apply IH.
             ++ red. now rewrite <- SEQ2.
             ++ intros. apply (b_chain c). now apply kk'.
          -- dependent destruction HL'. now constructor.
        * now constructor.
      + apply BindVal.
        destruct (kk' _ _ H _ TRk) as (Q1 & TRQ1 & HQ1).
        eapply atrans_mono; [| exact TRQ1]. exact HQ1.
  Qed.

(*|
Specializations
|*)
  Lemma bind_chain_eq {E Dem Ang X X'}
    {R : Chain (@ads E E Dem Ang Dem Ang X' X' Leq)} :
    forall (t1 t2 : ctree E (Dem +' Ang) X)
      (k1 k2 : X -> ctree E (Dem +' Ang) X'),
      t1 ≾ t2 ->
      (forall x, `R (k1 x) (k2 x)) ->
      `R (t1 >>= k1) (t2 >>= k2).
  Proof.
    intros.
    eapply bind_chain_gen; eauto.
    intros ?? <-; auto.
  Qed.

  Lemma adsim_bind_gen {E F Dem Ang Dem' Ang' X Y X' Y'}
    L (SS : rel X Y)
    (t1 : ctree E (Dem +' Ang) X) (t2: ctree F (Dem' +' Ang') Y)
    (k1 : X -> ctree E (Dem +' Ang) X') (k2 : Y -> ctree F (Dem' +' Ang') Y'):
    t1 (≾ upd_rel L SS) t2 ->
    (forall x y, SS x y -> k1 x (≾ L) k2 y) ->
    t1 >>= k1 (≾ L) t2 >>= k2.
  Proof.
    intros.
    eapply bind_chain_gen; eauto.
  Qed.

  Lemma adsim_bind {E Dem Ang Dem' Ang' X Y X' Y'}
    (RR : rel X' Y') (SS : rel X Y)
    (t1 : ctree E (Dem +' Ang) X) (t2: ctree E (Dem' +' Ang') Y)
    (k1 : X -> ctree E (Dem +' Ang) X') (k2 : Y -> ctree E (Dem' +' Ang') Y'):
    t1 (≾ [SS]) t2 ->
    (forall x y, SS x y -> k1 x (≾ [RR]) k2 y) ->
    t1 >>= k1 (≾ [RR]) t2 >>= k2.
  Proof.
    intros.
    eapply bind_chain_gen; eauto.
  Qed.

  Lemma adsim_bind_eq {E Dem Ang Dem' Ang': Type -> Type} {X X': Type}
    (t1 : ctree E (Dem +' Ang) X) (t2: ctree E (Dem' +' Ang') X)
    (k1 : X -> ctree E (Dem +' Ang) X') (k2 : X -> ctree E (Dem' +' Ang') X'):
    t1 ≾ t2 ->
    (forall x, k1 x ≾ k2 x) ->
    t1 >>= k1 ≾ t2 >>= k2.
  Proof.
    intros.
    eapply adsim_bind; eauto.
    intros ?? <-; auto.
  Qed.

End bind.

#[global] Instance bind_adsimT {E Dem Ang X Y} :
  Proper (adsimT Leq ==> pointwise_relation X (adsimT Leq) ==> adsimT Leq) (@bind E (Dem +' Ang) X Y).
Proof.
  intros t t' Ht k k' Hk. eapply bind_chain_eq; eauto.
Qed.

Section Proof_Rules.

  Context {E F Dem Ang Dem' Ang': Type -> Type} {X Y : Type}.

  Abbreviation ctl := (ctree E (Dem +' Ang) X).
  Abbreviation ctr := (ctree F (Dem' +' Ang') Y).

  Lemma ads_ret_gen (x : X) (y : Y) L R :
    R (Active Stuck) (Active Stuck) ->
    Proper (Seq ==> Seq ==> impl) R ->
    RR L x y ->
    ads L R (Ret x : ctl) (Ret y : ctr).
  Proof.
    intros Rstuck PROP HR P TR.
    apply atrans_ret_inv in TR as (s & SEQ & HP).
    exists (fun l' u' => l' = val y /\ u' = Active Stuck); split.
    - apply atrans_ret. now split.
    - intros ? ? [-> ->]. exists (val x), s; split3; auto.
      + eapply PROP; [symmetry; exact SEQ | reflexivity | exact Rstuck].
      + now constructor.
  Qed.

  Lemma ads_ret (x : X) (y : Y) L
    {R : Chain (@ads E F Dem Ang Dem' Ang' X Y L)} :
    RR L x y ->
    ads L `R (Ret x : ctl) (Ret y : ctr).
  Proof.
    intros.
    apply ads_ret_gen; auto.
    - apply (b_chain R). apply Stuck_ads.
    - typeclasses eauto.
  Qed.

  Lemma adsim_ret (x : X) (y : Y) L :
    RR L x y ->
    adsim L (Ret x : ctl) (Ret y : ctr).
  Proof.
    intros. step. now apply ads_ret.
  Qed.

(*|
  A [Vis] node asks, the answer of the environment is a demonic choice.
|*)
  Lemma ads_vis_gen {Z Z'} (e : E Z) (f: F Z')
    (k : Z -> ctl) (k' : Z' -> ctr) R L :
    R (Passive e k) (Passive f k') ->
    Proper (Seq ==> Seq ==> impl) R ->
    Rask L e f ->
    ads L R (Vis e k) (Vis f k').
  Proof.
    intros HR PROP HA P TR.
    apply atrans_ask_inv in TR as (s & SEQ & HP).
    exists (fun l' u' => l' = ask f /\ u' = Passive f k'); split.
    - apply atrans_ask. now split.
    - intros ? ? [-> ->]. exists (ask e), s; split3; auto.
      + eapply PROP; [symmetry; exact SEQ | reflexivity | exact HR].
      + now constructor.
  Qed.

  Lemma ads_vis {Z Z'} (e : E Z) (f: F Z')
    (k : Z -> ctl) (k' : Z' -> ctr) L
    {R : Chain (@ads E F Dem Ang Dem' Ang' X Y L)} :
    Rask L e f ->
    (forall x, exists y, ` R (k x) (k' y) /\ Rrcv L e f x y) ->
    ads L ` R (Vis e k) (Vis f k').
  Proof.
    intros HA H.
    apply ads_vis_gen; auto; [| typeclasses eauto].
    apply (b_chain R). intros P TR.
    apply atrans_rcv_inv in TR as (x & s & SEQ & HP).
    destruct (H x) as (y & HR & HRc).
    exists (fun l' u' => l' = rcv f y /\ u' = Active (k' y)); split.
    - apply atrans_rcv with y. now split.
    - intros ? ? [-> ->]. exists (rcv e x), s; split3; auto.
      + now rewrite SEQ.
      + now constructor.
  Qed.

  Lemma adsim_vis {Z Z'} (e : E Z) (f: F Z')
    (k : Z -> ctl) (k' : Z' -> ctr) L :
    Rask L e f ->
    (forall x, exists y, adsimT L (k x) (k' y) /\ Rrcv L e f x y) ->
    adsimT L (Vis e k) (Vis f k').
  Proof.
    intros. step. apply ads_vis; auto.
  Qed.

(*|
  A [Step] node is matched by a [Step] node.
|*)
  Lemma ads_step_gen (t : ctl) (t' : ctr) R L :
    Proper (Seq ==> Seq ==> impl) R ->
    R (Active t) (Active t') ->
    ads L R (Step t) (Step t').
  Proof.
    intros PROP HR P TR.
    apply atrans_step_inv in TR as (s & SEQ & HP).
    exists (fun l' u' => l' = τ /\ u' = Active t'); split.
    - apply atrans_step. now split.
    - intros ? ? [-> ->]. exists τ, s; split3; auto.
      + eapply PROP; [symmetry; exact SEQ | reflexivity | exact HR].
      + constructor.
  Qed.

  Lemma ads_step (t : ctl) (t' : ctr) L
    {R : Chain (@ads E F Dem Ang Dem' Ang' X Y L)} :
    ` R t t' ->
    ads L ` R (Step t) (Step t').
  Proof.
    intros. apply ads_step_gen; auto. typeclasses eauto.
  Qed.

  Lemma adsim_step (t : ctl) (t' : ctr) L :
    adsimT L t t' ->
    adsimT L (Step t) (Step t').
  Proof.
    intros. step. now apply ads_step.
  Qed.

(*|
    Demonic choice is a join: all the branches of the left tree are simulated,
    one branch of the right tree simulates.
|*)
  Lemma ads_brD_l {Z} (d : Dem Z) (k : Z -> ctl) (t' : ctr) R L :
    (forall x, ads L R (k x) t') ->
    ads L R (Br (inl1 d) k) t'.
  Proof.
    intros H P TR. apply atrans_brD_inv in TR as [x TR]. exact (H x _ TR).
  Qed.

  Lemma adsim_brD_l {Z} (d : Dem Z) (k : Z -> ctl) (t : ctr) L :
    (forall x, adsimT L (k x) t) ->
    adsimT L (Br (inl1 d) k) t.
  Proof.
    intros. step. apply ads_brD_l. intros.
    specialize (H x). step in H. apply H.
  Qed.

  Lemma ads_brD_r {Z} (d : Dem' Z) x (k : Z -> ctr) (t : ctl) R L :
    ads L R t (k x) ->
    ads L R t (Br (inl1 d) k).
  Proof.
    intros H P TR. destruct (H _ TR) as (Q & TRQ & HQ).
    exists Q; split; [now apply atrans_brD with x | exact HQ].
  Qed.

  Lemma adsim_brD_r {Z} (d : Dem' Z) x (k : Z -> ctr) (t : ctl) L :
    adsimT L t (k x) ->
    adsimT L t (Br (inl1 d) k).
  Proof.
    intros. step. apply ads_brD_r with (x := x). now step in H.
  Qed.

  Lemma ads_brD {A B} (d : Dem A) (d' : Dem' B)
    (k : A -> ctl) (k' : B -> ctr) R L :
    (forall x, exists y, ads L R (k x) (k' y)) ->
    ads L R (Br (inl1 d) k) (Br (inl1 d') k').
  Proof.
    intros EQs.
    apply ads_brD_l.
    intros. destruct (EQs x) as [y ?].
    now apply ads_brD_r with (x := y).
  Qed.

  Lemma adsim_brD {A B} (d : Dem A) (d' : Dem' B)
    (k : A -> ctl) (k' : B -> ctr) L :
    (forall x, exists y, adsimT L (k x) (k' y)) ->
    adsimT L (Br (inl1 d) k) (Br (inl1 d') k').
  Proof.
    intros. step. apply ads_brD.
    intros. destruct (H x) as [y H0]. step in H0. exists y. apply H0.
  Qed.

(*|
    Angelic choice is a meet: one branch of the left tree is simulated,
    all the branches of the right tree simulate.
|*)
  Lemma ads_brA_l {Z} (a : Ang Z) x (k : Z -> ctl) (t' : ctr) R L :
    ads L R (k x) t' ->
    ads L R (Br (inr1 a) k) t'.
  Proof.
    intros H P TR. exact (H P (atrans_brA_inv TR x)).
  Qed.

  Lemma adsim_brA_l {Z} (a : Ang Z) x (k : Z -> ctl) (t : ctr) L :
    adsimT L (k x) t ->
    adsimT L (Br (inr1 a) k) t.
  Proof.
    intros. step. apply ads_brA_l with (x := x). now step in H.
  Qed.

  Lemma ads_brA_r {Z} (a : Ang' Z) (k : Z -> ctr) (t : ctl) R L :
    (forall y, ads L R t (k y)) ->
    ads L R t (Br (inr1 a) k).
  Proof.
    intros H P TR.
    exists (fun l' u' => exists l s', P l s' /\ R s' u' /\ L l l'); split; [| auto].
    apply atrans_brA. intros y.
    destruct (H y _ TR) as (Q & TRQ & HQ).
    eapply atrans_mono; [| exact TRQ]. exact HQ.
  Qed.

  Lemma adsim_brA_r {Z} (a : Ang' Z) (k : Z -> ctr) (t : ctl) L :
    (forall y, adsimT L t (k y)) ->
    adsimT L t (Br (inr1 a) k).
  Proof.
    intros. step. apply ads_brA_r. intros.
    specialize (H y). step in H. apply H.
  Qed.

  Lemma ads_brA {A B} (a : Ang A) (a' : Ang' B)
    (k : A -> ctl) (k' : B -> ctr) R L :
    (forall y, exists x, ads L R (k x) (k' y)) ->
    ads L R (Br (inr1 a) k) (Br (inr1 a') k').
  Proof.
    intros EQs.
    apply ads_brA_r.
    intros. destruct (EQs y) as [x ?].
    now apply ads_brA_l with (x := x).
  Qed.

  Lemma adsim_brA {A B} (a : Ang A) (a' : Ang' B)
    (k : A -> ctl) (k' : B -> ctr) L :
    (forall y, exists x, adsimT L (k x) (k' y)) ->
    adsimT L (Br (inr1 a) k) (Br (inr1 a') k').
  Proof.
    intros. step. apply ads_brA.
    intros. destruct (H y) as [x H0]. step in H0. exists x. apply H0.
  Qed.

  Lemma ads_guard_l (t : ctl) (t' : ctr) R L :
    ads L R t t' ->
    ads L R (Guard t) t'.
  Proof.
    intros H P TR. apply H. now apply atrans_guard_inv.
  Qed.

  Lemma ads_guard_r (t : ctl) (t' : ctr) R L :
    ads L R t t' ->
    ads L R t (Guard t').
  Proof.
    intros H P TR. destruct (H _ TR) as (Q & TRQ & HQ).
    exists Q; split; [now apply atrans_guard | exact HQ].
  Qed.

  Lemma ads_guard (t : ctl) (t' : ctr) R L :
    ads L R t t' ->
    ads L R (Guard t) (Guard t').
  Proof.
    intros. now apply ads_guard_l, ads_guard_r.
  Qed.

  Lemma adsim_guard_l (t : ctl) (t' : ctr) L :
    adsimT L t t' ->
    adsimT L (Guard t) t'.
  Proof.
    intros; step; apply ads_guard_l; step in H; auto.
  Qed.

  Lemma adsim_guard_r (t : ctl) (t' : ctr) L :
    adsimT L t t' ->
    adsimT L t (Guard t').
  Proof.
    intros; step; apply ads_guard_r; step in H; auto.
  Qed.

  Lemma adsim_guard (t : ctl) (t' : ctr) L :
    adsimT L t t' ->
    adsimT L (Guard t) (Guard t').
  Proof.
    intros; step; apply ads_guard; step in H; auto.
  Qed.

(*|
    Visible brs of the same polarity: the branches are mapped from the left to
    the right for demonic ones, from the right to the left for angelic ones.
|*)
  Lemma ads_brSD {A B} (d : Dem A) (d' : Dem' B)
    (k : A -> ctl) (k' : B -> ctr) L
    {R : Chain (@ads E F Dem Ang Dem' Ang' X Y L)} :
    (forall x, exists y, ` R (k x) (k' y)) ->
    ads L ` R (BrS (inl1 d) k) (BrS (inl1 d') k').
  Proof.
    intros H.
    apply ads_brD. intros x.
    destruct (H x) as [y ?]. exists y.
    now apply ads_step.
  Qed.

  Lemma adsim_brSD {A B} (d : Dem A) (d' : Dem' B)
    (k : A -> ctl) (k' : B -> ctr) L :
    (forall x, exists y, adsimT L (k x) (k' y)) ->
    adsimT L (BrS (inl1 d) k) (BrS (inl1 d') k').
  Proof.
    intros. step. now apply ads_brSD.
  Qed.

  Lemma ads_brSA {A B} (a : Ang A) (a' : Ang' B)
    (k : A -> ctl) (k' : B -> ctr) L
    {R : Chain (@ads E F Dem Ang Dem' Ang' X Y L)} :
    (forall y, exists x, ` R (k x) (k' y)) ->
    ads L ` R (BrS (inr1 a) k) (BrS (inr1 a') k').
  Proof.
    intros H.
    apply ads_brA. intros y.
    destruct (H y) as [x ?]. exists x.
    now apply ads_step.
  Qed.

  Lemma adsim_brSA {A B} (a : Ang A) (a' : Ang' B)
    (k : A -> ctl) (k' : B -> ctr) L :
    (forall y, exists x, adsimT L (k x) (k' y)) ->
    adsimT L (BrS (inr1 a) k) (BrS (inr1 a') k').
  Proof.
    intros. step. now apply ads_brSA.
  Qed.

(*|
Inversion principles
--------------------
|*)
  Lemma adsim_ret_inv L (r1 : X) (r2 : Y) :
    adsimT L (Ret r1 : ctl) (Ret r2 : ctr) ->
    L (val r1) (val r2).
  Proof.
    intro H. step in H.
    destruct (H (fun l _ => l = val r1)) as (Q & TRQ & HQ).
    { now apply atrans_ret. }
    apply atrans_ret_inv in TRQ as (u & _ & HQ').
    destruct (HQ _ _ HQ') as (? & ? & -> & _ & HL). exact HL.
  Qed.

  Lemma adsim_vis_inv {Z Z'} L (e : E Z) (f : F Z') (k : Z -> ctl) (k' : Z' -> ctr) :
    adsimT L (Vis e k) (Vis f k') ->
    Rask L e f /\ forall x, exists y, Rrcv L e f x y /\ adsimT L (k x) (k' y).
  Proof.
    intros H. step in H.
    destruct (H (fun l s => l = ask e /\ s = Passive e k)) as (Q & TRQ & HQ).
    { apply atrans_ask. now split. }
    apply atrans_ask_inv in TRQ as (u & SEQ & HQ').
    destruct (HQ _ _ HQ') as (? & ? & [-> ->] & HS & HL).
    dependent destruction HL. split; auto.
    intros x. rewrite SEQ in HS. step in HS.
    destruct (HS (fun l s => l = rcv e x /\ s = Active (k x))) as (Q1 & TRQ1 & HQ1).
    { apply atrans_rcv with x. now split. }
    apply atrans_rcv_inv in TRQ1 as (y & s & SEQ' & HQ1').
    destruct (HQ1 _ _ HQ1') as (? & ? & [-> ->] & HS' & HL').
    dependent destruction HL'. exists y; split; auto.
    red. now rewrite <- SEQ'.
  Qed.

  Lemma adsim_step_inv L (t1 : ctl) (t2 : ctr) :
    adsimT L (Step t1) (Step t2) ->
    adsimT L t1 t2.
  Proof.
    intros H. step in H.
    destruct (H (fun l s => l = τ /\ s = Active t1)) as (Q & TRQ & HQ).
    { apply atrans_step. now split. }
    apply atrans_step_inv in TRQ as (u & SEQ & HQ').
    destruct (HQ _ _ HQ') as (? & ? & [-> ->] & HS & HL).
    red. now rewrite <- SEQ.
  Qed.

  Lemma adsim_brSD_inv L A B (d : Dem A) (d' : Dem' B) (k1 : A -> ctl) (k2 : B -> ctr) :
    adsimT L (BrS (inl1 d) k1) (BrS (inl1 d') k2) ->
    forall i1, exists i2, adsimT L (k1 i1) (k2 i2).
  Proof.
    intros H i1. step in H.
    destruct (H (fun l s => l = τ /\ s = Active (k1 i1))) as (Q & TRQ & HQ).
    { apply atrans_brD with i1. apply atrans_step. now split. }
    apply atrans_brD_inv in TRQ as [i2 TRQ].
    apply atrans_step_inv in TRQ as (u & SEQ & HQ').
    destruct (HQ _ _ HQ') as (? & ? & [-> ->] & HS & HL).
    exists i2. red. now rewrite <- SEQ.
  Qed.

  Lemma adsim_brSA_inv L A B (a : Ang A) (a' : Ang' B) (k1 : A -> ctl) (k2 : B -> ctr) :
    adsimT L (BrS (inr1 a) k1) (BrS (inr1 a') k2) ->
    forall i2, exists i1, adsimT L (k1 i1) (k2 i2).
  Proof.
    intros H i2. step in H.
    destruct (H (fun l s => l = τ /\ exists i1, s = Active (k1 i1))) as (Q & TRQ & HQ).
    { apply atrans_brA. intros i1. apply atrans_step. split; eauto. }
    apply atrans_brA_inv with (x := i2) in TRQ.
    apply atrans_step_inv in TRQ as (u & SEQ & HQ').
    destruct (HQ _ _ HQ') as (? & ? & [-> [i1 ->]] & HS & HL).
    exists i1. red. now rewrite <- SEQ.
  Qed.

  Lemma adsim_brD_l_inv L Z (d : Dem Z) (k : Z -> ctl) (t : ctr) :
    adsimT L (Br (inl1 d) k) t ->
    forall x, adsimT L (k x) t.
  Proof.
    intros H x. step. step in H. intros P TR. apply H. now apply atrans_brD with x.
  Qed.

  Lemma adsim_brA_r_inv L Z (a : Ang' Z) (t : ctl) (k : Z -> ctr) :
    adsimT L t (Br (inr1 a) k) ->
    forall y, adsimT L t (k y).
  Proof.
    intros H y. step. step in H. intros P TR. destruct (H _ TR) as (Q & TRQ & HQ).
    exists Q; split; [exact (atrans_brA_inv TRQ y) | exact HQ].
  Qed.

  Lemma adsim_guard_l_inv L (t : ctl) (u : ctr) :
    adsimT L (Guard t) u ->
    adsimT L t u.
  Proof.
    intros H. step. step in H. intros P TR. apply H. now apply atrans_guard.
  Qed.

  Lemma adsim_guard_r_inv L (t : ctl) (u : ctr) :
    adsimT L t (Guard u) ->
    adsimT L t u.
  Proof.
    intros H. step. step in H. intros P TR. destruct (H _ TR) as (Q & TRQ & HQ).
    exists Q; split; [now apply atrans_guard_inv | exact HQ].
  Qed.

End Proof_Rules.

(*|
Conservativity
--------------
Without angelic choice on either side, [adsim] is [ssim].
|*)
Lemma adsim_ssim {E F Dem Dem' X Y} (L : lrel E F X Y)
  (s : @S E (Dem +' void1) X) (u : @S F (Dem' +' void1) Y) :
  adsim L s u <-> ssim L s u.
Proof.
  split.
  - revert s u. unfold ssim. coinduction R CIH. intros s u H l s' TR.
    step in H.
    destruct (H (fun l0 s0 => l0 = l /\ s0 = s')) as (Q & TRQ & HQ).
    { apply atrans_trans; eauto. }
    apply atrans_trans in TRQ as (l' & u' & TR' & HQ').
    destruct (HQ _ _ HQ') as (? & ? & [-> ->] & ? & ?).
    eauto 6.
  - revert s u. coinduction R CIH. intros s u H P TR.
    apply atrans_trans in TR as (l & s' & TR & HP).
    unfold ssim in H. step in H. apply H in TR as (l' & u' & TR' & ? & ?).
    exists (fun l0 u0 => l0 = l' /\ u0 = u'); split.
    + apply atrans_trans; eauto.
    + intros ? ? [-> ->]. eauto 6.
Qed.
