(*|
=============================================
Refinement: weak, divergence-sensitive, cut
=============================================

[t] refines [s] ("target" and "source") when every behaviour of [t] is a
behaviour of [s].  This file gives that statement twice.

- [tref]: the reference definition, on observations.  An observation is a
  finite or infinite sequence of visible labels, possibly ending in silent
  divergence.  [τ] steps are not observed, but running forever silently
  is.
- [wsim]: a simulation, which is the proof technique.  It is sound for
  [tref] ([wsim_tref]); the converse is not expected.

Both are heterogeneous (a label relation [L], as for [ssim]) and take two
"cuts":

- [ub], on the events of the source: once the source can ask such an
  event, the target may do anything.
- [oom], on the events of the target: the target may ask such an event at
  any point, whatever the source does.

Branching nodes are not transitions, so the choices of the target are
"for all" and those of the source "there exists", with no rule of their
own.  A state with no transition has no behaviour beyond the empty one:
as a target it refines everything.
|*)

From Stdlib Require Import Program.Equality.

From Coinduction Require Import all.

From ITree Require Import Core.Subevent.

From CTree Require Import
     CTree
     Eq.Equ
     Eq.Main.Trans
     Eq.Main.SSim
     Eq.WBisim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

Set Implicit Arguments.

(*|
Silent runs
-----------
|*)
Section Taus.
  Context {E B : Type -> Type} {X : Type}.

  (* zero or more silent steps *)
  Inductive taus : S E B X -> S E B X -> Prop :=
  | taus_refl s : taus s s
  | taus_step s s' s'' : trans τ s s' -> taus s' s'' -> taus s s''.

  (* one or more *)
  Definition tausp (s s'' : S E B X) : Prop :=
    exists s', trans τ s s' /\ taus s' s''.

  Lemma taus_trans s1 s2 s3 : taus s1 s2 -> taus s2 s3 -> taus s1 s3.
  Proof.
    induction 1; intros; [assumption |].
    eapply taus_step; eauto.
  Qed.

  Lemma tausp_taus s s' : tausp s s' -> taus s s'.
  Proof. intros (? & ? & ?). eapply taus_step; eauto. Qed.

  Lemma taus_tausp s1 s2 s3 : taus s1 s2 -> tausp s2 s3 -> tausp s1 s3.
  Proof.
    induction 1; intros H'; [assumption |].
    eexists; split; [eassumption |].
    apply tausp_taus. now apply IHtaus.
  Qed.

End Taus.

#[global] Hint Constructors taus : core.

(* an answer of the environment *)
Definition is_rcv {E X} (l : @label E X) : Prop :=
  match l with rcv _ _ => True | _ => False end.

Section TausFacts.
  Context {E B : Type -> Type} {X : Type}.

  (* a state that waits for an answer is not reached silently *)
  Lemma taus_rcv_inv (s s' s2 : S E B X) l :
    taus s s' -> is_rcv l -> trans l s' s2 -> s = s'.
  Proof.
    intros TS RCV TR. destruct l; try contradiction.
    induction TS as [| a b c TRa TS IH]; [reflexivity |].
    exfalso. specialize (IH TR). subst.
    destruct (trans_τ_inv TRa) as (u & EQ). rewrite EQ in TR.
    now apply trans_rcv_active_inv in TR.
  Qed.

  (* an answer determines the next state *)
  Lemma trans_rcv_det (s s1 s2 : S E B X) l :
    is_rcv l -> trans l s s1 -> trans l s s2 -> Seq s1 s2.
  Proof.
    intros RCV TR1 TR2. destruct l; try contradiction.
    apply trans_rcv_inv in TR1 as (g1 & EQ1 & EQ1').
    apply trans_rcv_inv in TR2 as (g2 & EQ2 & EQ2').
    rewrite EQ1', EQ2'. rewrite EQ1 in EQ2. dependent destruction EQ2.
    constructor. apply EQ.
  Qed.

  (* silent runs, up to [Seq] of the start *)
  Lemma tausp_Seq (s s0 s' : S E B X) : Seq s s0 -> tausp s s' -> tausp s0 s'.
  Proof.
    intros EQ (a & TR & TS). exists a. split; [now rewrite <- EQ | exact TS].
  Qed.

  Lemma taus_trans_Seq (s s0 s1 s2 : S E B X) l :
    Seq s s0 -> taus s s1 -> trans l s1 s2 ->
    exists s1', taus s0 s1' /\ trans l s1' s2.
  Proof.
    intros EQ TS TR. inversion TS as [| ? a ? TRa TSa]; subst.
    - exists s0. split; [constructor | now rewrite <- EQ].
    - exists s1. split; [| exact TR].
      eapply taus_step; [| exact TSa]. now rewrite <- EQ.
  Qed.

  (* silent steps from a tree lead to a tree *)
  Lemma taus_active (t : ctree E B X) (s' : S E B X) :
    taus (Active t) s' -> exists t', s' = Active t'.
  Proof.
    intros TS. remember (Active t) as a eqn:EQa. revert t EQa.
    induction TS as [| a b c TRa TS IH]; intros t ->; [eauto |].
    destruct (trans_τ_inv TRa) as (u & EQ). inversion EQ; subst. eauto.
  Qed.

  Lemma tausp_active (t : ctree E B X) (s' : S E B X) :
    tausp (Active t) s' -> exists t', s' = Active t'.
  Proof.
    intros (a & TR & TS). destruct (trans_τ_inv TR) as (u & EQ).
    inversion EQ; subst. eapply taus_active; eauto.
  Qed.

  (* [sub a b]: [b] has all the transitions of [a] *)
  Definition sub (a b : S E B X) : Prop := forall l u, trans l a u -> trans l b u.

  Lemma sub_refl a : sub a a.
  Proof. intros l u TR. exact TR. Qed.

  Lemma sub_trans a b c : sub a b -> sub b c -> sub a c.
  Proof. intros H1 H2 l u TR. auto. Qed.

  Lemma sub_Seq a b : Seq a b -> sub a b.
  Proof. intros EQ l u TR. now rewrite <- EQ. Qed.

  Lemma sub_guard_l (t : ctree E B X) : sub (Active (Guard t)) (Active t).
  Proof. intros l u TR. now apply trans_guard_inv. Qed.

  Lemma sub_guard_r (t : ctree E B X) : sub (Active t) (Active (Guard t)).
  Proof. intros l u TR. now apply trans_guard. Qed.

  Lemma taus_sub a a' b :
    sub a a' -> taus a b -> exists b', taus a' b' /\ sub b b'.
  Proof.
    intros SUB TS. inversion TS as [| ? c ? TR TS']; subst.
    - exists a'. split; [constructor | exact SUB].
    - exists b. split; [eapply taus_step; eauto | apply sub_refl].
  Qed.

  Lemma tausp_sub a a' b : sub a a' -> tausp a b -> tausp a' b.
  Proof. intros SUB (c & TR & TS). exists c. auto. Qed.

  Lemma taus_trans_sub a a' b l c :
    sub a a' -> taus a b -> trans l b c -> exists b', taus a' b' /\ trans l b' c.
  Proof.
    intros SUB TS TR. destruct (taus_sub SUB TS) as (b' & TS' & SUB').
    exists b'. auto.
  Qed.

End TausFacts.

(*|
Observations
------------
|*)
Section Obs.
  Context {E : Type -> Type} {X : Type}.

  CoInductive obs :=
  | ONil                              (* nothing more is observed *)
  | ODiv                              (* silent divergence *)
  | OCons (l : @label E X) (o : obs)  (* a visible label *).

End Obs.
Arguments obs : clear implicits.

Program Definition hobs {E B X} : mon (obs E X -> S E B X -> Prop) :=
  {| body R o s :=
      match o with
      | ONil => True
      | ODiv => exists s', trans τ s s' /\ R ODiv s'
      | OCons l o' =>
          l <> τ /\
          exists s1 s2, taus s s1 /\ trans l s1 s2 /\ R o' s2
      end
  |}.
Next Obligation.
  destruct a; auto.
  - destruct H0 as (? & ? & ?); eauto.
  - destruct H0 as (? & ? & ? & ? & ? & ?); eauto 8.
Qed.

(* [has_obs o s]: [o] is an observation of [s] *)
Definition has_obs {E B X} := gfp (@hobs E B X).

Section Refinement.
  (* target: [E], [C], [X]; source: [F], [D], [Y] *)
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.

  Definition oom_label (l : @label E X) : Prop :=
    match l with ask e => oom e | _ => False end.

  Definition ub_label (l : @label F Y) : Prop :=
    match l with ask e => ub e | _ => False end.

  (* the source can ask an event of [ub] after silent steps *)
  Definition reaches_ub (s : S F D Y) : Prop :=
    exists s1 l s2, taus s s1 /\ trans l s1 s2 /\ ub_label l.

  Lemma reaches_ub_taus s s' : taus s s' -> reaches_ub s' -> reaches_ub s.
  Proof.
    intros TS (s1 & l & s2 & TS' & TR & UB).
    exists s1, l, s2. split; [eapply taus_trans; eauto | auto].
  Qed.

  (* [L] relates [τ] to [τ] only *)
  Lemma L_tau_l l' : L τ l' -> l' = τ.
  Proof. now inversion 1. Qed.

  Lemma L_not_tau l l' : L l l' -> l <> τ -> l' <> τ.
  Proof. intros HL NT ->. apply NT. now inversion HL. Qed.

  Lemma L_rcv l l' : is_rcv l -> L l l' -> is_rcv l'.
  Proof. intros RCV HL. destruct l; try contradiction. now inversion HL. Qed.

  Lemma reaches_ub_sub s s0 : sub s s0 -> reaches_ub s -> reaches_ub s0.
  Proof.
    intros SUB (s1 & l & s2 & TS & TR & UB).
    destruct (taus_trans_sub SUB TS TR) as (s1' & TS' & TR').
    exists s1', l, s2. auto.
  Qed.

  (* a source that waits for an answer does not reach [ub] *)
  Lemma reaches_ub_passive {Z} (e : F Z) g : ~ reaches_ub (Passive e g).
  Proof.
    intros (s1 & l & s2 & TS & TR & UB).
    inversion TS as [| ? a ? TRa TSa]; subst.
    - apply trans_passive_inv' in TR as (? & _ & ->). exact UB.
    - apply trans_passive_inv' in TRa as (? & _ & abs). inversion abs.
  Qed.

  Lemma reaches_ub_Seq s s0 : Seq s s0 -> reaches_ub s -> reaches_ub s0.
  Proof.
    intros EQ (s1 & l & s2 & TS & TR & UB).
    destruct (taus_trans_Seq EQ TS TR) as (s1' & TS' & TR').
    exists s1', l, s2. auto.
  Qed.

(*|
The reference definition
------------------------

[matches o s]: the source [s] accounts for the observation [o] of a
target.  It has a related observation, or reaches [ub] along the way, or
[o] ends in an event of [oom].
|*)
  Program Definition mt : mon (obs E X -> S F D Y -> Prop) :=
    {| body R o s :=
        reaches_ub s \/
        match o with
        | ONil => True
        | ODiv => exists s', trans τ s s' /\ R ODiv s'
        | OCons l o' =>
            oom_label l \/
            exists l' s1 s2,
              taus s s1 /\ trans l' s1 s2 /\ L l l' /\ R o' s2
        end
    |}.
  Next Obligation.
    destruct H0 as [? | H0]; [now left | right].
    destruct a; auto.
    - destruct H0 as (? & ? & ?); eauto.
    - destruct H0 as [? | (? & ? & ? & ? & ? & ? & ?)]; [now left | right].
      eauto 10.
  Qed.

  Definition matches := gfp mt.

  Definition tref (t : S E C X) (s : S F D Y) : Prop :=
    forall o, has_obs o t -> matches o s.

(*|
The simulation
--------------

A silent step of the target is answered by one or more silent steps of the
source, or by none: the second case is inductive, so it cannot go on
forever, and a target that diverges silently forces the source to.  A
visible step is answered by silent steps and a related visible step.
Either is answered by a source that reaches [ub].

The answer of the environment to an event is treated differently: the
source must be able to receive a related answer, and the continuations
are related for every related answer, not for one of them.  This is what
interpretation needs: two related handlers return one related pair of
answers, of their choosing.  When [L] relates an answer to at most one
answer (equality, for instance) it is the same as matching the
transition.
|*)
  #[warnings="-register-all"]
  Inductive wsF (R : S E C X -> S F D Y -> Prop)
    (t : S E C X) (s : S F D Y) : Prop :=
  | wsF_step :
      (forall t', trans τ t t' ->
             reaches_ub s \/
             (exists s', tausp s s' /\ R t' s') \/
             wsF R t' s) ->
      (forall l t', l <> τ -> ~ is_rcv l -> trans l t t' ->
               reaches_ub s \/
               oom_label l \/
               exists l' s1 s2,
                 taus s s1 /\ trans l' s1 s2 /\ L l l' /\ R t' s2) ->
      (forall l t', is_rcv l -> trans l t t' ->
               reaches_ub s \/
               ((exists l' s2, trans l' s s2 /\ L l l') /\
                (forall l' s2, trans l' s s2 -> L l l' -> R t' s2))) ->
      wsF R t s.

  Lemma wsF_mono (R R' : S E C X -> S F D Y -> Prop) :
    (forall t s, R t s -> R' t s) ->
    forall t s, wsF R t s -> wsF R' t s.
  Proof.
    intros HR. fix IH 3. intros t s [Hτ Hv Hr].
    apply wsF_step.
    - intros t' TR. destruct (Hτ t' TR) as [? | [(s' & ? & ?) | H]].
      + now left.
      + right. left. eauto.
      + right. right. apply IH, H.
    - intros l t' NT NR TR.
      destruct (Hv l t' NT NR TR) as [? | [? | (l' & s1 & s2 & ? & ? & ? & ?)]].
      + now left.
      + right. now left.
      + right. right. eauto 10.
    - intros l t' RCV TR. destruct (Hr l t' RCV TR) as [? | [EX ALL]].
      + now left.
      + right. split; [exact EX | intros; eauto].
  Qed.

  Program Definition ws : mon (S E C X -> S F D Y -> Prop) :=
    {| body R t s := wsF R t s |}.
  Next Obligation. eapply wsF_mono; eauto. Qed.

  Definition wsim := gfp ws.

  Lemma wsim_unfold t s : wsim t s -> wsF wsim t s.
  Proof. intros H. apply (gfp_pfp ws) in H. exact H. Qed.

  Lemma wsim_fold t s : wsF wsim t s -> wsim t s.
  Proof. intros H. apply (gfp_fp ws). exact H. Qed.

  Lemma wsF_ub R t s : reaches_ub s -> wsF R t s.
  Proof. intros UB. apply wsF_step; intros; now left. Qed.

  Lemma wsim_ub t s : reaches_ub s -> wsim t s.
  Proof. intros. now apply wsim_fold, wsF_ub. Qed.

(*|
Runs of the target
------------------
|*)

  (* a silent step of the target *)
  Lemma wsim_tau t t' s :
    wsim t s -> trans τ t t' ->
    reaches_ub s \/ exists s', taus s s' /\ wsim t' s'.
  Proof.
    intros SIM TR. apply wsim_unfold in SIM. destruct SIM as [Hτ _ _].
    destruct (Hτ t' TR) as [UB | [(s' & TS & SIM) | SIM]].
    - now left.
    - right. exists s'. split; [now apply tausp_taus | exact SIM].
    - right. exists s. split; [constructor | now apply wsim_fold].
  Qed.

  Lemma wsim_taus t t' s :
    taus t t' -> wsim t s ->
    reaches_ub s \/ exists s', taus s s' /\ wsim t' s'.
  Proof.
    intros TS. revert s. induction TS as [t0 | t0 t1 t2 TR TS IH]; intros u SIM.
    - right. exists u. split; [constructor | exact SIM].
    - destruct (wsim_tau SIM TR) as [UB | (u1 & TS1 & SIM1)]; [now left |].
      destruct (IH _ SIM1) as [UB | (u' & TS' & SIM')].
      + left. eapply reaches_ub_taus; eauto.
      + right. exists u'. split; [eapply taus_trans; eauto | exact SIM'].
  Qed.

  (* a visible step of the target *)
  Lemma wsim_vis t t' s l :
    wsim t s -> l <> τ -> trans l t t' ->
    reaches_ub s \/ oom_label l \/
    exists l' s1 s2, taus s s1 /\ trans l' s1 s2 /\ L l l' /\ wsim t' s2.
  Proof.
    intros SIM NT TR. apply wsim_unfold in SIM. destruct SIM as [_ Hv Hr].
    destruct l as [| Z e | Z e x | x].
    - now elim NT.
    - apply Hv; auto.
    - destruct (Hr (rcv e x) _ I TR) as [UB | [(l' & s2 & TR' & HL) ALL]]; [now left |].
      right. right. exists l', s, s2. repeat split; auto. exact (ALL _ _ TR' HL).
    - apply Hv; auto.
  Qed.

  (* the source may start earlier *)
  Lemma wsF_taus_r R :
    forall t s' , wsF R t s' -> forall s, taus s s' -> wsF R t s.
  Proof.
    fix IH 3. intros t s' [Hτ Hv Hr] s TS. apply wsF_step.
    - intros t' TR. destruct (Hτ t' TR) as [UB | [(s2 & TS2 & HR) | H]].
      + left. eapply reaches_ub_taus; eauto.
      + right. left. exists s2. split; [eapply taus_tausp; eauto | exact HR].
      + right. right. exact (IH t' s' H s TS).
    - intros l t' NT NR TR.
      destruct (Hv l t' NT NR TR) as [UB | [OOM | (l' & s1 & s2 & TS1 & TR' & HL & HR)]].
      + left. eapply reaches_ub_taus; eauto.
      + right. now left.
      + right. right. exists l', s1, s2. repeat split; auto.
        eapply taus_trans; eauto.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & TR' & HL) ALL]].
      + left. eapply reaches_ub_taus; eauto.
      + assert (s = s') by (eapply taus_rcv_inv; eauto using L_rcv). subst.
        right. split; eauto.
  Qed.

  (* the source, up to [Seq] *)
  Lemma wsF_Seq_r R :
    forall t s, wsF R t s -> forall s0, Seq s s0 -> wsF R t s0.
  Proof.
    fix IH 3. intros t s [Hτ Hv Hr] s0 EQ. apply wsF_step.
    - intros t' TR. destruct (Hτ t' TR) as [UB | [(s' & TP & HR) | H]].
      + left. eapply reaches_ub_Seq; eauto.
      + right. left. exists s'. split; [eapply tausp_Seq; eauto | exact HR].
      + right. right. exact (IH t' s H s0 EQ).
    - intros l t' NT NR TR.
      destruct (Hv l t' NT NR TR) as [UB | [OOM | (l' & s1 & s2 & TS & TR' & HL & HR)]].
      + left. eapply reaches_ub_Seq; eauto.
      + right. now left.
      + right. right. destruct (taus_trans_Seq EQ TS TR') as (s1' & TS' & TR'').
        exists l', s1', s2. auto.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & TR' & HL) ALL]].
      + left. eapply reaches_ub_Seq; eauto.
      + right. split.
        * exists l', s2. split; [now rewrite <- EQ | exact HL].
        * intros l'' s3 TR'' HL'. apply (ALL l'' s3); [now rewrite EQ | exact HL'].
  Qed.

  (* a source with more transitions *)
  Lemma wsF_sub_r R (s' : ctree F D Y) :
    forall t, wsF R t (Active s') -> forall s, sub (Active s') s -> wsF R t s.
  Proof.
    fix IH 2. intros t [Hτ Hv Hr] s SUB. apply wsF_step.
    - intros t' TR. destruct (Hτ t' TR) as [UB | [(s2 & TP & HR) | H]].
      + left. eapply reaches_ub_sub; eauto.
      + right. left. exists s2. split; [eapply tausp_sub; eauto | exact HR].
      + right. right. exact (IH t' H s SUB).
    - intros l t' NT NR TR.
      destruct (Hv l t' NT NR TR) as [UB | [OOM | (l' & s1 & s2 & TS & TR' & HL & HR)]].
      + left. eapply reaches_ub_sub; eauto.
      + right. now left.
      + right. right. destruct (taus_trans_sub SUB TS TR') as (s1' & TS' & TR'').
        exists l', s1', s2. auto.
    - intros l t' RCV TR.
      destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & TR' & HL) _]].
      + left. eapply reaches_ub_sub; eauto.
      + exfalso. destruct l; try contradiction. dependent destruction HL.
        now apply trans_rcv_active_inv in TR'.
  Qed.

  (* a target with fewer transitions *)
  Lemma wsF_sub_l R t t' r : sub t' t -> wsF R t r -> wsF R t' r.
  Proof.
    intros SUB [Hτ Hv Hr]. apply wsF_step.
    - intros u TR. exact (Hτ u (SUB _ _ TR)).
    - intros l u NT NR TR. exact (Hv l u NT NR (SUB _ _ TR)).
    - intros l u RCV TR. exact (Hr l u RCV (SUB _ _ TR)).
  Qed.

  Lemma wsim_Seq_r t s s0 : Seq s s0 -> wsim t s -> wsim t s0.
  Proof.
    intros EQ SIM. apply wsim_fold. eapply wsF_Seq_r; [| exact EQ].
    now apply wsim_unfold.
  Qed.

  (* a target that can only run out of memory: after finitely many silent
     steps, every visible step is an event of [oom] *)
  Inductive ooms (t : S E C X) : Prop :=
  | ooms_step :
      (forall t', trans τ t t' -> ooms t') ->
      (forall l t', l <> τ -> trans l t t' -> oom_label l) ->
      ooms t.

  Lemma wsF_ooms R t s : ooms t -> wsF R t s.
  Proof.
    induction 1 as [t Hτ IH Hv]. apply wsF_step.
    - intros t' TR. right. right. now apply IH.
    - intros l t' NT NR TR. right. left. eauto.
    - intros l t' RCV TR. exfalso.
      assert (NT : l <> τ) by (intros ->; exact RCV).
      specialize (Hv _ _ NT TR). destruct l; contradiction.
  Qed.

  Lemma ooms_Seq t t' : Seq t t' -> ooms t -> ooms t'.
  Proof.
    intros EQ H. revert t' EQ. induction H as [t Hτ IH Hv]. intros t' EQ.
    apply ooms_step.
    - intros u TR. rewrite <- EQ in TR. now apply (IH u TR).
    - intros l u NT TR. rewrite <- EQ in TR. eauto.
  Qed.

  (* the challenges of a target, moved along [Seq] *)
  Lemma wsF_Seq_l R t t' r : Seq t t' -> wsF R t r -> wsF R t' r.
  Proof.
    intros EQ [Hτ Hv Hr]. apply wsF_step.
    - intros u TR. rewrite <- EQ in TR. exact (Hτ u TR).
    - intros l u NT NR TR. rewrite <- EQ in TR. exact (Hv l u NT NR TR).
    - intros l u RCV TR. rewrite <- EQ in TR. exact (Hr l u RCV TR).
  Qed.

  Lemma wsim_taus_r t s s' : wsim t s' -> taus s s' -> wsim t s.
  Proof.
    intros SIM TS. apply wsim_fold. eapply wsF_taus_r; [| exact TS].
    now apply wsim_unfold.
  Qed.

  (* the target may be further on *)
  Lemma wsim_taus_l t t' s :
    wsim t s -> taus t t' -> reaches_ub s \/ wsim t' s.
  Proof.
    intros SIM TT. destruct (wsim_taus TT SIM) as [UB | (s' & TS & SIM')].
    - now left.
    - right. eapply wsim_taus_r; eauto.
  Qed.

(*|
Soundness
---------
|*)

  (* a target that diverges silently makes the source move *)
  Lemma wsF_div :
    forall t s, wsF wsim t s -> has_obs ODiv t ->
           reaches_ub s \/
           exists t' s', has_obs ODiv t' /\ tausp s s' /\ wsim t' s'.
  Proof.
    fix IH 3. intros t s [Hτ _ _] HO.
    apply (gfp_pfp hobs) in HO. destruct HO as (t' & TR & HO').
    destruct (Hτ t' TR) as [UB | [(s' & TS & SIM) | H]].
    - now left.
    - right. exists t', s'. auto.
    - exact (IH t' s H HO').
  Qed.

  Theorem wsim_tref t s : wsim t s -> tref t s.
  Proof.
    intros SIM o HO.
    assert (INV : exists t s0, taus s s0 /\ wsim t s0 /\ has_obs o t)
      by (exists t, s; auto).
    clear t SIM HO. revert o s INV. unfold matches. coinduction R CIH.
    intros o s (t & s0 & TS & SIM & HO).
    apply (gfp_pfp hobs) in HO. cbn. destruct o as [| | l o'].
    - now right.
    - (* divergence *)
      destruct HO as (t' & TR & HO').
      assert (HO : has_obs ODiv t).
      { apply (gfp_fp hobs). cbn. eauto. }
      clear t' TR HO'.
      inversion TS as [| ? sa ? TRa TSa]; subst.
      + apply wsim_unfold in SIM.
        destruct (wsF_div SIM HO) as [UB | (t' & s' & HO' & (sa & TRa & TSa) & SIM')].
        * now left.
        * right. exists sa. split; [exact TRa |].
          apply CIH. exists t', s'. auto.
      + right. exists sa. split; [exact TRa |].
        apply CIH. exists t, s0. auto.
    - destruct HO as (NT & t1 & t2 & TT & TR & HO').
      destruct (wsim_taus TT SIM) as [UB | (s1 & TS1 & SIM1)].
      { left. eapply reaches_ub_taus; eauto. }
      destruct (wsim_vis SIM1 NT TR)
        as [UB | [OOM | (l' & s2 & s3 & TS2 & TR' & HL & SIM2)]].
      + left. eapply reaches_ub_taus; [| exact UB].
        eapply taus_trans; eauto.
      + right. now left.
      + right. right. exists l', s2, s3. repeat split; auto.
        * eapply taus_trans; [exact TS |]. eapply taus_trans; eauto.
        * apply CIH. exists t2, s3. auto.
  Qed.

(*|
Strong simulation is a special case
-----------------------------------
|*)
  Lemma ssim_wsim
    (L_fun : forall l l1 l2, is_rcv l -> L l l1 -> L l l2 -> l1 = l2) t s :
    ssim L t s -> wsim t s.
  Proof.
    revert t s. unfold wsim. coinduction R CIH. intros t s SIM.
    apply (gfp_pfp (ss L)) in SIM. cbn in SIM. cbn. apply wsF_step.
    - intros t' TR. right. left.
      destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
      apply L_tau_l in HL. subst.
      exists s'. split; [exists s'; split; [exact TR' | constructor] |].
      now apply CIH.
    - intros l t' NT NR TR. right. right.
      destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
      exists l', s, s'. repeat split; auto.
    - intros l t' RCV TR. right.
      destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
      split; [eauto |].
      intros l'' s2 TR'' HL'. assert (l'' = l') by eauto. subst.
      assert (EQ : Seq s' s2) by (eapply trans_rcv_det; eauto using L_rcv).
      apply CIH. now rewrite <- EQ.
  Qed.

(*|
Checks on the definitions
-------------------------

A target with no transition refines everything, and so does any target
once the source reaches [ub] ([wsim_ub]).  The reference definition is not
vacuous: a value does not refine a source with no behaviour, and a target
that runs forever silently does not refine a source that returns.
|*)
  Lemma wsim_is_stuck t s : is_stuck t -> wsim t s.
  Proof.
    intros ST. apply wsim_fold, wsF_step; intros; exfalso; eapply ST; eauto.
  Qed.

  Lemma taus_stuck_inv (s : S F D Y) : taus (Active Stuck) s -> s = Active Stuck.
  Proof.
    inversion 1 as [| ? ? ? TR]; subst; [reflexivity |].
    now apply trans_stuck_inv in TR.
  Qed.

  Lemma taus_ret_inv (y : Y) (s : S F D Y) :
    taus (Active (Ret y)) s -> s = Active (Ret y).
  Proof.
    inversion 1 as [| ? ? ? TR]; subst; [reflexivity |].
    apply trans_ret_inv' in TR as [_ ?]. discriminate.
  Qed.

  Lemma ret_not_tref_stuck (x : X) :
    ~ tref (Active (Ret x : ctree E C X)) (Active (Stuck : ctree F D Y)).
  Proof.
    intros REF. specialize (REF (OCons (val x) ONil)).
    assert (HO : has_obs (OCons (val x) ONil) (Active (Ret x : ctree E C X))).
    { apply (gfp_fp hobs). cbn. split; [discriminate |].
      exists (Active (Ret x)), (Active Stuck).
      split; [constructor | split; [apply trans_ret |]].
      apply (gfp_fp hobs). exact I. }
    apply REF in HO. apply (gfp_pfp mt) in HO. cbn in HO.
    destruct HO as [(s1 & l & s2 & TS & TR & _) | [[] | (l' & s1 & s2 & TS & TR & _)]].
    - apply taus_stuck_inv in TS. subst. now apply trans_stuck_inv in TR.
    - apply taus_stuck_inv in TS. subst. now apply trans_stuck_inv in TR.
  Qed.

  Lemma spinS_not_tref_ret (y : Y) :
    ~ tref (Active (spinS : ctree E C X)) (Active (Ret y : ctree F D Y)).
  Proof.
    intros REF. specialize (REF ODiv).
    assert (HO : has_obs ODiv (Active (spinS : ctree E C X))).
    { unfold has_obs. coinduction R CIH. cbn.
      exists (Active spinS). split; [| exact CIH].
      rewrite ctree_eta at 1; cbn. apply trans_step. }
    apply REF in HO. apply (gfp_pfp mt) in HO. cbn in HO.
    destruct HO as [(s1 & l & s2 & TS & TR & UB) | (s' & TR & _)].
    - apply taus_ret_inv in TS. subst.
      apply trans_ret_inv' in TR as [_ ->]. destruct UB.
    - apply trans_ret_inv' in TR as [_ ?]. discriminate.
  Qed.

End Refinement.

(*|
Preorder
--------

For one signature of events and one type of values.  The cuts must agree
with the label relation: it reflects [oom] and preserves [ub], and no
event is both.  (An event that is both would let [t] refine [s] because
[s] reaches it, and [s] refine [r] because [s] asks it, with [t] and [r]
unrelated.)  [Leq] satisfies this for any cuts that are disjoint.
|*)
Section Preorder.
  Context {E : Type -> Type} {X : Type}.
  Variable L : lrel E E X X.
  Variable oom ub : forall Z, E Z -> Prop.

  Abbreviation wsim' := (wsim L oom ub).

  (* an answer is related to at most one answer *)
  Hypothesis L_fun : forall l l1 l2, is_rcv l -> L l l1 -> L l l2 -> l1 = l2.

  Lemma wsim_Seq {C} {LR : Reflexive L} (t s : S E C X) : Seq t s -> wsim' t s.
  Proof.
    revert t s. unfold wsim. coinduction R CIH. intros t s EQ. cbn.
    apply wsF_step.
    - intros t' TR. right. left. exists t'. rewrite EQ in TR.
      split; [exists t'; split; [exact TR | constructor] | now apply CIH].
    - intros l t' NT NR TR. right. right. rewrite EQ in TR.
      exists l, s, t'. repeat split; auto.
    - intros l t' RCV TR. right. rewrite EQ in TR. split; [eauto |].
      intros l' s2 TR' HL. assert (l' = l) by (symmetry; eauto). subst.
      apply CIH. eapply trans_rcv_det; eauto.
  Qed.

  Lemma wsim_refl {C} {LR : Reflexive L} (t : S E C X) : wsim' t t.
  Proof. now apply wsim_Seq. Qed.

  Hypothesis L_oom : forall l l', L l l' -> oom_label oom l' -> oom_label oom l.
  Hypothesis L_ub : forall l l', L l l' -> ub_label ub l -> ub_label ub l'.
  Hypothesis ub_not_oom : forall l, ub_label (Y := X) ub l -> ~ oom_label oom l.

  (* [ub] goes up the simulation *)
  Lemma reaches_ub_wsim {C D} (s : S E C X) (r : S E D X) :
    wsim' s r -> reaches_ub ub s -> reaches_ub ub r.
  Proof.
    intros SIM (s1 & l & s2 & TS & TR & UB).
    destruct (wsim_taus TS SIM) as [? | (r1 & TR1 & SIM1)]; [assumption |].
    assert (NT : l <> τ) by (intros ->; exact UB).
    destruct (wsim_vis SIM1 NT TR) as [UB' | [OOM | (l' & r2 & r3 & TS2 & TR' & HL & _)]].
    - eapply reaches_ub_taus; eauto.
    - now apply ub_not_oom in UB.
    - exists r2, l', r3. repeat split; eauto using taus_trans.
  Qed.

  Section Trans.
    Context {C1 C2 C3 : Type -> Type} {LT : Transitive L}.

    Let Rc (t : S E C1 X) (r : S E C3 X) : Prop :=
          exists s : S E C2 X, wsim' t s /\ wsim' s r.

    Lemma wsF_trans :
      forall (s : S E C2 X) (r : S E C3 X), wsF L oom ub wsim' s r ->
      forall (t : S E C1 X), wsF L oom ub wsim' t s -> wsF L oom ub Rc t r.
    Proof.
      fix OUT 3. intros s r D23.
      assert (SIM23 : wsim' s r) by now apply wsim_fold.
      destruct D23 as [Gτ Gv Gr].
      fix IN 2. intros t [Hτ Hv Hr]. apply wsF_step.
      - intros t' TR. destruct (Hτ t' TR) as [UB | [(s' & (s1 & TR1 & TS1) & SIM) | H]].
        + left. eapply reaches_ub_wsim; eauto.
        + destruct (Gτ s1 TR1) as [UB | [(r1 & TP & SIM1) | D23']].
          * now left.
          * destruct (wsim_taus_l SIM1 TS1) as [UB | SIM1'].
            -- left. eapply reaches_ub_taus; [apply tausp_taus |]; eauto.
            -- right. left. exists r1. split; [exact TP |]. exists s'. auto.
          * right. right. apply (OUT s1 r D23' t').
            apply wsim_unfold. eapply wsim_taus_r; eauto.
        + right. right. exact (IN t' H).
      - intros l t' NT NR TR.
        destruct (Hv l t' NT NR TR) as [UB | [OOM | (l' & s1 & s2 & TS1 & TR' & HL & SIM)]].
        + left. eapply reaches_ub_wsim; eauto.
        + right. now left.
        + destruct (wsim_taus TS1 SIM23) as [UB | (r1 & TR1 & SIM1)]; [now left |].
          assert (NT' : l' <> τ) by (eapply L_not_tau; eauto).
          destruct (wsim_vis SIM1 NT' TR')
            as [UB | [OOM | (l'' & r2 & r3 & TS2 & TR'' & HL' & SIM2)]].
          * left. eapply reaches_ub_taus; eauto.
          * right. left. eauto.
          * right. right. exists l'', r2, r3. repeat split; auto.
            -- eapply taus_trans; eauto.
            -- etransitivity; eauto.
            -- exists s2. auto.
      - intros l t' RCV TR.
        destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & TR' & HL) ALL]].
        + left. eapply reaches_ub_wsim; eauto.
        + assert (RCV' : is_rcv l') by (eapply L_rcv; eauto).
          destruct (Gr l' s2 RCV' TR') as [UB | [(l'' & r2 & TR'' & HL') ALL']];
            [now left |].
          right. split.
          * exists l'', r2. split; [exact TR'' | etransitivity; [exact HL | exact HL']].
          * intros l3 r3 TR3 HL3.
            assert (l3 = l'')
              by (eapply L_fun; [exact RCV | exact HL3 | etransitivity; [exact HL | exact HL']]).
            subst. exists s2. split; [exact (ALL _ _ TR' HL) | exact (ALL' _ _ TR3 HL')].
    Qed.

    Theorem wsim_trans (t : S E C1 X) (s : S E C2 X) (r : S E C3 X) :
      wsim' t s -> wsim' s r -> wsim' t r.
    Proof.
      intros H12 H23. assert (HR : Rc t r) by (exists s; auto).
      clear s H12 H23. revert t r HR. unfold wsim at 1. coinduction R CIH.
      intros t r (s & H12 & H23). cbn.
      eapply wsF_mono; [| eapply wsF_trans; apply wsim_unfold; eassumption].
      intros ? ? ?. now apply CIH.
    Qed.

  End Trans.

End Preorder.

(*|
Congruence for [bind]
---------------------

The prefixes are related at any relation [SS] on the values they return,
the continuations pointwise on [SS].  It is stated on states, with the
library's [bindS].
|*)
Section Bind.
  Context {E F C D : Type -> Type} {X Y X' Y' : Type}.
  Variable L : lrel E F X' Y'.
  Variable SS : rel X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable k : X -> ctree E C X'.
  Variable k' : Y -> ctree F D Y'.

  Let Lp : lrel E F X Y := upd_rel L SS.

  (* runs of the prefix are runs of the bind *)
  Lemma taus_bindS {B Z Z'} (s s' : S F B Z) (g : Z -> ctree F B Z') :
    taus s s' -> taus (bindS s g) (bindS s' g).
  Proof.
    induction 1; [constructor |].
    eapply taus_step; [| eassumption].
    eapply trans_bindS_l; [constructor | eassumption].
  Qed.

  Lemma tausp_bindS {B Z Z'} (s s' : S F B Z) (g : Z -> ctree F B Z') :
    tausp s s' -> tausp (bindS s g) (bindS s' g).
  Proof.
    intros (s1 & TR & TS). exists (bindS s1 g). split.
    - eapply trans_bindS_l; [constructor | eassumption].
    - now apply taus_bindS.
  Qed.

  Lemma reaches_ub_bindS (s : S F D Y) :
    reaches_ub ub s -> reaches_ub ub (bindS s k').
  Proof.
    intros (s1 & l & s2 & TS & TR & UB).
    destruct l as [| Z e | |]; try contradiction.
    exists (bindS s1 k'), (ask e), (bindS s2 k'). split; [| split].
    - now apply taus_bindS.
    - eapply trans_bindS_l; [constructor | eassumption].
    - exact UB.
  Qed.

  Lemma same_label_L_inv (l0 : @label E X) (l : @label E X')
    (l0' : @label F Y) (l' : @label F Y') :
    same_label l0 l -> same_label l0' l' -> L l l' -> Lp l0 l0'.
  Proof.
    intros SL SL' HL. destruct SL; destruct SL'; dependent destruction HL;
      constructor; exact HR.
  Qed.

  (* a label of the prefix, related at the type of the whole *)
  Lemma same_label_L (l0 : @label E X) (l : @label E X') (l' : @label F Y) :
    same_label l0 l -> Lp l0 l' ->
    exists l'' : @label F Y', same_label l' l'' /\ L l l''.
  Proof.
    intros SL HL. destruct SL; dependent destruction HL.
    - exists τ. split; constructor.
    - exists (ask f). split; constructor. exact HR.
    - exists (rcv f y). split; constructor. exact HR.
  Qed.

  (* once the prefix has returned [y], the source is [k' y] *)
  Section Returned.
    Variable t1 : ctree F D Y.
    Variable y : Y.
    Hypothesis RET : trans (val y) (Active t1) (Active Stuck).

    Lemma run_bind_r (s1 s2 : S F D Y') (l : @label F Y') :
      taus (Active (k' y)) s1 -> trans l s1 s2 ->
      exists s1', taus (Active (t1 >>= k')) s1' /\ trans l s1' s2.
    Proof.
      intros TS TR. inversion TS as [| ? a ? TRa TSa]; subst.
      - eexists. split; [constructor |]. eapply trans_bind_r; eauto.
      - exists s1. split; [| exact TR].
        eapply taus_step; [| exact TSa]. eapply trans_bind_r; eauto.
    Qed.

    Lemma tausp_bind_r (s' : S F D Y') :
      tausp (Active (k' y)) s' -> tausp (Active (t1 >>= k')) s'.
    Proof.
      intros (a & TR & TS). exists a. split; [| exact TS].
      eapply trans_bind_r; eauto.
    Qed.

    Lemma reaches_ub_bind_r :
      reaches_ub ub (Active (k' y)) -> reaches_ub ub (Active (t1 >>= k')).
    Proof.
      intros (s1 & l & s2 & TS & TR & UB).
      destruct (run_bind_r TS TR) as (s1' & TS' & TR').
      exists s1', l, s2. auto.
    Qed.

    Lemma wsF_bind_r (R : S E C X' -> S F D Y' -> Prop) :
      forall t, wsF L oom ub R t (Active (k' y)) ->
           wsF L oom ub R t (Active (t1 >>= k')).
    Proof.
      fix IH 2. intros t [Hτ Hv Hr]. apply wsF_step.
      - intros t' TR. destruct (Hτ t' TR) as [UB | [(s' & TP & HR) | H]].
        + left. now apply reaches_ub_bind_r.
        + right. left. exists s'. split; [now apply tausp_bind_r | exact HR].
        + right. right. exact (IH t' H).
      - intros l t' NT NR TR.
        destruct (Hv l t' NT NR TR) as [UB | [OOM | (l' & s1 & s2 & TS & TR' & HL & HR)]].
        + left. now apply reaches_ub_bind_r.
        + right. now left.
        + right. right. destruct (run_bind_r TS TR') as (s1' & TS' & TR'').
          exists l', s1', s2. auto.
      - intros l t' RCV TR.
        destruct (Hr l t' RCV TR) as [UB | [(l' & s2 & TR' & HL) _]].
        + left. now apply reaches_ub_bind_r.
        + exfalso. destruct l; try contradiction. dependent destruction HL.
          now apply trans_rcv_active_inv in TR'.
    Qed.

  End Returned.

  Lemma ooms_bindS (st : S E C X) : ooms oom st -> ooms oom (bindS st k).
  Proof.
    induction 1 as [st Hτ IH Hv]. apply ooms_step.
    - intros u TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & _)].
      + inversion SL; subst. eapply ooms_Seq; [symmetry; exact EQ |].
        now apply IH.
      + destruct (Hv (val x) _ ltac:(discriminate) TRx).
    - intros l u NT TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & _)].
      + assert (NT0 : l0 <> τ) by (intros ->; inversion SL; subst; now apply NT).
        specialize (Hv _ _ NT0 TR). destruct SL; exact Hv.
      + destruct (Hv (val x) _ ltac:(discriminate) TRx).
  Qed.

  (* The rule is first stated up to a relation [R0], for use inside
     coinductive proofs: the continuations are related by one step of the
     simulation, with [R0] or a bind of related prefixes afterwards. *)
  Section Gen.
  Variable R0 : S E C X' -> S F D Y' -> Prop.

  (* related by the prefixes, or by [R0] *)
  Definition bind_clo (t : S E C X') (r : S F D Y') : Prop :=
        (exists st ss, wsim Lp oom ub st ss /\
                  Seq t (bindS st k) /\ Seq r (bindS ss k'))
        \/ R0 t r.
  Let Rb := bind_clo.

  Hypothesis Hk : forall x y, SS x y ->
      wsF L oom ub Rb (Active (k x)) (Active (k' y)).

  Lemma wsF_bind :
    forall st ss, wsF Lp oom ub (wsim Lp oom ub) st ss ->
             wsF L oom ub Rb (bindS st k) (bindS ss k').
  Proof.
    fix IH 3. intros st ss Dv.
    assert (SIM : wsim Lp oom ub st ss) by now apply wsim_fold.
    destruct Dv as [Hτ Hv Hr].
    (* the prefix returns: the continuations take over *)
    assert (RETURN : forall x, trans (val x) st (Active Stuck) ->
                          wsF L oom ub Rb (Active (k x)) (bindS ss k')).
    { intros x TRx.
      destruct (Hv (val x) (Active Stuck) ltac:(discriminate) (fun F : False => F) TRx)
        as [UB | [[] | (l' & ss1 & ss2 & TS & TR' & HL & _)]].
      - apply wsF_ub. now apply reaches_ub_bindS.
      - dependent destruction HL. rename y into y0.
        destruct ss1 as [t1 | Z e g];
          [| exfalso; apply trans_passive_inv' in TR' as (? & _ & abs); inv abs].
        rewrite (trans_val_inv' TR') in TR'.
        eapply wsF_taus_r; [| apply taus_bindS; exact TS]. cbn.
        apply wsF_bind_r with (y := y0); [exact TR' |].
        now apply Hk. }
    apply wsF_step.
    - intros u TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + inversion SL; subst.
        destruct (Hτ st2 TR) as [UB | [(ss' & TP & SIM') | D']].
        * left. now apply reaches_ub_bindS.
        * right. left. exists (bindS ss' k'). split; [now apply tausp_bindS |].
          left. exists st2, ss'. split; [exact SIM' | split; [exact EQ | reflexivity]].
        * right. right. eapply wsF_Seq_l; [symmetry; exact EQ |].
          exact (IH st2 ss D').
      + destruct (RETURN x TRx) as [Kτ _ _]. exact (Kτ u TR).
    - intros l u NT NR TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + assert (NT0 : l0 <> τ) by (intros ->; inversion SL; subst; now apply NT).
        assert (NR0 : ~ is_rcv l0) by (destruct SL; auto).
        destruct (Hv l0 st2 NT0 NR0 TR) as [UB | [OOM | (l' & ss1 & ss2 & TS & TR' & HL & SIM')]].
        * left. now apply reaches_ub_bindS.
        * right. left. destruct SL; exact OOM.
        * right. right.
          destruct (same_label_L SL HL) as (l'' & SL' & HL').
          exists l'', (bindS ss1 k'), (bindS ss2 k'). repeat split.
          -- now apply taus_bindS.
          -- eapply trans_bindS_l; eassumption.
          -- exact HL'.
          -- left. exists st2, ss2.
             split; [exact SIM' | split; [exact EQ | reflexivity]].
      + destruct (RETURN x TRx) as [_ Kv _]. exact (Kv l u NT NR TR).
    - intros l u RCV TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + assert (RCV0 : is_rcv l0) by (destruct SL; auto).
        destruct (Hr l0 st2 RCV0 TR) as [UB | [(l' & ss2 & TR' & HL) ALL]].
        * left. now apply reaches_ub_bindS.
        * right. destruct (same_label_L SL HL) as (l'' & SL' & HL'). split.
          -- exists l'', (bindS ss2 k').
             split; [eapply trans_bindS_l; eassumption | exact HL'].
          -- intros l3 r3 TR3 HL3.
             apply trans_bindS_inv in TR3
                 as [(l03 & ss3 & SL3 & TR3 & EQ3) | (y & TRy & TR3)].
             ++ left. exists st2, ss3. split; [| split; [exact EQ | exact EQ3]].
                apply (ALL l03 ss3); [exact TR3 | exact (same_label_L_inv SL SL3 HL3)].
             ++ exfalso. destruct l; try contradiction.
                dependent destruction HL3.
                now apply trans_rcv_active_inv in TR3.
      + destruct (RETURN x TRx) as [_ _ Kr]. exact (Kr l u RCV TR).
  Qed.

  End Gen.

  Hypothesis Hk : forall x y, SS x y ->
      wsim L oom ub (Active (k x)) (Active (k' y)).

  Let Rb := bind_clo (wsim L oom ub).

  Lemma Hk_gen : forall x y, SS x y ->
      wsF L oom ub Rb (Active (k x)) (Active (k' y)).
  Proof.
    intros x y HS. eapply wsF_mono; [| apply wsim_unfold, Hk, HS].
    intros ? ? ?. now right.
  Qed.

  Theorem wsim_bindS (st : S E C X) (ss : S F D Y) :
    wsim Lp oom ub st ss ->
    wsim L oom ub (bindS st k) (bindS ss k').
  Proof.
    intros SIM.
    assert (HR : Rb (bindS st k) (bindS ss k')).
    { left. exists st, ss. split; [exact SIM | split; reflexivity]. }
    revert HR. generalize (bindS st k) as t, (bindS ss k') as r.
    clear st ss SIM. unfold wsim at 1. coinduction R CIH.
    intros t r [(st & ss & SIM & EQ & EQ') | SIM]; cbn.
    - eapply wsF_Seq_l; [symmetry; exact EQ |].
      eapply wsF_Seq_r; [| symmetry; exact EQ'].
      eapply wsF_mono; [| apply (wsF_bind Hk_gen), wsim_unfold, SIM].
      intros ? ? ?. now apply CIH.
    - eapply wsF_mono; [| apply wsim_unfold, SIM].
      intros ? ? ?. apply CIH. now right.
  Qed.

  Corollary wsim_bind (t : ctree E C X) (s : ctree F D Y) :
    wsim Lp oom ub (Active t) (Active s) ->
    wsim L oom ub (Active (t >>= k)) (Active (s >>= k')).
  Proof. apply (@wsim_bindS (Active t) (Active s)). Qed.

End Bind.
