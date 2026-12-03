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

From Coinduction Require Import all.

From ITree Require Import Core.Subevent.

From CTree Require Import
     CTree
     Eq.Equ
     Eq.Main.Trans
     Eq.Main.SSim.

Import CoindNotations.
Import CTree.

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

  Variant oom_label : @label E X -> Prop :=
  | OomL Z (e : E Z) : oom e -> oom_label (ask e).

  (* the source can ask an event of [ub] after silent steps *)
  Definition reaches_ub (s : S F D Y) : Prop :=
    exists s1 Z (e : F Z) s2, taus s s1 /\ trans (ask e) s1 s2 /\ ub e.

  Lemma reaches_ub_taus s s' : taus s s' -> reaches_ub s' -> reaches_ub s.
  Proof.
    intros TS (s1 & Z & e & s2 & TS' & TR & UB).
    exists s1, Z, e, s2. split; [eapply taus_trans; eauto | auto].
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
|*)
  #[warnings="-register-all"]
  Inductive wsF (R : S E C X -> S F D Y -> Prop)
    (t : S E C X) (s : S F D Y) : Prop :=
  | wsF_ub : reaches_ub s -> wsF R t s
  | wsF_step :
      (forall t', trans τ t t' ->
             (exists s', tausp s s' /\ R t' s') \/ wsF R t' s) ->
      (forall l t', l <> τ -> trans l t t' ->
               oom_label l \/
               exists l' s1 s2,
                 taus s s1 /\ trans l' s1 s2 /\ L l l' /\ R t' s2) ->
      wsF R t s.

  Lemma wsF_mono (R R' : S E C X -> S F D Y -> Prop) :
    (forall t s, R t s -> R' t s) ->
    forall t s, wsF R t s -> wsF R' t s.
  Proof.
    intros HR. fix IH 3. intros t s [UB | Hτ Hv].
    - now apply wsF_ub.
    - apply wsF_step.
      + intros t' TR. destruct (Hτ t' TR) as [(s' & ? & ?) | H].
        * left. eauto.
        * right. apply IH, H.
      + intros l t' NT TR.
        destruct (Hv l t' NT TR) as [? | (l' & s1 & s2 & ? & ? & ? & ?)].
        * now left.
        * right. eauto 10.
  Qed.

  Program Definition ws : mon (S E C X -> S F D Y -> Prop) :=
    {| body R t s := wsF R t s |}.
  Next Obligation. eapply wsF_mono; eauto. Qed.

  Definition wsim := gfp ws.

  Lemma wsim_unfold t s : wsim t s -> wsF wsim t s.
  Proof. intros H. apply (gfp_pfp ws) in H. exact H. Qed.

  Lemma wsim_fold t s : wsF wsim t s -> wsim t s.
  Proof. intros H. apply (gfp_fp ws). exact H. Qed.

(*|
Soundness
---------
|*)

  (* a silent step of the target *)
  Lemma wsim_tau t t' s :
    wsim t s -> trans τ t t' ->
    reaches_ub s \/ exists s', taus s s' /\ wsim t' s'.
  Proof.
    intros SIM TR. apply wsim_unfold in SIM. destruct SIM as [UB | Hτ _].
    - now left.
    - right. destruct (Hτ t' TR) as [(s' & TS & SIM) | SIM].
      + exists s'. split; [now apply tausp_taus | exact SIM].
      + exists s. split; [constructor | now apply wsim_fold].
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
    intros SIM NT TR. apply wsim_unfold in SIM. destruct SIM as [UB | _ Hv].
    - now left.
    - right. exact (Hv l t' NT TR).
  Qed.

  (* a target that diverges silently makes the source move *)
  Lemma wsF_div :
    forall t s, wsF wsim t s -> has_obs ODiv t ->
           reaches_ub s \/
           exists t' s', has_obs ODiv t' /\ tausp s s' /\ wsim t' s'.
  Proof.
    fix IH 3. intros t s [UB | Hτ _] HO.
    - now left.
    - apply (gfp_pfp hobs) in HO. destruct HO as (t' & TR & HO').
      destruct (Hτ t' TR) as [(s' & TS & SIM) | H].
      + right. exists t', s'. auto.
      + exact (IH t' s H HO').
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
  Lemma ssim_wsim t s : ssim L t s -> wsim t s.
  Proof.
    revert t s. unfold wsim. coinduction R CIH. intros t s SIM.
    apply (gfp_pfp (ss L)) in SIM. cbn in SIM. cbn. apply wsF_step.
    - intros t' TR. left.
      destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
      inversion HL; subst.
      exists s'. split; [exists s'; split; [exact TR' | constructor] |].
      now apply CIH.
    - intros l t' NT TR. right.
      destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
      exists l', s, s'. repeat split; auto.
  Qed.

(*|
Checks on the definitions
-------------------------

A target with no transition refines everything, and so does any target
once the source reaches [ub].  The reference definition is not vacuous: a
value does not refine a source with no behaviour, and a target that runs
forever silently does not refine a source that returns.
|*)
  Lemma wsim_is_stuck t s : is_stuck t -> wsim t s.
  Proof.
    intros ST. apply wsim_fold, wsF_step; intros; exfalso; eapply ST; eauto.
  Qed.

  Lemma wsim_ub t s : reaches_ub s -> wsim t s.
  Proof. intros. now apply wsim_fold, wsF_ub. Qed.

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
    destruct HO as [(s1 & Z & e & s2 & TS & TR & _) | [OOM | (l' & s1 & s2 & TS & TR & _)]].
    - apply taus_stuck_inv in TS. subst. now apply trans_stuck_inv in TR.
    - inversion OOM.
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
    destruct HO as [(s1 & Z & e & s2 & TS & TR & _) | (s' & TR & _)].
    - apply taus_ret_inv in TS. subst.
      apply trans_ret_inv' in TR as [_ ?]. discriminate.
    - apply trans_ret_inv' in TR as [_ ?]. discriminate.
  Qed.

End Refinement.
