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

The simulation also takes two sets of angelic events, of the target
([angt]) and of the source ([angs]).  An angelic event is a choice made in
favour of the program: for the source the proof goes on for every answer,
for the target for one answer, chosen after the source has run.  It is
not observed, and counts as a step.  The reference definition does not
know of them; the two are related when there are none.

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

(*|
Runs of the source
------------------

Some events of the source are angelic: the source asks them, and the
proof has to go on for every answer.  [srun ang P b s]: by silent steps,
and under every answer to its angelic events, [s] reaches states in [P].
The boolean records whether a step was taken: [P b s'] with [b = false]
is [s' = s], unmoved.  An angelic event counts as a step.
|*)
Section SRun.
  Context {F D : Type -> Type} {Y : Type}.
  Variable ang : forall Z, F Z -> Prop.

  Inductive srun (P : bool -> S F D Y -> Prop) : bool -> S F D Y -> Prop :=
  | sr_done b s : P b s -> srun P b s
  | sr_tau b s s' : trans τ s s' -> srun P true s' -> srun P b s
  | sr_ang b s Z (e : F Z) k :
      ang e -> trans (ask e) s (Passive e k) ->
      (forall x, srun P true (Active (k x))) -> srun P b s.

  Lemma srun_mono P Q :
    (forall b s, P b s -> Q b s) -> forall b s, srun P b s -> srun Q b s.
  Proof.
    intros HPQ b s A. induction A as [| ? ? ? TR _ IH | ? ? ? ? ? AN TR _ IH].
    - apply sr_done. auto.
    - eapply sr_tau; eauto.
    - eapply sr_ang; eauto.
  Qed.

  (* runs compose *)
  Lemma srun_bind P Q b s :
    srun P b s -> (forall b' s', P b' s' -> srun Q b' s') -> srun Q b s.
  Proof.
    intros A HPQ. induction A as [| ? ? ? TR _ IH | ? ? ? ? ? AN TR _ IH].
    - auto.
    - eapply sr_tau; eauto.
    - eapply sr_ang; eauto.
  Qed.

  (* a run may be said to have moved *)
  Lemma srun_up P :
    (forall s, P false s -> P true s) -> forall b s, srun P b s -> srun P true s.
  Proof.
    intros UP b s A. destruct A as [b s p | b s s' TR A | b s Z e k AN TR Hk].
    - apply sr_done. destruct b; auto.
    - eapply sr_tau; eauto.
    - eapply sr_ang; eauto.
  Qed.

  Lemma srun_any P b s :
    (forall s, P false s -> P true s) -> srun P false s -> srun P b s.
  Proof. intros UP A. destruct b; [eapply srun_up; eauto | exact A]. Qed.

  (* a run that starts as moved ends as moved *)
  Lemma srun_true P s :
    srun P true s -> srun (fun b s' => b = true /\ P b s') true s.
  Proof.
    intros A. remember true as b eqn:EQ.
    induction A as [| ? ? ? TR _ IH | ? ? ? ? ? AN TR _ IH]; subst.
    - apply sr_done. auto.
    - eapply sr_tau; eauto.
    - eapply sr_ang; eauto.
  Qed.

  (* silent steps first *)
  Lemma srun_taus P b s s' :
    (forall s, P false s -> P true s) -> taus s s' -> srun P b s' -> srun P b s.
  Proof.
    intros UP TS. revert b. induction TS as [| a c d TR TS IH]; intros b A; [exact A |].
    eapply sr_tau; [exact TR |]. eapply srun_up; eauto.
  Qed.

  (* the start replaced by a state with more transitions *)
  Lemma srun_start P Q b a a' :
    sub a a' -> (P b a -> Q b a') -> (forall b s, P b s -> Q b s) ->
    srun P b a -> srun Q b a'.
  Proof.
    intros SUB H0 HPQ A. destruct A as [b a p | b a c TR A | b a Z e k AN TR Hk].
    - apply sr_done. auto.
    - eapply sr_tau; [apply SUB, TR | eapply srun_mono; eauto].
    - eapply sr_ang; [exact AN | apply SUB, TR |].
      intros x. eapply srun_mono; eauto.
  Qed.

  (* without angelic events, a run is a path *)
  Lemma srun_taus_inv P b s :
    (forall Z (e : F Z), ~ ang e) ->
    srun P b s ->
    exists b' s', taus s s' /\ P b' s' /\
             ((s' = s /\ b' = b) \/ (b' = true /\ tausp s s')).
  Proof.
    intros NA A. induction A as [b s p | b s s1 TR _ IH | b s Z e k AN _ _ _].
    - exists b, s. split; [constructor | split; [exact p | now left]].
    - destruct IH as (b' & s' & TS & p & H). exists b', s'.
      split; [eapply taus_step; eauto | split; [exact p |]].
      right. split; [destruct H as [[_ ->] | [-> _]]; reflexivity |].
      exists s1. auto.
    - now apply NA in AN.
  Qed.

End SRun.

#[global] Hint Constructors srun : core.

Section Refinement.
  (* target: [E], [C], [X]; source: [F], [D], [Y] *)
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  (* the angelic events of the target and of the source *)
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Definition oom_label (l : @label E X) : Prop :=
    match l with ask e => oom e | _ => False end.

  Definition ub_label (l : @label F Y) : Prop :=
    match l with ask e => ub e | _ => False end.

  Definition angt_label (l : @label E X) : Prop :=
    match l with ask e => angt e | _ => False end.

  Definition angs_label (l : @label F Y) : Prop :=
    match l with ask e => angs e | _ => False end.

  (* the source can ask an event of [ub] *)
  Definition ub_now (s : S F D Y) : Prop :=
    exists l s2, trans l s s2 /\ ub_label l.

  (* ... after a run *)
  Definition reaches_ub (s : S F D Y) : Prop :=
    srun angs (fun _ s' => ub_now s') false s.

  (* ... after silent steps: the notion of the reference definition *)
  Definition reaches_ubp (s : S F D Y) : Prop :=
    exists s1 l s2, taus s s1 /\ trans l s1 s2 /\ ub_label l.

  Lemma reaches_ubp_taus s s' : taus s s' -> reaches_ubp s' -> reaches_ubp s.
  Proof.
    intros TS (s1 & l & s2 & TS' & TR & UB).
    exists s1, l, s2. split; [eapply taus_trans; eauto | auto].
  Qed.

  Lemma ub_now_sub s s0 : sub s s0 -> ub_now s -> ub_now s0.
  Proof. intros SUB (l & s2 & TR & UB). exists l, s2. auto. Qed.

  (* [L] relates [τ] to [τ] only *)
  Lemma L_tau_l l' : L τ l' -> l' = τ.
  Proof. now inversion 1. Qed.

  Lemma L_not_tau l l' : L l l' -> l <> τ -> l' <> τ.
  Proof. intros HL NT ->. apply NT. now inversion HL. Qed.

  Lemma L_rcv l l' : is_rcv l -> L l l' -> is_rcv l'.
  Proof. intros RCV HL. destruct l; try contradiction. now inversion HL. Qed.

  Lemma reaches_ub_sub s s0 : sub s s0 -> reaches_ub s -> reaches_ub s0.
  Proof.
    intros SUB UB. eapply srun_start; [exact SUB | | | exact UB]; cbn.
    - now apply ub_now_sub.
    - auto.
  Qed.

  Lemma reaches_ub_Seq s s0 : Seq s s0 -> reaches_ub s -> reaches_ub s0.
  Proof. intros EQ. now apply reaches_ub_sub, sub_Seq. Qed.

  (* a source that waits for an answer does not reach [ub] *)
  Lemma reaches_ub_passive {Z} (e : F Z) g : ~ reaches_ub (Passive e g).
  Proof.
    intros UB. inversion UB as [? ? (l & s2 & TR & U) | ? ? ? TR | ? ? ? ? ? _ TR]; subst.
    - apply trans_passive_inv' in TR as (? & _ & ->). exact U.
    - apply trans_passive_inv' in TR as (? & _ & abs). inversion abs.
    - apply trans_passive_inv' in TR as (? & _ & abs). inversion abs.
  Qed.

(*|
The reference definition
------------------------

[matches o s]: the source [s] accounts for the observation [o] of a
target.  It has a related observation, or reaches [ub] along the way, or
[o] ends in an event of [oom].  It does not know of angelic events: with
them a behaviour is not a sequence of labels, and the simulation below is
related to it only when there are none.
|*)
  Program Definition mt : mon (obs E X -> S F D Y -> Prop) :=
    {| body R o s :=
        reaches_ubp s \/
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

Each step of the target is answered by a run of the source ([srun]), and
where the run ends:

- a silent step [t -> t']: the source has moved and the simulation goes
  on, or the simulation goes on inductively.  The inductive case is
  where the source may stay put; it cannot go on forever, so a target
  that diverges silently forces the source to move forever.
- a visible step: the source has a related visible step, which is not an
  angelic event, or the label is an event of [oom].
- an angelic event of the target: as for a silent step, for one answer,
  chosen after the run of the source.  So the angelic choices of the
  source come first and are "for all", those of the target "there
  exists".  An angelic event is never matched as a visible step.

A run may also end where the source can ask an event of [ub].

The answer of the environment to an event that is not angelic is treated
differently: the source must be able to receive a related answer, and
the continuations are related for every related answer, not for one of
them.  This is what interpretation needs: two related handlers return
one related pair of answers, of their choosing.
|*)

  (* where the run that answers a silent step ends *)
  Definition lf_tau (R W : S E C X -> S F D Y -> Prop) (t' : S E C X) :
    bool -> S F D Y -> Prop :=
    fun b s' => ub_now s' \/ (b = true /\ R t' s') \/ W t' s'.

  (* ... a visible step *)
  Definition lf_vis (R : S E C X -> S F D Y -> Prop) (l : @label E X)
    (t' : S E C X) : bool -> S F D Y -> Prop :=
    fun _ s1 => ub_now s1 \/ oom_label l \/
             exists l' s2, trans l' s1 s2 /\ L l l' /\ ~ angs_label l' /\ R t' s2.

  (* ... an angelic event *)
  Definition lf_ang (R W : S E C X -> S F D Y -> Prop) {Z}
    (k : Z -> ctree E C X) : bool -> S F D Y -> Prop :=
    fun b s' => ub_now s' \/
             exists x, (b = true /\ R (Active (k x)) s') \/ W (Active (k x)) s'.

  (* one step of the simulation; [W] is the inductive case *)
  Definition wsB (R W : S E C X -> S F D Y -> Prop)
    (t : S E C X) (s : S F D Y) : Prop :=
    (forall t', trans τ t t' -> srun angs (lf_tau R W t') false s) /\
    (forall l t', l <> τ -> ~ is_rcv l -> ~ angt_label l -> trans l t t' ->
             srun angs (lf_vis R l t') false s) /\
    (forall Z (e : E Z) k, angt e -> trans (ask e) t (Passive e k) ->
                      srun angs (lf_ang R W k) false s) /\
    (forall l t', is_rcv l -> trans l t t' ->
             reaches_ub s \/
             ((exists l' s2, trans l' s s2 /\ L l l') /\
              (forall l' s2, trans l' s s2 -> L l l' -> R t' s2))).

  #[warnings="-register-all"]
  Inductive wsF (R : S E C X -> S F D Y -> Prop)
    (t : S E C X) (s : S F D Y) : Prop :=
  | wsF_step : wsB R (wsF R) t s -> wsF R t s.

  Lemma wsB_mono (R R' W W' : S E C X -> S F D Y -> Prop) :
    (forall t s, R t s -> R' t s) -> (forall t s, W t s -> W' t s) ->
    forall t s, wsB R W t s -> wsB R' W' t s.
  Proof.
    intros HR HW t s (Hτ & Hv & Ha & Hr). split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (Hτ t' TR)].
      intros b s' [u | [[e r] | w]];
        [now left | right; left; auto | right; right; auto].
    - intros l t' NT NR NA TR. eapply srun_mono; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [u | [o | (l' & s2 & T & HL & NAs & r)]];
        [now left | right; now left | right; right; eauto 8].
    - intros Z e k AN TR. eapply srun_mono; [| exact (Ha Z e k AN TR)].
      intros b s' [u | (x & [[e' r] | w])];
        [now left | right; exists x; left; auto | right; exists x; right; auto].
    - intros l t' RCV TR. destruct (Hr l t' RCV TR) as [u | [EX ALL]];
        [now left | right; split; [exact EX | intros; eauto]].
  Qed.

  (* induction on the inductive case, through the runs *)
  Lemma wsF_ind' R (Q : S E C X -> S F D Y -> Prop) :
    (forall t s, wsB R (fun t s => wsF R t s /\ Q t s) t s -> Q t s) ->
    forall t s, wsF R t s -> Q t s.
  Proof.
    intros H. fix IH 3. intros t s [(Hτ & Hv & Ha & Hr)].
    apply H. split; [| split; [| split]].
    - intros t' TR. generalize (Hτ t' TR). generalize false. generalize s.
      fix G 3. intros s0 b A.
      destruct A as [b s0 p | b s0 s1 TR1 A' | b s0 Z e k AN TRa Hk].
      + apply sr_done. destruct p as [u | [r | w]].
        * now left.
        * right. now left.
        * right. right. split; [exact w | exact (IH _ _ w)].
      + eapply sr_tau; [exact TR1 | exact (G _ _ A')].
      + eapply sr_ang; [exact AN | exact TRa |]. intros x. exact (G _ _ (Hk x)).
    - exact Hv.
    - intros Z e k AN TR. generalize (Ha Z e k AN TR). generalize false.
      generalize s.
      fix G 3. intros s0 b A.
      destruct A as [b s0 p | b s0 s1 TR1 A' | b s0 Z' e' k' AN' TRa Hk].
      + apply sr_done. destruct p as [u | (x & [r | w])].
        * now left.
        * right. exists x. now left.
        * right. exists x. right. split; [exact w | exact (IH _ _ w)].
      + eapply sr_tau; [exact TR1 | exact (G _ _ A')].
      + eapply sr_ang; [exact AN' | exact TRa |]. intros x. exact (G _ _ (Hk x)).
    - exact Hr.
  Qed.

  Lemma wsF_mono (R R' : S E C X -> S F D Y -> Prop) :
    (forall t s, R t s -> R' t s) ->
    forall t s, wsF R t s -> wsF R' t s.
  Proof.
    intros HR. apply wsF_ind'. intros t s B. apply wsF_step.
    eapply wsB_mono; [exact HR | | exact B]. now intros ? ? [_ ?].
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
  Proof.
    intros UB. apply wsF_step. split; [| split; [| split]].
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. eapply srun_mono; [| exact UB]. intros b s' u. now left.
    - intros. now left.
  Qed.

  Lemma wsim_ub t s : reaches_ub s -> wsim t s.
  Proof. intros. now apply wsim_fold, wsF_ub. Qed.

(*|
The source may start earlier
----------------------------
|*)
  Lemma lf_tau_up R W t' s : lf_tau R W t' false s -> lf_tau R W t' true s.
  Proof. intros [u | [[abs _] | w]]; [now left | discriminate | right; now right]. Qed.

  Lemma lf_ang_up R W Z (k : Z -> ctree E C X) s :
    lf_ang R W k false s -> lf_ang R W k true s.
  Proof.
    intros [u | (x & [[abs _] | w])];
      [now left | discriminate | right; exists x; now right].
  Qed.

  (* a transition of an answer leaves from a state that waits *)
  Lemma rcv_active_absurd (t : ctree F D Y) l u :
    is_rcv l -> trans l (Active t) u -> False.
  Proof.
    intros RCV TR. destruct l; try contradiction.
    now apply trans_rcv_active_inv in TR.
  Qed.

  Lemma wsF_src_tau R t s s1 : trans τ s s1 -> wsF R t s1 -> wsF R t s.
  Proof.
    intros TR [(Hτ & Hv & Ha & Hr)]. apply wsF_step. split; [| split; [| split]].
    - intros t' T. eapply sr_tau; [exact TR |].
      eapply srun_up; [apply lf_tau_up | exact (Hτ t' T)].
    - intros l t' NT NR NA T. eapply sr_tau; [exact TR |].
      eapply srun_up; [| exact (Hv l t' NT NR NA T)]. auto.
    - intros Z e k AN T. eapply sr_tau; [exact TR |].
      eapply srun_up; [apply lf_ang_up | exact (Ha Z e k AN T)].
    - intros l t' RCV T. destruct (Hr l t' RCV T) as [U | [(l' & s2 & T' & HL) _]].
      + left. eapply sr_tau; [exact TR |]. eapply srun_up; [| exact U]. auto.
      + exfalso. destruct (trans_τ_inv TR) as (u & EQ). rewrite EQ in T'.
        eapply rcv_active_absurd; [eapply L_rcv; eauto | exact T'].
  Qed.

  Lemma wsF_src_ang R t s Z (e : F Z) k :
    angs e -> trans (ask e) s (Passive e k) ->
    (forall x, wsF R t (Active (k x))) -> wsF R t s.
  Proof.
    intros AN TR H. apply wsF_step. split; [| split; [| split]].
    - intros t' T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(Hτ & _)].
      eapply srun_up; [apply lf_tau_up | exact (Hτ t' T)].
    - intros l t' NT NR NA T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & Hv & _)].
      eapply srun_up; [| exact (Hv l t' NT NR NA T)]. auto.
    - intros Z' e' k' AN' T. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & _ & Ha & _)].
      eapply srun_up; [apply lf_ang_up | exact (Ha Z' e' k' AN' T)].
    - intros l t' RCV T. left. eapply sr_ang; [exact AN | exact TR |]. intros x.
      destruct (H x) as [(_ & _ & _ & Hr)].
      destruct (Hr l t' RCV T) as [U | [(l' & s2 & T' & HL) _]].
      + eapply srun_up; [| exact U]. auto.
      + exfalso. eapply rcv_active_absurd; [eapply L_rcv; eauto | exact T'].
  Qed.

  (* the source runs first *)
  Lemma wsF_srun_r R t b s :
    srun angs (fun _ s' => ub_now s' \/ wsF R t s') b s -> wsF R t s.
  Proof.
    induction 1 as [b s [u | w] | b s s1 TR _ IH | b s Z e k AN TR _ IH].
    - apply wsF_ub. apply sr_done. exact u.
    - exact w.
    - eapply wsF_src_tau; eauto.
    - eapply wsF_src_ang; eauto.
  Qed.

  Lemma wsF_taus_r R t s s' : wsF R t s' -> taus s s' -> wsF R t s.
  Proof.
    intros H TS. induction TS as [| a c d TR TS IH]; [exact H |].
    eapply wsF_src_tau; eauto.
  Qed.

(*|
Changing the states
-------------------
|*)

  (* a source with more transitions, and no other answer to receive *)
  Lemma wsF_sub_r_gen R :
    forall t a, wsF R t a ->
    forall s, sub a s ->
         ((exists l u, is_rcv l /\ trans l a u) ->
          forall l u, is_rcv l -> trans l s u -> trans l a u) ->
         wsF R t s.
  Proof.
    apply (@wsF_ind' R (fun t a =>
      forall s, sub a s ->
           ((exists l u, is_rcv l /\ trans l a u) ->
            forall l u, is_rcv l -> trans l s u -> trans l a u) ->
           wsF R t s)).
    intros t a (Hτ & Hv & Ha & Hr) s SUB HR.
    apply wsF_step. split; [| split; [| split]].
    - intros t' T. eapply srun_start; [exact SUB | | | exact (Hτ t' T)].
      + intros [u | [[abs _] | [w q]]].
        * left. eapply ub_now_sub; eauto.
        * discriminate.
        * right. right. exact (q s SUB HR).
      + intros b s0 [u | [r | [w _]]];
          [now left | right; now left | right; now right].
    - intros l t' NT NR NA T.
      eapply srun_start; [exact SUB | | | exact (Hv l t' NT NR NA T)].
      + intros [u | [o | (l' & s2 & T' & HL & NA' & r)]].
        * left. eapply ub_now_sub; eauto.
        * right. now left.
        * right. right. exists l', s2. auto.
      + auto.
    - intros Z e k AN T. eapply srun_start; [exact SUB | | | exact (Ha Z e k AN T)].
      + intros [u | (x & [[abs _] | [w q]])].
        * left. eapply ub_now_sub; eauto.
        * discriminate.
        * right. exists x. right. exact (q s SUB HR).
      + intros b s0 [u | (x & [r | [w _]])];
          [now left | right; exists x; now left | right; exists x; now right].
    - intros l t' RCV T. destruct (Hr l t' RCV T) as [U | [(l' & s2 & T' & HL) ALL]].
      + left. eapply reaches_ub_sub; eauto.
      + right. assert (RCV' : is_rcv l') by (eapply L_rcv; eauto). split.
        * exists l', s2. auto.
        * intros l'' s3 T'' HL'. apply (ALL l'' s3); [| exact HL'].
          apply HR; [eauto | eapply L_rcv; eauto | exact T''].
  Qed.

  (* the source, up to [Seq] *)
  Lemma wsF_Seq_r R t s s0 : wsF R t s -> Seq s s0 -> wsF R t s0.
  Proof.
    intros H EQ. eapply wsF_sub_r_gen; [exact H | now apply sub_Seq |].
    intros _ l u _ TR. now rewrite EQ.
  Qed.

  (* a source with more transitions *)
  Lemma wsF_sub_r R (s' : ctree F D Y) t s :
    wsF R t (Active s') -> sub (Active s') s -> wsF R t s.
  Proof.
    intros H SUB. eapply wsF_sub_r_gen; [exact H | exact SUB |].
    intros (l & u & RCV & TR). exfalso. eapply rcv_active_absurd; eauto.
  Qed.

  (* a target with fewer transitions *)
  Lemma wsF_sub_l R t t' r : sub t' t -> wsF R t r -> wsF R t' r.
  Proof.
    intros SUB [(Hτ & Hv & Ha & Hr)]. apply wsF_step. split; [| split; [| split]].
    - intros u T. exact (Hτ u (SUB _ _ T)).
    - intros l u NT NR NA T. exact (Hv l u NT NR NA (SUB _ _ T)).
    - intros Z e k AN T. exact (Ha Z e k AN (SUB _ _ T)).
    - intros l u RCV T. exact (Hr l u RCV (SUB _ _ T)).
  Qed.

  (* the target, up to [Seq] *)
  Lemma wsF_Seq_l R t t' r : Seq t t' -> wsF R t r -> wsF R t' r.
  Proof. intros EQ. apply wsF_sub_l, sub_Seq. now symmetry. Qed.

  Lemma wsim_Seq_r t s s0 : Seq s s0 -> wsim t s -> wsim t s0.
  Proof.
    intros EQ SIM. apply wsim_fold. eapply wsF_Seq_r; [| exact EQ].
    now apply wsim_unfold.
  Qed.

  Lemma wsim_taus_r t s s' : wsim t s' -> taus s s' -> wsim t s.
  Proof.
    intros SIM TS. apply wsim_fold. eapply wsF_taus_r; [| exact TS].
    now apply wsim_unfold.
  Qed.

  (* a target that can only run out of memory: after finitely many silent
     steps, every visible step is an event of [oom], and not angelic *)
  Inductive ooms (t : S E C X) : Prop :=
  | ooms_step :
      (forall t', trans τ t t' -> ooms t') ->
      (forall l t', l <> τ -> trans l t t' -> oom_label l /\ ~ angt_label l) ->
      ooms t.

  Lemma wsF_ooms R t s : ooms t -> wsF R t s.
  Proof.
    induction 1 as [t Hτ IH Hv]. apply wsF_step. split; [| split; [| split]].
    - intros t' TR. apply sr_done. right. right. now apply IH.
    - intros l t' NT NR NA TR. apply sr_done. right. left. now apply (Hv l t').
    - intros Z e k AN TR.
      destruct (Hv (ask e) _ ltac:(discriminate) TR) as [_ NA]. now elim NA.
    - intros l t' RCV TR. exfalso.
      assert (NT : l <> τ) by (intros ->; exact RCV).
      destruct (Hv _ _ NT TR) as [O _]. destruct l; contradiction.
  Qed.

  Lemma ooms_Seq t t' : Seq t t' -> ooms t -> ooms t'.
  Proof.
    intros EQ H. revert t' EQ. induction H as [t Hτ IH Hv]. intros t' EQ.
    apply ooms_step.
    - intros u TR. rewrite <- EQ in TR. now apply (IH u TR).
    - intros l u NT TR. rewrite <- EQ in TR. eauto.
  Qed.

  (* a target with no transition refines everything *)
  Lemma wsim_is_stuck t s : is_stuck t -> wsim t s.
  Proof.
    intros ST. apply wsim_fold, wsF_step.
    split; [| split; [| split]]; intros; exfalso; eapply ST; eauto.
  Qed.

(*|
Without angelic events
----------------------

The simulation is then sound for the reference definition, and contains
strong simulation.
|*)
  Section NoAngels.
    Hypothesis NAt : forall Z (e : E Z), ~ angt e.
    Hypothesis NAs : forall Z (e : F Z), ~ angs e.

    Lemma reaches_ub_path s : reaches_ub s -> reaches_ubp s.
    Proof.
      intros UB. apply (srun_taus_inv NAs) in UB
        as (b' & s' & TS & (l & s2 & TR & U) & _).
      exists s', l, s2. auto.
    Qed.

    (* a silent step of the target *)
    Lemma wsim_tau t t' s :
      wsim t s -> trans τ t t' ->
      reaches_ubp s \/ exists s', taus s s' /\ wsim t' s'.
    Proof.
      intros SIM TR. apply wsim_unfold in SIM. destruct SIM as [(Hτ & _)].
      destruct (srun_taus_inv NAs (Hτ t' TR))
        as (b' & s' & TS & [(l & s2 & T & U) | [[_ r] | w]] & _).
      - left. exists s', l, s2. auto.
      - right. eauto.
      - right. exists s'. split; [exact TS | now apply wsim_fold].
    Qed.

    Lemma wsim_taus t t' s :
      taus t t' -> wsim t s ->
      reaches_ubp s \/ exists s', taus s s' /\ wsim t' s'.
    Proof.
      intros TS. revert s. induction TS as [t0 | t0 t1 t2 TR TS IH]; intros u SIM.
      - right. exists u. split; [constructor | exact SIM].
      - destruct (wsim_tau SIM TR) as [UB | (u1 & TS1 & SIM1)]; [now left |].
        destruct (IH _ SIM1) as [UB | (u' & TS' & SIM')].
        + left. eapply reaches_ubp_taus; eauto.
        + right. exists u'. split; [eapply taus_trans; eauto | exact SIM'].
    Qed.

    (* a visible step of the target *)
    Lemma wsim_vis t t' s l :
      wsim t s -> l <> τ -> trans l t t' ->
      reaches_ubp s \/ oom_label l \/
      exists l' s1 s2, taus s s1 /\ trans l' s1 s2 /\ L l l' /\ wsim t' s2.
    Proof.
      intros SIM NT TR. apply wsim_unfold in SIM. destruct SIM as [(_ & Hv & _ & Hr)].
      assert (VIS : ~ is_rcv l -> ~ angt_label l ->
                    reaches_ubp s \/ oom_label l \/
                    exists l' s1 s2, taus s s1 /\ trans l' s1 s2 /\ L l l' /\ wsim t' s2).
      { intros NR NA.
        destruct (srun_taus_inv NAs (Hv l t' NT NR NA TR))
          as (b' & s' & TS & [(l0 & s2 & T & U) | [o | (l' & s2 & T & HL & _ & r)]] & _).
        - left. exists s', l0, s2. auto.
        - right. now left.
        - right. right. exists l', s', s2. auto. }
      destruct l as [| Z e | Z e x | x].
      - now elim NT.
      - apply VIS; [auto | apply NAt].
      - destruct (Hr (rcv e x) _ I TR) as [UB | [(l' & s2 & TR' & HL) ALL]].
        + left. now apply reaches_ub_path.
        + right. right. exists l', s, s2. repeat split; auto. exact (ALL _ _ TR' HL).
      - apply VIS; auto.
    Qed.

    (* the target may be further on *)
    Lemma wsim_taus_l t t' s :
      wsim t s -> taus t t' -> reaches_ubp s \/ wsim t' s.
    Proof.
      intros SIM TT. destruct (wsim_taus TT SIM) as [UB | (s' & TS & SIM')].
      - now left.
      - right. eapply wsim_taus_r; eauto.
    Qed.

    (* a target that diverges silently makes the source move *)
    Lemma wsF_div :
      forall t s, wsF wsim t s -> has_obs ODiv t ->
             reaches_ubp s \/
             exists t' s', has_obs ODiv t' /\ tausp s s' /\ wsim t' s'.
    Proof.
      apply (@wsF_ind' wsim (fun t s => has_obs ODiv t ->
             reaches_ubp s \/
             exists t' s', has_obs ODiv t' /\ tausp s s' /\ wsim t' s')).
      intros t s (Hτ & _) HO.
      apply (gfp_pfp hobs) in HO. destruct HO as (t' & TR & HO').
      destruct (srun_taus_inv NAs (Hτ t' TR))
        as (b' & s' & TS & [(l & s2 & T & U) | [[-> r] | [w q]]] & H).
      - left. exists s', l, s2. auto.
      - right. exists t', s'. destruct H as [[_ abs] | [_ TP]]; [discriminate |].
        auto.
      - destruct H as [[-> _] | [_ TP]]; [exact (q HO') |].
        right. exists t', s'. split; [exact HO' | split; [exact TP |]].
        now apply wsim_fold.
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
        { left. eapply reaches_ubp_taus; eauto. }
        destruct (wsim_vis SIM1 NT TR)
          as [UB | [OOM | (l' & s2 & s3 & TS2 & TR' & HL & SIM2)]].
        + left. eapply reaches_ubp_taus; [| exact UB].
          eapply taus_trans; eauto.
        + right. now left.
        + right. right. exists l', s2, s3. repeat split; auto.
          * eapply taus_trans; [exact TS |]. eapply taus_trans; eauto.
          * apply CIH. exists t2, s3. auto.
    Qed.

    (* strong simulation is a special case *)
    Lemma ssim_wsim
      (L_fun : forall l l1 l2, is_rcv l -> L l l1 -> L l l2 -> l1 = l2) t s :
      ssim L t s -> wsim t s.
    Proof.
      revert t s. unfold wsim. coinduction R CIH. intros t s SIM.
      apply (gfp_pfp (ss L)) in SIM. cbn in SIM. cbn. apply wsF_step.
      split; [| split; [| split]].
      - intros t' TR.
        destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
        apply L_tau_l in HL. subst.
        eapply sr_tau; [exact TR' |]. apply sr_done. right. left.
        split; [reflexivity | now apply CIH].
      - intros l t' NT NR NA TR.
        destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
        apply sr_done. right. right. exists l', s'.
        split; [exact TR' | split; [exact HL | split; [| now apply CIH]]].
        destruct l'; cbn; auto.
      - intros Z e k AN TR. now apply NAt in AN.
      - intros l t' RCV TR. right.
        destruct (SIM _ _ TR) as (l' & s' & TR' & SIM' & HL).
        split; [eauto |].
        intros l'' s2 TR'' HL'. assert (l'' = l') by eauto. subst.
        assert (EQ : Seq s' s2) by (eapply trans_rcv_det; eauto using L_rcv).
        apply CIH. now rewrite <- EQ.
    Qed.

  End NoAngels.

(*|
Checks on the definitions
-------------------------

A target with no transition refines everything ([wsim_is_stuck]), and so
does any target once the source reaches [ub] ([wsim_ub]).  The reference
definition is not vacuous: a value does not refine a source with no
behaviour, and a target that runs forever silently does not refine a
source that returns.
|*)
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
A strong simulation, then a weak one
------------------------------------

A tree that is strongly simulated by the target, with the same labels,
refines what the target refines.  Nothing is asked of the angelic
events: the tree asks one where the target does, and takes the answer
the target takes.  The use is a target whose choices have been resolved,
by a scheduler for instance: the resolved tree is strongly simulated by
the unresolved one.
|*)
Section SsimLeft.
  Context {E F C0 C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Let Rc (t : S E C0 X) (s : S F D Y) : Prop :=
        exists u : S E C X, ssim Leq t u /\ wsim L oom ub angt angs u s.

  Lemma ssim_wsF (u : S E C X) (s : S F D Y) :
    wsF L oom ub angt angs (wsim L oom ub angt angs) u s ->
    forall t : S E C0 X, ssim Leq t u -> wsF L oom ub angt angs Rc t s.
  Proof.
    revert u s.
    apply (@wsF_ind' _ _ _ _ _ _ L oom ub angt angs (wsim L oom ub angt angs)
             (fun u s => forall t : S E C0 X, ssim Leq t u ->
                                         wsF L oom ub angt angs Rc t s)).
    intros u s (Hτ & Hv & Ha & Hr) t SIM.
    apply (gfp_pfp (ss Leq)) in SIM. cbn in SIM.
    apply wsF_step. split; [| split; [| split]].
    - intros t' TR. destruct (SIM _ _ TR) as (l' & u' & TR' & SIM' & HL).
      apply Leq_eq in HL. subst l'.
      eapply srun_mono; [| exact (Hτ u' TR')].
      intros b s' [U | [[e r] | [w q]]].
      + now left.
      + right. left. split; [exact e | exists u'; auto].
      + right. right. exact (q _ SIM').
    - intros l t' NT NR NA TR. destruct (SIM _ _ TR) as (l' & u' & TR' & SIM' & HL).
      apply Leq_eq in HL. subst l'.
      eapply srun_mono; [| exact (Hv l u' NT NR NA TR')].
      intros b s1 [U | [o | (l' & s2 & T & HL & NAs & r)]];
        [now left | right; now left | right; right].
      exists l', s2. split; [exact T | split; [exact HL | split; [exact NAs |]]].
      exists u'. auto.
    - intros Z e k AN TR. destruct (SIM _ _ TR) as (l' & u' & TR' & SIM' & HL).
      apply Leq_eq in HL. subst l'.
      destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
      assert (K : forall x, ssim Leq (Active (k x)) (Active (g x) : S E C X)).
      { intros x. apply (gfp_pfp (ss Leq)) in SIM'. cbn in SIM'.
        destruct (SIM' (rcv e x) (Active (k x))) as (l' & v & TRv & SIMv & HL);
          [apply trans_rcv |].
        apply Leq_eq in HL. subst l'. rewrite EQ in TRv.
        apply trans_passive_inv' in TRv as (y & SEQ & EQl).
        apply rcv_inv in EQl as [_ <-].
        now rewrite SEQ in SIMv. }
      eapply srun_mono; [| exact (Ha Z e g AN TR')].
      intros b s' [U | (x & [[e' r] | [w q]])].
      + now left.
      + right. exists x. left. split; [exact e' | exists (Active (g x)); auto].
      + right. exists x. right. exact (q _ (K x)).
    - intros l t' RCV TR. destruct (SIM _ _ TR) as (l' & u' & TR' & SIM' & HL).
      apply Leq_eq in HL. subst l'.
      destruct (Hr l u' RCV TR') as [U | [EX ALL]]; [now left | right].
      split; [exact EX |].
      intros l' s2 T HL. exists u'. split; [exact SIM' | exact (ALL _ _ T HL)].
  Qed.

  Theorem ssim_wsim_trans (t : S E C0 X) (u : S E C X) (s : S F D Y) :
    ssim Leq t u -> wsim L oom ub angt angs u s -> wsim L oom ub angt angs t s.
  Proof.
    intros H12 H23. assert (HR : Rc t s) by (exists u; auto).
    clear u H12 H23. revert t s HR. unfold wsim at 1. coinduction R CIH.
    intros t s (u & H12 & H23). cbn.
    eapply wsF_mono; [| eapply ssim_wsF; [apply wsim_unfold; exact H23 | exact H12]].
    intros ? ? ?. now apply CIH.
  Qed.

End SsimLeft.

(*|
The cut of the source is an empty angel
---------------------------------------

An event of [ub] that has no answer may be read as an angelic event of
the source instead: "for every answer" is then nothing to prove.  For
trees the two readings give the same simulation ([wsim_cut_ang]).  So
the cut is not a separate notion; it is kept because the reference
definition is stated with it.

For a target that waits for an answer the readings differ, in a case of
no use: by the cut it refines a source that reaches [ub], though no
tree gets there.
|*)
Definition no_event {F : Type -> Type} : forall Z, F Z -> Prop := fun _ _ => False.

Section UbAngel.
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Hypothesis ub_empty : forall Z (e : F Z), ub e -> Z -> False.
  Hypothesis ub_dec : forall Z (e : F Z), ub e \/ ~ ub e.

  Definition ang_ub : forall Z, F Z -> Prop := fun Z e => angs e \/ ub e.

  Let wsimC : S E C X -> S F D Y -> Prop := wsim L oom ub angt angs.
  Let wsimA : S E C X -> S F D Y -> Prop := wsim L oom no_event angt ang_ub.
  Let wsFC := wsF (C := C) (D := D) L oom ub angt angs.
  Let wsFA := wsF (C := C) (D := D) L oom no_event angt ang_ub.

  Lemma ub_label_dec (l : @label F Y) : ub_label ub l \/ ~ ub_label ub l.
  Proof. destruct l; cbn; auto. Qed.

  (* runs: a state that can ask an event of [ub] ends the run by the angel *)
  Lemma srun_cut_ang (P Q : bool -> S F D Y -> Prop) :
    (forall b s, P b s -> ub_now ub s \/ Q b s) ->
    forall b s, srun angs P b s -> srun ang_ub Q b s.
  Proof.
    intros HPQ b s A. induction A as [b s p | ? ? ? TR _ IH | ? ? ? ? ? AN TR _ IH].
    - destruct (HPQ _ _ p) as [(l & s2 & TR & U) | q]; [| now apply sr_done].
      destruct l; cbn in U; try contradiction.
      destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
      eapply sr_ang; [right; exact U | exact TR |].
      intros x. destruct (ub_empty U x).
    - eapply sr_tau; eauto.
    - eapply sr_ang; [left; exact AN | exact TR | exact IH].
  Qed.

  Lemma srun_ang_cut (P : bool -> S F D Y -> Prop) b s :
    srun ang_ub P b s -> srun angs (fun b s' => ub_now ub s' \/ P b s') b s.
  Proof.
    intros A. induction A as [b s p | ? ? ? TR _ IH | ? ? ? ? ? AN TR _ IH].
    - apply sr_done. now right.
    - eapply sr_tau; eauto.
    - destruct AN as [AN | U].
      + eapply sr_ang; eauto.
      + apply sr_done. left. exists (ask e), (Passive e k). split; [exact TR | exact U].
  Qed.

  (* a state that does not wait for an answer *)
  Definition actv (t : S E C X) : Prop := exists u, Seq t (Active u).

  Let Inv (t : S E C X) (s : S F D Y) : Prop :=
        wsimC t s /\ (actv t \/ ~ reaches_ub ub angs s).

  Lemma cut_ang_wsF (R : S E C X -> S F D Y -> Prop) :
    (forall t s, Inv t s -> R t s) ->
    forall t s, wsFC wsimC t s ->
           (actv t \/ ~ reaches_ub ub angs s) -> wsFA R t s.
  Proof.
    intros HR.
    apply (@wsF_ind' _ _ _ _ _ _ L oom ub angt angs wsimC
             (fun t s => (actv t \/ ~ reaches_ub ub angs s) -> wsFA R t s)).
    intros t s (Hτ & Hv & Ha & Hr) SIDE.
    apply wsF_step. split; [| split; [| split]].
    - intros t' TR.
      assert (AC : actv t') by exact (trans_τ_inv TR).
      eapply srun_cut_ang; [| exact (Hτ t' TR)].
      intros b s' [U | [[e r] | [w q]]].
      + now left.
      + right. right. left. split; [exact e |]. apply HR. split; auto.
      + right. right. right. apply q. now left.
    - intros l t' NT NR NA TR.
      eapply srun_cut_ang; [| exact (Hv l t' NT NR NA TR)].
      intros b s1 [U | [o | (l' & s2 & T & HL & NAs & r)]].
      + now left.
      + right. right. now left.
      + destruct (ub_label_dec l') as [U | NU].
        { left. exists l', s2. auto. }
        right. right. right. exists l', s2.
        split; [exact T | split; [exact HL | split]].
        * destruct l'; cbn in *; auto. intros [a | u]; auto.
        * apply HR. split; [exact r |].
          destruct l as [| Z e | Z e v | v].
          -- now contradiction NT.
          -- right. inversion HL; subst.
             destruct (trans_ask_inv T) as (g & EQ).
             intros U. apply (reaches_ub_Seq EQ) in U.
             exact (reaches_ub_passive U).
          -- contradiction NR. exact I.
          -- left. exists Stuck. exact (trans_val_inv' TR).
    - intros Z e k AN TR.
      eapply srun_cut_ang; [| exact (Ha Z e k AN TR)].
      intros b s' [U | (x & [[e' r] | [w q]])].
      + now left.
      + right. right. exists x. left. split; [exact e' |]. apply HR.
        split; [exact r |]. left. exists (k x). reflexivity.
      + right. right. exists x. right. apply q. left. exists (k x). reflexivity.
    - intros l t' RCV TR. right.
      assert (NU : ~ reaches_ub ub angs s).
      { destruct SIDE as [(u & EQ) | NU]; [| exact NU].
        exfalso. rewrite EQ in TR. eapply rcv_active_absurd; eauto. }
      destruct (Hr l t' RCV TR) as [U | [EX ALL]]; [contradiction |].
      split; [exact EX |].
      intros l' s2 T HL. apply HR. split; [exact (ALL _ _ T HL) |].
      left. destruct l; try contradiction.
      destruct (trans_rcv_inv TR) as (g & _ & EQ). now exists (g v).
  Qed.

  Lemma ang_cut_wsF (R : S E C X -> S F D Y -> Prop) :
    (forall t s, wsimA t s -> R t s) ->
    forall t s, wsFA wsimA t s -> wsFC R t s.
  Proof.
    intros HR.
    apply (@wsF_ind' _ _ _ _ _ _ L oom no_event angt ang_ub wsimA
             (fun t s => wsFC R t s)).
    intros t s (Hτ & Hv & Ha & Hr).
    apply wsF_step. split; [| split; [| split]].
    - intros t' TR. eapply srun_mono; [| exact (srun_ang_cut (Hτ t' TR))].
      intros b s' [U | [(? & ? & _ & U) | [[e r] | [w q]]]].
      + now left.
      + destruct x; contradiction.
      + right. left. auto.
      + right. right. exact q.
    - intros l t' NT NR NA TR.
      eapply srun_mono; [| exact (srun_ang_cut (Hv l t' NT NR NA TR))].
      intros b s1 [U | [(? & ? & _ & U) | [o | (l' & s2 & T & HL & NAs & r)]]].
      + now left.
      + destruct x; contradiction.
      + right. now left.
      + right. right. exists l', s2.
        split; [exact T | split; [exact HL | split; [| auto]]].
        intros a. apply NAs. destruct l'; cbn in *; auto. now left.
    - intros Z e k AN TR. eapply srun_mono; [| exact (srun_ang_cut (Ha Z e k AN TR))].
      intros b s' [U | [(? & ? & _ & U) | (x & [[e' r] | [w q]])]].
      + now left.
      + destruct x; contradiction.
      + right. exists x. left. auto.
      + right. exists x. right. exact q.
    - intros l t' RCV TR. destruct (Hr l t' RCV TR) as [U | [EX ALL]].
      + left. eapply srun_mono; [| exact (srun_ang_cut U)].
        intros b s' [U' | (? & ? & _ & U')]; [exact U' | destruct x; contradiction].
      + right. split; [exact EX |]. intros l' s2 T HL. apply HR. exact (ALL _ _ T HL).
  Qed.

  Theorem wsim_cut_ang (t : ctree E C X) (s : S F D Y) :
    wsim L oom ub angt angs (Active t) s <->
    wsim L oom no_event angt ang_ub (Active t) s.
  Proof.
    split.
    - intros H. assert (I : Inv (Active t) s).
      { split; [exact H |]. left. exists t. reflexivity. }
      clear H. generalize dependent s. generalize (Active t). clear t.
      unfold wsim at 1. coinduction R CIH. intros t s (H & SIDE). cbn.
      eapply cut_ang_wsF; [| apply wsim_unfold; exact H | exact SIDE].
      intros ? ? ?. now apply CIH.
    - generalize (Active t). clear t. revert s. intros s t. revert t s.
      unfold wsim at 2. coinduction R CIH. intros t s H. cbn.
      eapply ang_cut_wsF; [| apply wsim_unfold; exact H].
      intros ? ? ?. now apply CIH.
  Qed.

End UbAngel.

(*|
Preorder
--------

For one signature of events, one type of values and one set of angelic
events.  The cuts must agree with the label relation: it reflects [oom]
and preserves [ub], and no event is both.  (An event that is both would
let [t] refine [s] because [s] reaches it, and [s] refine [r] because
[s] asks it, with [t] and [r] unrelated.)  An event of [ub] is not
angelic.  [Leq] satisfies this for any cuts that are disjoint.
|*)
Section Preorder.
  Context {E : Type -> Type} {X : Type}.
  Variable L : lrel E E X X.
  Variable oom ub ang : forall Z, E Z -> Prop.

  Abbreviation wsim' := (wsim L oom ub ang ang).
  Abbreviation wsF' := (wsF L oom ub ang ang).

  (* an answer is related to at most one answer *)
  Hypothesis L_fun : forall l l1 l2, is_rcv l -> L l l1 -> L l l2 -> l1 = l2.

  Lemma wsim_Seq {C} {LR : Reflexive L} (t s : S E C X) : Seq t s -> wsim' t s.
  Proof.
    revert t s. unfold wsim. coinduction R CIH. intros t s EQ. cbn.
    apply wsF_step. split; [| split; [| split]].
    - intros t' TR. rewrite EQ in TR. eapply sr_tau; [exact TR |].
      apply sr_done. right. left. split; [reflexivity | now apply CIH].
    - intros l t' NT NR NA TR. rewrite EQ in TR. apply sr_done. right. right.
      exists l, t'.
      split; [exact TR | split; [reflexivity | split; [exact NA | now apply CIH]]].
    - intros Z e k AN TR. rewrite EQ in TR. eapply sr_ang; [exact AN | exact TR |].
      intros x. apply sr_done. right. exists x. left.
      split; [reflexivity | now apply CIH].
    - intros l t' RCV TR. right. rewrite EQ in TR. split; [eauto |].
      intros l' s2 TR' HL. assert (l' = l) by (symmetry; eauto). subst.
      apply CIH. eapply trans_rcv_det; eauto.
  Qed.

  Lemma wsim_refl {C} {LR : Reflexive L} (t : S E C X) : wsim' t t.
  Proof. now apply wsim_Seq. Qed.

  Hypothesis L_oom : forall l l', L l l' -> oom_label oom l' -> oom_label oom l.
  Hypothesis L_ub : forall l l', L l l' -> ub_label ub l -> ub_label ub l'.
  Hypothesis ub_not_oom : forall l, ub_label (Y := X) ub l -> ~ oom_label oom l.
  Hypothesis ub_not_ang : forall l, ub_label (Y := X) ub l -> ~ angt_label ang l.

  Lemma L_rcv_r (l l' : @label E X) : L l l' -> is_rcv l' -> is_rcv l.
  Proof. intros HL RCV. destruct l'; try contradiction. now inversion HL. Qed.

  (* a run of the middle state, followed by the source *)
  Lemma push_gen {C D} (P : bool -> S E C X -> Prop) :
    forall bs s, srun ang P bs s ->
    forall b (r : S E D X), wsim' s r ->
    srun ang (fun _ r' => ub_now ub r' \/ exists bs' s', P bs' s' /\ wsim' s' r') b r.
  Proof.
    induction 1 as [bs s p | bs s s1 TR _ IH | bs s Z e k AN TR _ IH];
      intros b r SIM.
    - apply sr_done. right. eauto.
    - apply wsim_unfold in SIM. destruct SIM as [(Hτ & _)].
      eapply srun_bind;
        [eapply srun_any; [| exact (Hτ s1 TR)]; intros ?; apply lf_tau_up |].
      intros b' r' [u | [[_ w] | w]].
      + apply sr_done. now left.
      + now apply IH.
      + now apply IH, wsim_fold.
    - apply wsim_unfold in SIM. destruct SIM as [(_ & _ & Ha & _)].
      eapply srun_bind;
        [eapply srun_any; [| exact (Ha Z e k AN TR)]; intros ?; apply lf_ang_up |].
      intros b' r' [u | (x & [[_ w] | w])].
      + apply sr_done. now left.
      + now apply (IH x).
      + apply (IH x). now apply wsim_fold.
  Qed.

  (* [ub] goes up the simulation *)
  Lemma ub_now_wsim {C D} (s : S E C X) (r : S E D X) :
    wsim' s r -> ub_now ub s -> reaches_ub ub ang r.
  Proof.
    intros SIM (l & s2 & TR & UB).
    destruct l as [| Z e | |]; try contradiction.
    apply wsim_unfold in SIM. destruct SIM as [(_ & Hv & _)].
    eapply srun_mono;
      [| exact (Hv (ask e) s2 ltac:(discriminate) (fun F : False => F)
                  (ub_not_ang (ask e) UB) TR)].
    intros b r' [u | [o | (l' & r2 & T & HL & _ & _)]].
    - exact u.
    - now apply (ub_not_oom (ask e) UB) in o.
    - exists l', r2. split; [exact T | exact (L_ub HL UB)].
  Qed.

  Lemma reaches_ub_wsim {C D} (s : S E C X) (r : S E D X) :
    wsim' s r -> reaches_ub ub ang s -> reaches_ub ub ang r.
  Proof.
    intros SIM UB. eapply srun_bind; [exact (push_gen UB false SIM) |].
    intros b' r' [u | (bs' & s' & u & SIM')]; [apply sr_done; exact u |].
    eapply srun_any; [auto | exact (ub_now_wsim SIM' u)].
  Qed.

  Section Trans.
    Context {C1 C2 C3 : Type -> Type} {LT : Transitive L}.

    Let Rc (t : S E C1 X) (r : S E C3 X) : Prop :=
          exists s : S E C2 X, wsim' t s /\ wsim' s r.

    (* what is proved by induction on the simulation of [s] by [r]: the
       composition, and that [r] follows the runs of [s] *)
    Let outp (s : S E C2 X) (r : S E C3 X) : Prop :=
          forall t : S E C1 X, wsF' wsim' t s -> wsF' Rc t r.

    (* where [r] is when a run of [s] ends in [s']: [r] has moved, or
       neither has, or only [s] has and the induction applies to [s'] *)
    Let pleaf (P : bool -> S E C2 X -> Prop) (bs : bool) (s : S E C2 X)
      (r : S E C3 X) : bool -> S E C3 X -> Prop :=
          fun br r' =>
            ub_now ub r' \/
            exists bs' s', P bs' s' /\ wsim' s' r' /\
                      (br = true \/ (bs' = bs /\ s' = s /\ r' = r) \/
                       (bs' = true /\ outp s' r')).

    Let pushp (s : S E C2 X) (r : S E C3 X) : Prop :=
          forall (P : bool -> S E C2 X -> Prop) bs,
            srun ang P bs s -> srun ang (pleaf P bs s r) false r.

    Lemma pleaf_up P bs s r r' : pleaf P bs s r false r' -> pleaf P bs s r true r'.
    Proof.
      intros [u | (bs' & s' & p & w & _)]; [now left | right].
      exists bs', s'. auto.
    Qed.

    Lemma push_step s r :
      wsB L oom ub ang ang wsim'
        (fun s r => wsF' wsim' s r /\ (outp s r /\ pushp s r)) s r ->
      wsim' s r -> pushp s r.
    Proof.
      intros (Gτ & _ & Ga & _) SIM P bs A.
      assert (CONT : forall s1, srun ang P true s1 ->
                forall br r',
                  (br = true /\ wsim' s1 r') \/
                  (wsF' wsim' s1 r' /\ (outp s1 r' /\ pushp s1 r')) ->
                  srun ang (pleaf P bs s r) br r').
      { intros s1 A1 br r' [[-> w] | (w & o & pp)].
        - eapply srun_mono; [| apply srun_true; exact (push_gen A1 true w)].
          intros b0 r0 [-> [u | (bs' & s' & p & w')]]; [now left | right].
          exists bs', s'. auto.
        - eapply srun_mono;
            [| eapply srun_any; [| exact (pp P true A1)]; intros ?; apply pleaf_up].
          intros b0 r0 [u | (bs' & s' & p & w' & [e | [(e1 & e2 & e3) | (e1 & o')]])];
            [now left | right; exists bs', s' ..].
          + auto.
          + subst. split; [exact p | split; [exact w' |]]. right. right. auto.
          + split; [exact p | split; [exact w' |]]. right. right. auto. }
      destruct A as [bs s p | bs s s1 TR A1 | bs s Z e k AN TR Hk].
      - apply sr_done. right. exists bs, s.
        split; [exact p | split; [exact SIM |]]. right. left. auto.
      - eapply srun_bind; [exact (Gτ s1 TR) |].
        intros br r' [u | [[e w] | w]].
        + apply sr_done. now left.
        + apply (CONT _ A1); auto.
        + apply (CONT _ A1); auto.
      - eapply srun_bind; [exact (Ga Z e k AN TR) |].
        intros br r' [u | (x & [[e' w] | w])].
        + apply sr_done. now left.
        + apply (CONT _ (Hk x)); auto.
        + apply (CONT _ (Hk x)); auto.
    Qed.

    Lemma trans_core :
      forall (s : S E C2 X) (r : S E C3 X), wsF' wsim' s r -> outp s r /\ pushp s r.
    Proof.
      apply (@wsF_ind' _ _ _ _ _ _ L oom ub ang ang wsim'
               (fun s r => outp s r /\ pushp s r)).
      intros s r B.
      assert (SIM : wsim' s r).
      { apply wsim_fold, wsF_step. eapply wsB_mono; [| | exact B]; [auto |].
        now intros ? ? [? _]. }
      assert (PP : pushp s r) by (eapply push_step; eauto).
      split; [| exact PP].
      destruct B as (_ & _ & _ & Gr).
      enough (H : forall (t : S E C1 X) a, wsF' wsim' t a -> a = s -> wsF' Rc t r)
        by (intros t D12; exact (H t s D12 eq_refl)).
      apply (@wsF_ind' _ _ _ _ _ _ L oom ub ang ang wsim'
               (fun (t : S E C1 X) a => a = s -> wsF' Rc t r)).
      intros t a (Hτ & Hv & Ha & Hr) ->.
      apply wsF_step. split; [| split; [| split]].
      - intros t' TR. eapply srun_bind; [exact (PP _ _ (Hτ t' TR)) |].
        intros br r' [u | (bs' & s' & p & w & opt)]; [apply sr_done; now left |].
        destruct p as [u | [[e1 w1] | [w1 q]]].
        + eapply srun_any; [apply lf_tau_up |].
          eapply srun_mono; [| exact (ub_now_wsim w u)]. intros ? ? u'. now left.
        + apply sr_done. destruct opt as [-> | [(e2 & _) | (_ & o)]].
          * right. left. split; [reflexivity | exists s'; auto].
          * subst. discriminate.
          * right. right. apply o. now apply wsim_unfold.
        + apply sr_done. destruct opt as [-> | [(_ & -> & ->) | (_ & o)]].
          * right. left. split; [reflexivity |]. exists s'.
            split; [now apply wsim_fold | exact w].
          * right. right. exact (q eq_refl).
          * right. right. exact (o _ w1).
      - intros l t' NT NR NA TR.
        eapply srun_bind; [exact (PP _ _ (Hv l t' NT NR NA TR)) |].
        intros br r' [u | (bs' & s' & p & w & _)]; [apply sr_done; now left |].
        destruct p as [u | [o | (l' & s2 & T & HL & NA' & w1)]].
        + eapply srun_any; [auto |].
          eapply srun_mono; [| exact (ub_now_wsim w u)]. intros ? ? u'. now left.
        + apply sr_done. right. now left.
        + apply wsim_unfold in w. destruct w as [(_ & Gv & _)].
          eapply srun_any; [auto |].
          eapply srun_mono;
            [| exact (Gv l' s2 (L_not_tau HL NT)
                        (fun R' => NR (L_rcv_r HL R')) NA' T)].
          intros b0 r0 [u | [o | (l'' & r2 & T' & HL' & NA'' & w2)]].
          * now left.
          * right. left. eauto.
          * right. right. exists l'', r2.
            split; [exact T' | split; [etransitivity; eauto | split; [exact NA'' |]]].
            exists s2. auto.
      - intros Z e k AN TR. eapply srun_bind; [exact (PP _ _ (Ha Z e k AN TR)) |].
        intros br r' [u | (bs' & s' & p & w & opt)]; [apply sr_done; now left |].
        destruct p as [u | (x & [[e1 w1] | [w1 q]])].
        + eapply srun_any; [apply lf_ang_up |].
          eapply srun_mono; [| exact (ub_now_wsim w u)]. intros ? ? u'. now left.
        + apply sr_done. right. exists x.
          destruct opt as [-> | [(e2 & _) | (_ & o)]].
          * left. split; [reflexivity | exists s'; auto].
          * subst. discriminate.
          * right. apply o. now apply wsim_unfold.
        + apply sr_done. right. exists x.
          destruct opt as [-> | [(_ & -> & ->) | (_ & o)]].
          * left. split; [reflexivity |]. exists s'.
            split; [now apply wsim_fold | exact w].
          * right. exact (q eq_refl).
          * right. exact (o _ w1).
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
      eapply wsF_mono;
        [| eapply (proj1 (trans_core (wsim_unfold H23))); apply wsim_unfold; eassumption].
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
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.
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

  Lemma srun_bindS {B Z Z'} (P : bool -> S F B Z -> Prop)
    (g : Z -> ctree F B Z') b s :
    srun angs P b s ->
    srun angs (fun b r => exists s', P b s' /\ r = bindS s' g) b (bindS s g).
  Proof.
    induction 1 as [b s p | b s s1 TR _ IH | b s Z0 e kk AN TR _ IH].
    - apply sr_done. eauto.
    - eapply sr_tau; [eapply trans_bindS_l; [constructor | exact TR] | exact IH].
    - eapply sr_ang with (k := fun z => kk z >>= g); [exact AN | | exact IH].
      change (Passive e (fun z => kk z >>= g)) with (bindS (Passive e kk) g).
      eapply trans_bindS_l; [constructor | exact TR].
  Qed.

  Lemma ub_now_bindS (s : S F D Y) : ub_now ub s -> ub_now ub (bindS s k').
  Proof.
    intros (l & s2 & TR & UB). destruct l as [| Z e | |]; try contradiction.
    exists (ask e), (bindS s2 k').
    split; [eapply trans_bindS_l; [constructor | exact TR] | exact UB].
  Qed.

  Lemma reaches_ub_bindS (s : S F D Y) :
    reaches_ub ub angs s -> reaches_ub ub angs (bindS s k').
  Proof.
    intros UB. eapply srun_mono; [| apply srun_bindS; exact UB].
    intros b r (s' & u & ->). now apply ub_now_bindS.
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

  Lemma ooms_bindS (st : S E C X) : ooms oom angt st -> ooms oom angt (bindS st k).
  Proof.
    induction 1 as [st Hτ IH Hv]. apply ooms_step.
    - intros u TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & _)].
      + inversion SL; subst. eapply ooms_Seq; [symmetry; exact EQ |].
        now apply IH.
      + destruct (Hv (val x) _ ltac:(discriminate) TRx) as [[] _].
    - intros l u NT TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & _)].
      + assert (NT0 : l0 <> τ) by (intros ->; inversion SL; subst; now apply NT).
        specialize (Hv _ _ NT0 TR). destruct SL; exact Hv.
      + destruct (Hv (val x) _ ltac:(discriminate) TRx) as [[] _].
  Qed.

  (* The rule is first stated up to a relation [R0], for use inside
     coinductive proofs: the continuations are related by one step of the
     simulation, with [R0] or a bind of related prefixes afterwards. *)
  Section Gen.
  Variable R0 : S E C X' -> S F D Y' -> Prop.

  (* related by the prefixes, or by [R0] *)
  Definition bind_clo (t : S E C X') (r : S F D Y') : Prop :=
        (exists st ss, wsim Lp oom ub angt angs st ss /\
                  Seq t (bindS st k) /\ Seq r (bindS ss k'))
        \/ R0 t r.
  Let Rb := bind_clo.

  Hypothesis Hk : forall x y, SS x y ->
      wsF L oom ub angt angs Rb (Active (k x)) (Active (k' y)).

  (* the prefix returns: the continuations take over *)
  Lemma wsF_bind_ret (R1 : S E C X -> S F D Y -> Prop) st ss x :
    (forall l t', l <> τ -> ~ is_rcv l -> ~ angt_label angt l -> trans l st t' ->
             srun angs (lf_vis Lp oom ub angs R1 l t') false ss) ->
    trans (val x) st (Active Stuck) ->
    wsF L oom ub angt angs Rb (Active (k x)) (bindS ss k').
  Proof.
    intros Hv TRx. eapply wsF_srun_r.
    eapply srun_mono;
      [| apply srun_bindS;
         exact (Hv (val x) _ ltac:(discriminate) (fun F : False => F)
                  (fun F : False => F) TRx)].
    intros b r (s1 & p & ->). destruct p as [u | [[] | (l' & s2 & T & HL & _ & _)]].
    - left. now apply ub_now_bindS.
    - right. dependent destruction HL.
      destruct s1 as [t1 | Z e g];
        [| exfalso; apply trans_passive_inv' in T as (? & _ & abs); inv abs].
      rewrite (trans_val_inv' T) in T.
      eapply wsF_sub_r; [apply Hk; eassumption |].
      intros l u TRu. cbn. eapply trans_bind_r; eauto.
  Qed.

  Lemma wsF_bind :
    forall st ss, wsF Lp oom ub angt angs (wsim Lp oom ub angt angs) st ss ->
             wsF L oom ub angt angs Rb (bindS st k) (bindS ss k').
  Proof.
    apply wsF_ind'. intros st ss (Hτ & Hv & Ha & Hr).
    assert (RETURN : forall x, trans (val x) st (Active Stuck) ->
                          wsF L oom ub angt angs Rb (Active (k x)) (bindS ss k'))
      by (intros; eapply wsF_bind_ret; eauto).
    apply wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + inversion SL; subst.
        eapply srun_mono; [| apply srun_bindS; exact (Hτ st2 TR)].
        intros b r (s' & p & ->). destruct p as [u0 | [[e w] | [w q]]].
        * left. now apply ub_now_bindS.
        * right. left. split; [exact e |]. left. exists st2, s'.
          split; [exact w | split; [exact EQ | reflexivity]].
        * right. right. eapply wsF_Seq_l; [symmetry; exact EQ | exact q].
      + destruct (RETURN x TRx) as [(Kτ & _)]. exact (Kτ u TR).
    - intros l u NT NR NA TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + assert (NT0 : l0 <> τ) by (intros ->; inversion SL; subst; now apply NT).
        assert (NR0 : ~ is_rcv l0) by (destruct SL; auto).
        assert (NA0 : ~ angt_label angt l0) by (destruct SL; auto).
        eapply srun_mono; [| apply srun_bindS; exact (Hv l0 st2 NT0 NR0 NA0 TR)].
        intros b r (s' & p & ->).
        destruct p as [u0 | [o | (l' & s2 & T & HL & NA' & w)]].
        * left. now apply ub_now_bindS.
        * right. left. destruct SL; exact o.
        * right. right. destruct (same_label_L SL HL) as (l'' & SL' & HL').
          exists l'', (bindS s2 k').
          split; [eapply trans_bindS_l; eassumption | split; [exact HL' | split]].
          -- destruct SL'; exact NA'.
          -- left. exists st2, s2.
             split; [exact w | split; [exact EQ | reflexivity]].
      + destruct (RETURN x TRx) as [(_ & Kv & _)]. exact (Kv l u NT NR NA TR).
    - intros Z e kk AN TR. apply trans_bindS_inv in TR
        as [(l0 & st2 & SL & TR & EQ) | (x & TRx & TR)].
      + dependent destruction SL.
        destruct (trans_ask_inv TR) as (g & EQ2). rewrite EQ2 in TR, EQ.
        cbn in EQ. dependent destruction EQ.
        eapply srun_mono; [| apply srun_bindS; exact (Ha Z e g AN TR)].
        intros b r (s' & p & ->). destruct p as [u0 | (x & [[e1 w] | [w q]])].
        * left. now apply ub_now_bindS.
        * right. exists x. left. split; [exact e1 |]. left.
          exists (Active (g x)), s'.
          split; [exact w | split; [constructor; apply EQ | reflexivity]].
        * right. exists x. right. eapply wsF_Seq_l; [| exact q].
          symmetry. constructor. apply EQ.
      + destruct (RETURN x TRx) as [(_ & _ & Ka & _)]. exact (Ka Z e kk AN TR).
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
      + destruct (RETURN x TRx) as [(_ & _ & _ & Kr)]. exact (Kr l u RCV TR).
  Qed.

  End Gen.

  Let Rb := bind_clo (wsim L oom ub angt angs).

  (* the continuations related by one step of the simulation, up to
     binds of related prefixes: the form that loops need *)
  Theorem wsim_bindS_gen (st : S E C X) (ss : S F D Y) :
    (forall x y, SS x y ->
            wsF L oom ub angt angs Rb (Active (k x)) (Active (k' y))) ->
    wsim Lp oom ub angt angs st ss ->
    wsim L oom ub angt angs (bindS st k) (bindS ss k').
  Proof.
    intros Hk SIM.
    assert (HR : Rb (bindS st k) (bindS ss k')).
    { left. exists st, ss. split; [exact SIM | split; reflexivity]. }
    revert HR. generalize (bindS st k) as t, (bindS ss k') as r.
    clear st ss SIM. unfold wsim at 1. coinduction R CIH.
    intros t r [(st & ss & SIM & EQ & EQ') | SIM]; cbn.
    - eapply wsF_Seq_l; [symmetry; exact EQ |].
      eapply wsF_Seq_r; [| symmetry; exact EQ'].
      eapply wsF_mono; [| apply (wsF_bind Hk), wsim_unfold, SIM].
      intros ? ? ?. now apply CIH.
    - eapply wsF_mono; [| apply wsim_unfold, SIM].
      intros ? ? ?. apply CIH. now right.
  Qed.

  Hypothesis Hk : forall x y, SS x y ->
      wsim L oom ub angt angs (Active (k x)) (Active (k' y)).

  Theorem wsim_bindS (st : S E C X) (ss : S F D Y) :
    wsim Lp oom ub angt angs st ss ->
    wsim L oom ub angt angs (bindS st k) (bindS ss k').
  Proof.
    apply wsim_bindS_gen. intros x y HS.
    eapply wsF_mono; [| apply wsim_unfold, Hk, HS]. intros ? ? ?. now right.
  Qed.

  Corollary wsim_bind (t : ctree E C X) (s : ctree F D Y) :
    wsim Lp oom ub angt angs (Active t) (Active s) ->
    wsim L oom ub angt angs (Active (t >>= k)) (Active (s >>= k')).
  Proof. apply (@wsim_bindS (Active t) (Active s)). Qed.

End Bind.

(*|
Proof rules
-----------
|*)
Section Rules.
  Context {E F C D : Type -> Type} {X Y : Type}.
  Variable L : lrel E F X Y.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.

  Abbreviation wsimR := (wsim L oom ub angt angs).
  Abbreviation wsFR := (wsF L oom ub angt angs).

  Lemma wsim_Seq_l (t t' : S E C X) (s : S F D Y) :
    Seq t t' -> wsimR t s -> wsimR t' s.
  Proof.
    intros EQ SIM. apply wsim_fold. eapply wsF_Seq_l; [exact EQ |].
    now apply wsim_unfold.
  Qed.

  Lemma wsim_sub_l (t t' : S E C X) (s : S F D Y) :
    sub t' t -> wsimR t s -> wsimR t' s.
  Proof.
    intros SUB SIM. apply wsim_fold. eapply wsF_sub_l; [exact SUB |].
    now apply wsim_unfold.
  Qed.

  Lemma wsim_sub_r (s' : ctree F D Y) (t : S E C X) (s : S F D Y) :
    wsimR t (Active s') -> sub (Active s') s -> wsimR t s.
  Proof.
    intros SIM SUB. apply wsim_fold. eapply wsF_sub_r; [| exact SUB].
    now apply wsim_unfold.
  Qed.

  (* values *)
  Lemma wsF_ret R (x : X) (y : Y) :
    RR L x y ->
    (forall t' : S E C X, Seq t' (Active Stuck) -> R t' (Active Stuck : S F D Y)) ->
    wsFR R (Active (Ret x)) (Active (Ret y)).
  Proof.
    intros HR HS. apply wsF_step. split; [| split; [| split]].
    - intros t' TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_ret_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists (val y), (Active Stuck).
      split; [apply trans_ret | split; [now constructor | split]].
      + exact (fun F : False => F).
      + now apply HS.
    - intros Z e k AN TR. apply trans_ret_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' RCV TR. apply trans_ret_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsim_stuck_Seq (t' : S E C X) (s : S F D Y) :
    Seq t' (Active Stuck) -> wsimR t' s.
  Proof.
    intros EQ. apply wsim_is_stuck. intros l u T. rewrite EQ in T.
    now apply trans_stuck_inv in T.
  Qed.

  Lemma wsim_ret (x : X) (y : Y) :
    RR L x y -> wsimR (Active (Ret x : ctree E C X)) (Active (Ret y : ctree F D Y)).
  Proof.
    intros HR. apply wsim_fold, wsF_ret; [exact HR |].
    intros. now apply wsim_stuck_Seq.
  Qed.

  (* steps *)
  Lemma wsF_stepS R (t : ctree E C X) (s : ctree F D Y) :
    (forall u, Seq u (Active t) -> R u (Active s)) ->
    wsFR R (Active (Step t)) (Active (Step s)).
  Proof.
    intros H. apply wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_step_inv' in TR as [EQ _].
      eapply sr_tau; [apply trans_step |]. apply sr_done. right. left.
      split; [reflexivity | now apply H].
    - intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
    - intros Z e k AN TR. apply trans_step_inv' in TR as [_ abs]. discriminate abs.
    - intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsim_step (t : ctree E C X) (s : ctree F D Y) :
    wsimR (Active t) (Active s) -> wsimR (Active (Step t)) (Active (Step s)).
  Proof.
    intros SIM. apply wsim_fold, wsF_stepS. intros u EQ.
    eapply wsim_Seq_l; [symmetry; exact EQ | exact SIM].
  Qed.

  (* a step of the target alone: the source stays *)
  Lemma wsim_step_l (t : ctree E C X) (s : S F D Y) :
    wsimR (Active t) s -> wsimR (Active (Step t)) s.
  Proof.
    intros SIM. apply wsim_fold, wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_step_inv' in TR as [EQ _].
      apply sr_done. right. right.
      eapply wsF_Seq_l; [symmetry; exact EQ | now apply wsim_unfold].
    - intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
    - intros Z e k AN TR. apply trans_step_inv' in TR as [_ abs]. discriminate abs.
    - intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* a step of the source alone *)
  Lemma wsim_step_r (t : S E C X) (s : ctree F D Y) :
    wsimR t (Active s) -> wsimR t (Active (Step s)).
  Proof.
    intros SIM. apply wsim_fold. eapply wsF_src_tau; [apply trans_step |].
    now apply wsim_unfold.
  Qed.

  (* guards *)
  Lemma wsim_guard_l (t : ctree E C X) (s : S F D Y) :
    wsimR (Active t) s -> wsimR (Active (Guard t)) s.
  Proof. apply wsim_sub_l, sub_guard_l. Qed.

  Lemma wsim_guard_r (t : S E C X) (s : ctree F D Y) :
    wsimR t (Active s) -> wsimR t (Active (Guard s)).
  Proof. intros SIM. eapply wsim_sub_r; [exact SIM | apply sub_guard_r]. Qed.

  (* choices: all those of the target, one of the source *)
  Lemma wsim_br_l {Z} (c : C Z) (k : Z -> ctree E C X) (s : S F D Y) :
    (forall x, wsimR (Active (k x)) s) -> wsimR (Active (Br c k)) s.
  Proof.
    intros H. apply wsim_fold, wsF_step. split; [| split; [| split]].
    - intros t' TR. apply trans_br_inv in TR as (n & TR).
      destruct (wsim_unfold (H n)) as [(Hτ & _)]. exact (Hτ t' TR).
    - intros l t' NT NR NA TR. apply trans_br_inv in TR as (n & TR).
      destruct (wsim_unfold (H n)) as [(_ & Hv & _)]. exact (Hv l t' NT NR NA TR).
    - intros Z0 e k0 AN TR. apply trans_br_inv in TR as (n & TR).
      destruct (wsim_unfold (H n)) as [(_ & _ & Ha & _)]. exact (Ha Z0 e k0 AN TR).
    - intros l t' RCV TR. apply trans_br_inv in TR as (n & TR).
      destruct (wsim_unfold (H n)) as [(_ & _ & _ & Hr)]. exact (Hr l t' RCV TR).
  Qed.

  Lemma wsim_br_r {Z} (c : D Z) (k : Z -> ctree F D Y) (t : S E C X) x :
    wsimR t (Active (k x)) -> wsimR t (Active (Br c k)).
  Proof.
    intros SIM. eapply wsim_sub_r; [exact SIM |].
    intros l u TR. eapply trans_br; exact TR.
  Qed.

  (* the congruence: every branch of the target has a branch of the source *)
  Lemma wsim_br {Z Z'} (c : C Z) (d : D Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    (forall x, exists y, wsimR (Active (k x)) (Active (k' y))) ->
    wsimR (Active (Br c k)) (Active (Br d k')).
  Proof.
    intros H. apply wsim_br_l. intros x. destruct (H x) as (y & SIM).
    eapply wsim_br_r. exact SIM.
  Qed.

  (* events: related questions, and continuations related for every pair
     of related answers; every answer of the target has one *)
  Lemma wsim_passive {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    (forall x, exists y, Rrcv L e f x y) ->
    (forall x y, Rrcv L e f x y -> wsimR (Active (k x)) (Active (k' y))) ->
    wsimR (Passive e k) (Passive f k').
  Proof.
    intros EX ALL. apply wsim_fold, wsF_step. split; [| split; [| split]].
    - intros t' TR. apply trans_passive_inv' in TR as (x & _ & abs).
      discriminate abs.
    - intros l t' NT NR NA TR. apply trans_passive_inv' in TR as (x & _ & ->).
      now elim NR.
    - intros Z0 e0 k0 AN TR. apply trans_passive_inv' in TR as (x & _ & abs).
      discriminate abs.
    - intros l t' RCV TR. apply trans_passive_inv' in TR as (x & EQ & ->).
      right. split.
      + destruct (EX x) as (y & HY). exists (rcv f y), (Active (k' y)).
        split; [apply trans_rcv | now constructor].
      + intros l' s2 T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
        dependent destruction HL.
        eapply wsim_Seq_l; [symmetry; exact EQ |].
        eapply wsim_Seq_r; [symmetry; exact EQ' |]. now apply ALL.
  Qed.

  Lemma wsim_event {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    Rask L e f -> ~ angt e -> ~ angs f ->
    (forall x, exists y, Rrcv L e f x y) ->
    (forall x y, Rrcv L e f x y -> wsimR (Active (k x)) (Active (k' y))) ->
    wsimR (Active (Vis e k)) (Active (Vis f k')).
  Proof.
    intros HA NAt NAs EX ALL. apply wsim_fold, wsF_step.
    split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists (ask f), (Passive f k').
      split; [apply trans_ask | split; [now constructor | split; [exact NAs |]]].
      eapply wsim_Seq_l; [symmetry; exact EQ | now apply wsim_passive].
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* the same, one step of the simulation: for use in coinductive proofs *)
  Lemma wsF_event R {Z Z'} (e : E Z) (f : F Z')
    (k : Z -> ctree E C X) (k' : Z' -> ctree F D Y) :
    Rask L e f -> ~ angt e -> ~ angs f ->
    (forall u, Seq u (Passive e k) -> R u (Passive f k')) ->
    wsFR R (Active (Vis e k)) (Active (Vis f k')).
  Proof.
    intros HA NAt NAs H. apply wsF_step.
    split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [EQ ->].
      apply sr_done. right. right. exists (ask f), (Passive f k').
      split; [apply trans_ask | split; [now constructor | split; [exact NAs |]]].
      now apply H.
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* the cuts *)
  Lemma wsim_oom {Z} (e : E Z) (k : Z -> ctree E C X) (s : S F D Y) :
    oom e -> ~ angt e -> wsimR (Active (Vis e k)) s.
  Proof.
    intros OOM NAt. apply wsim_fold, wsF_step. split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [_ ->].
      apply sr_done. right. now left.
    - intros Z0 e0 k0 AN TR. apply trans_vis_inv' in TR as [_ abs].
      dependent destruction abs. now apply NAt in AN.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  Lemma wsim_ub_vis {Z} (f : F Z) (k' : Z -> ctree F D Y) (t : S E C X) :
    ub f -> wsimR t (Active (Vis f k')).
  Proof.
    intros UB. apply wsim_ub, sr_done. exists (ask f), (Passive f k').
    split; [apply trans_ask | exact UB].
  Qed.

  (* angelic events: every answer of the source, one of the target *)
  Lemma wsim_ang_r {Z} (f : F Z) (k' : Z -> ctree F D Y) (t : S E C X) :
    angs f -> (forall y, wsimR t (Active (k' y))) -> wsimR t (Active (Vis f k')).
  Proof.
    intros AN H. apply wsim_fold.
    eapply wsF_src_ang; [exact AN | apply trans_ask |].
    intros y. now apply wsim_unfold.
  Qed.

  Lemma wsim_ang_l {Z} (e : E Z) (k : Z -> ctree E C X) (s : S F D Y) x :
    angt e -> wsimR (Active (k x)) s -> wsimR (Active (Vis e k)) s.
  Proof.
    intros AN SIM. apply wsim_fold, wsF_step. split; [| split; [| split]].
    - intros t' TR. apply trans_vis_inv' in TR as [_ abs]. discriminate abs.
    - intros l t' NT NR NA TR. apply trans_vis_inv' in TR as [_ ->].
      now elim NA.
    - intros Z0 e0 k0 AN0 TR. apply trans_vis_inv' in TR as [EQ abs].
      dependent destruction abs. dependent destruction EQ.
      apply sr_done. right. exists x. right.
      eapply wsF_Seq_l; [| apply wsim_unfold, SIM].
      constructor. symmetry. apply EQ.
    - intros l t' RCV TR. apply trans_vis_inv' in TR as [_ ->]. destruct RCV.
  Qed.

End Rules.

(*|
Loops
-----

[iterS] takes a [Step] at each iteration, so the loops of related bodies
are related.  This fails for [iter], whose iterations are separated by a
[Guard]: a body that steps and one that does not are related, and their
loops are a silent divergence and a tree with no transition.
|*)
Lemma iterS_unfold {E B R I} (step : I -> ctree E B (I + R)) i :
  equ eq (iterS step i)
    (lr <- step i;;
     match lr with
     | inl l => Step (iterS step l)
     | inr r => Ret r
     end).
Proof. now __step_equ. Qed.

Section IterS.
  Context {E F C D : Type -> Type} {A A' B B' : Type}.
  Variable L : lrel E F B B'.
  Variable Ra : rel A A'.
  Variable Rb : rel B B'.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.
  Variable step : A -> ctree E C (A + B).
  Variable step' : A' -> ctree F D (A' + B').

  Hypothesis HRb : forall b b', Rb b b' -> RR L b b'.
  Hypothesis Hstep : forall a a', Ra a a' ->
      wsim (upd_rel L (sum_rel Ra Rb)) oom ub angt angs
        (Active (step a)) (Active (step' a')).

  Let kI (lr : A + B) : ctree E C B :=
        match lr with inl l => Step (iterS step l) | inr r => Ret r end.
  Let kI' (lr : A' + B') : ctree F D B' :=
        match lr with inl l => Step (iterS step' l) | inr r => Ret r end.

  Theorem wsim_iterS a a' :
    Ra a a' ->
    wsim L oom ub angt angs (Active (iterS step a)) (Active (iterS step' a')).
  Proof.
    intros HA.
    eapply wsim_Seq_l; [constructor; symmetry; apply iterS_unfold |].
    eapply wsim_Seq_r; [constructor; symmetry; apply iterS_unfold |].
    eapply (@wsim_bindS_gen _ _ _ _ _ _ _ _ L (sum_rel Ra Rb) oom ub angt angs
              kI kI' (Active (step a)) (Active (step' a')));
      [| now apply Hstep].
    intros [i | r] [i' | r'] HS; try destruct HS; cbn.
    - apply wsF_stepS. intros u EQ. left.
      exists (Active (step i)), (Active (step' i')).
      split; [now apply Hstep | split].
      + rewrite EQ. constructor. apply iterS_unfold.
      + constructor. apply iterS_unfold.
    - apply wsF_ret; [now apply HRb |].
      intros t' EQ. right. now apply wsim_stuck_Seq.
  Qed.

End IterS.

(*|
A loop with [iter] is related to another when no iteration is silent.
Here an iteration either ends the loop, or asks an event before it goes
on: the loop of a function that reads memory until it finds a zero.
|*)
Lemma iter_unfold {E B R I} (step : I -> ctree E B (I + R)) i :
  equ eq (iter step i)
    (lr <- step i;;
     match lr with
     | inl l => Guard (iter step l)
     | inr r => Ret r
     end).
Proof. now __step_equ. Qed.

Section IterEvent.
  Context {E F C D : Type -> Type} {A A' B B' : Type}.
  Variable L : lrel E F B B'.
  Variable Ra : rel A A'.
  Variable Rb : rel B B'.
  Variable oom : forall Z, E Z -> Prop.
  Variable ub : forall Z, F Z -> Prop.
  Variable angt : forall Z, E Z -> Prop.
  Variable angs : forall Z, F Z -> Prop.
  Variable step : A -> ctree E C (A + B).
  Variable step' : A' -> ctree F D (A' + B').

  (* an iteration that goes on, and one that cannot *)
  Let S1 : rel (A + B) (A' + B') := sum_rel Ra Rb.
  Let S0 : rel (A + B) (A' + B') := sum_rel (fun _ _ => False) Rb.

  Variant iter_body (t : ctree E C (A + B)) (s : ctree F D (A' + B')) : Prop :=
  | ib_end :
      wsim (upd_rel L S0) oom ub angt angs (Active t) (Active s) -> iter_body t s
  | ib_event Z Z' (e : E Z) (f : F Z') k k' :
      equ eq t (Vis e k) -> equ eq s (Vis f k') ->
      Rask L e f -> ~ angt e -> ~ angs f ->
      (forall x, exists y, Rrcv L e f x y) ->
      (forall x y, Rrcv L e f x y ->
              wsim (upd_rel L S1) oom ub angt angs (Active (k x)) (Active (k' y))) ->
      iter_body t s.

  Hypothesis HRb : forall b b', Rb b b' -> RR L b b'.
  Hypothesis Hstep : forall a a', Ra a a' -> iter_body (step a) (step' a').

  Let kI (lr : A + B) : ctree E C B :=
        match lr with inl l => Guard (iter step l) | inr r => Ret r end.
  Let kI' (lr : A' + B') : ctree F D B' :=
        match lr with inl l => Guard (iter step' l) | inr r => Ret r end.

  Let W : S E C B -> S F D B' -> Prop := wsim L oom ub angt angs.
  Let T0 := bind_clo L S0 oom ub angt angs kI kI' W.
  Let T := bind_clo L S1 oom ub angt angs kI kI' T0.
  Let T' := bind_clo L S0 oom ub angt angs kI kI' (bind_clo L S1 oom ub angt angs kI kI' W).

  Lemma iter_T'_T t r : T' t r -> T t r.
  Proof.
    intros [H | [H | H]].
    - right. left. exact H.
    - left. exact H.
    - right. right. exact H.
  Qed.

  Lemma iter_k0 lr lr' :
    S0 lr lr' ->
    wsF L oom ub angt angs T' (Active (kI lr)) (Active (kI' lr')).
  Proof.
    destruct lr as [i | r], lr' as [i' | r']; intros HS; try destruct HS; cbn.
    apply wsF_ret; [now apply HRb |].
    intros t' EQ. right. right. now apply wsim_stuck_Seq.
  Qed.

  (* one iteration *)
  Lemma iter_once a a' :
    Ra a a' ->
    wsF L oom ub angt angs T (Active (iter step a)) (Active (iter step' a')).
  Proof.
    intros HA.
    destruct (Hstep HA) as [SIM | Z Z' e f k k' EQ EQ' HA' NAt NAs EX ALL].
    - eapply wsF_Seq_l; [constructor; symmetry; apply iter_unfold |].
      eapply wsF_Seq_r; [| constructor; symmetry; apply iter_unfold].
      eapply wsF_mono; [exact iter_T'_T |].
      exact (@wsF_bind _ _ _ _ _ _ _ _ L S0 oom ub angt angs kI kI' _ iter_k0
               (Active (step a)) (Active (step' a')) (wsim_unfold SIM)).
    - assert (EQt : equ eq (iter step a) (Vis e (fun x => k x >>= kI))).
      { rewrite (iter_unfold step a), EQ, bind_vis. reflexivity. }
      assert (EQs : equ eq (iter step' a') (Vis f (fun x => k' x >>= kI'))).
      { rewrite (iter_unfold step' a'), EQ', bind_vis. reflexivity. }
      eapply wsF_Seq_l; [constructor; symmetry; exact EQt |].
      eapply wsF_Seq_r; [| constructor; symmetry; exact EQs].
      apply wsF_event; auto.
      intros u Hu. left. exists (Passive e k), (Passive f k').
      split; [| split; [exact Hu | reflexivity]].
      apply wsim_passive; auto.
  Qed.

  Lemma iter_k1 lr lr' :
    S1 lr lr' ->
    wsF L oom ub angt angs T (Active (kI lr)) (Active (kI' lr')).
  Proof.
    destruct lr as [i | r], lr' as [i' | r']; intros HS; try destruct HS; cbn.
    - eapply wsF_sub_l; [apply sub_guard_l |].
      eapply wsF_sub_r; [| apply sub_guard_r]. now apply iter_once.
    - apply wsF_ret; [now apply HRb |].
      intros t' EQ. right. right. now apply wsim_stuck_Seq.
  Qed.

  Lemma iter_T_step t r : T t r -> wsF L oom ub angt angs T t r.
  Proof.
    intros [(st & ss & SIM & EQ & EQ') | [(st & ss & SIM & EQ & EQ') | SIM]].
    - eapply wsF_Seq_l; [symmetry; exact EQ |].
      eapply wsF_Seq_r; [| symmetry; exact EQ'].
      exact (@wsF_bind _ _ _ _ _ _ _ _ L S1 oom ub angt angs kI kI' _ iter_k1
               st ss (wsim_unfold SIM)).
    - eapply wsF_Seq_l; [symmetry; exact EQ |].
      eapply wsF_Seq_r; [| symmetry; exact EQ'].
      eapply wsF_mono; [exact iter_T'_T |].
      exact (@wsF_bind _ _ _ _ _ _ _ _ L S0 oom ub angt angs kI kI' _ iter_k0
               st ss (wsim_unfold SIM)).
    - eapply wsF_mono; [| apply wsim_unfold, SIM].
      intros ? ? ?. right. right. assumption.
  Qed.

  Theorem wsim_iter_event a a' :
    Ra a a' ->
    wsim L oom ub angt angs (Active (iter step a)) (Active (iter step' a')).
  Proof.
    intros HA.
    assert (HT : T (Active (iter step a)) (Active (iter step' a'))).
    { destruct (Hstep HA) as [SIM | Z Z' e f k k' EQ EQ' HA' NAt NAs EX ALL].
      - right. left. exists (Active (step a)), (Active (step' a')).
        split; [exact SIM | split; constructor; apply iter_unfold].
      - left. exists (Active (step a)), (Active (step' a')).
        split; [| split; constructor; apply iter_unfold].
        eapply wsim_Seq_l; [constructor; symmetry; exact EQ |].
        eapply wsim_Seq_r; [constructor; symmetry; exact EQ' |].
        apply wsim_event; auto. }
    revert HT.
    generalize (Active (iter step a) : S E C B) as t,
               (Active (iter step' a') : S F D B') as r.
    unfold wsim at 1. coinduction R CIH. intros t r HT; cbn.
    eapply wsF_mono; [| apply iter_T_step, HT].
    intros ? ? ?. now apply CIH.
  Qed.

End IterEvent.

(* no event is angelic *)
Definition no_ang {E : Type -> Type} : forall Z, E Z -> Prop := fun _ _ => False.
