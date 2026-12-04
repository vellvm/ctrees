(*|
The weak simulation and [translate]
===================================

[translate h t] renames the events of [t] by [h].  Its transitions are
those of [t], renamed, so a simulation of [s] by [t] is one of
[translate h2 s] by [translate h1 t], when the relation on the renamed
events is the one on the events (in both directions for the answers,
which the simulation must accept from the environment).

No event is angelic here.
|*)
From Stdlib Require Import Program.Equality.

From Coinduction Require Import all.

From ITree Require Import
     Core.Subevent.

From CTree Require Import
     CTree
     Fold
     Eq
     Eq.WBisim
     Eq.WSim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

(*|
Transitions of a translated tree
--------------------------------
|*)
Section Tr.
  Context {E F B : Type -> Type} {X : Type}.
  Variable h : E ~> F.

  Definition trS (s : S E B X) : S F B X :=
    match s with
    | Active t => Active (translate h t)
    | Passive e k => Passive (h _ e) (fun x => translate h (k x))
    end.

  Definition trL (l : @label E X) : @label F X :=
    match l with
    | τ => τ
    | ask e => ask (h _ e)
    | rcv e x => rcv (h _ e) x
    | val v => val v
    end.

  Lemma trS_Seq s s' : Seq s s' -> Seq (trS s) (trS s').
  Proof.
    intros [t u EQ | A e k g EQ]; cbn; constructor.
    - apply translate_equ, EQ.
    - intros a. apply translate_equ, EQ.
  Qed.

  Lemma trans_tr l s u : trans l s u -> trans (trL l) (trS s) (trS u).
  Proof.
    intros TR. cbn in TR. induction TR; cbn.
    - eapply Transbr with (c := c) (x := x) (k := fun y => translate h (k y))
                          (t' := translate h t');
        [rewrite H, translate_br; reflexivity | apply translate_equ; exact H0 | exact IHTR].
    - eapply Transguard with (t' := translate h t');
        [rewrite H, translate_guard; reflexivity | exact IHTR].
    - eapply Transstep with (t' := translate h t').
      + rewrite H. apply translate_step.
      + apply translate_equ. exact H0.
    - eapply Transask. rewrite H, translate_vis. reflexivity.
    - eapply Transrcv. rewrite H. reflexivity.
    - eapply Transval with (r := r);
        [rewrite H, translate_ret; reflexivity
        | etransitivity; [apply translate_equ; exact H0 | apply (translate_stuck r)]].
  Qed.

  (* the head of [t0], when [translate h t0] is known *)
  Ltac head t0 H :=
    let ETA := fresh "ETA" in
    let EQt := fresh "EQt" in
    match goal with HH : _ ≅ translate h t0 |- _ => rename HH into EQt end;
    pose proof (ETA := ctree_eta t0);
    destruct (observe t0) as [r0 | | t1 | t1 | Z0 e0 k0 | Z0 c0 k0] eqn:OBS;
    rewrite unfold_translate, OBS, H in EQt; try (inv_equ; fail).

  Lemma trans_tr_inv l2 a u2 :
    trans l2 a u2 ->
    forall s, Seq a (trS s) ->
    exists l u, trans l s u /\ l2 = trL l /\ Seq u2 (trS u).
  Proof.
    intros TR. cbn in TR. induction TR; intros s SQ.
    - (* a branch *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      head t0 H. inv_equ.
      destruct (IHTR (Active (k0 x))) as (l0 & u0 & TR0 & EL & EQu).
      { cbn. constructor. rewrite H0. apply EQ. }
      exists l0, u0. split; [| auto].
      rewrite ETA. eapply trans_br. exact TR0.
    - (* a guard *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      head t0 H. inv_equ.
      destruct (IHTR (Active t1)) as (l0 & u0 & TR0 & EL & EQu).
      { cbn. constructor. exact EQt. }
      exists l0, u0. split; [| auto].
      rewrite ETA. apply trans_guard. exact TR0.
    - (* a step *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      head t0 H. inv_equ.
      exists τ, (Active t1). split; [rewrite ETA; apply trans_step |].
      split; [reflexivity |]. cbn. constructor. rewrite H0. exact EQt.
    - (* an event *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      head t0 H. inv_equ.
      exists (ask e0), (Passive e0 k0). split; [rewrite ETA; apply trans_ask |].
      split; [reflexivity |]. cbn. constructor. exact EQ.
    - (* an answer *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      exists (rcv e0 x), (Active (k0 x)). split; [apply Transrcv; reflexivity |].
      split; [reflexivity |]. cbn. constructor. rewrite <- H. apply EQ.
    - (* a value *)
      destruct s as [t0 | Z e0 k0]; cbn in SQ; dependent destruction SQ.
      head t0 H. inv_equ.
      exists (val r0), (Active Stuck). split; [rewrite ETA; apply trans_ret |].
      split; [reflexivity |]. cbn. constructor. rewrite H0. symmetry. apply (translate_stuck r0).
  Qed.

End Tr.

(*|
The simulation
--------------
|*)
Section Mono.
  Context {E1 E2 F1 F2 C D : Type -> Type} {X Y : Type}.
  Variable L1 : lrel E1 F1 X Y.
  Variable L2 : lrel E2 F2 X Y.
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, F1 Z -> Prop.
  Variable angt1 : forall Z, E1 Z -> Prop.
  Variable angs1 : forall Z, F1 Z -> Prop.
  Variable oom2 : forall Z, E2 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable angt2 : forall Z, E2 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable h1 : E1 ~> E2.
  Variable h2 : F1 ~> F2.

  Abbreviation wsim1 := (wsim (C := C) (D := D) L1 oom1 ub1 angt1 angs1).
  Abbreviation wsF1 := (wsF (C := C) (D := D) L1 oom1 ub1 angt1 angs1).
  Abbreviation wsF2 := (wsF (C := C) (D := D) L2 oom2 ub2 angt2 angs2).

  Hypothesis H_ret : forall x y, RR L1 x y -> RR L2 x y.
  Hypothesis H_ask : forall Z Z' (e : E1 Z) (f : F1 Z'),
      Rask L1 e f -> Rask L2 (h1 _ e) (h2 _ f).
  (* in both directions: the simulation takes every related answer *)
  Hypothesis H_rcv : forall Z Z' (e : E1 Z) (f : F1 Z') x y,
      Rrcv L2 (h1 _ e) (h2 _ f) x y <-> Rrcv L1 e f x y.
  Hypothesis H_oom : forall Z (e : E1 Z), oom1 _ e -> oom2 _ (h1 _ e).
  Hypothesis H_ub : forall Z (f : F1 Z), ub1 _ f -> ub2 _ (h2 _ f).
  Hypothesis H_angt : forall Z (e : E1 Z), angt2 _ (h1 _ e) <-> angt1 _ e.
  Hypothesis H_angs : forall Z (f : F1 Z), angs2 _ (h2 _ f) <-> angs1 _ f.

  Lemma L_tr l l' : L1 l l' -> L2 (trL h1 l) (trL h2 l').
  Proof.
    intros [| ? ? e f HR | ? ? e f x y HR | x y HR]; cbn; constructor; auto.
    now apply H_rcv.
  Qed.

  Lemma L_tr_rcv_inv l l' :
    is_rcv l -> L2 (trL h1 l) (trL h2 l') -> L1 l l'.
  Proof.
    intros RCV HL. destruct l; try contradiction.
    destruct l'; cbn in HL; dependent destruction HL.
    constructor. now apply H_rcv.
  Qed.

  Lemma ub_now_tr s : ub_now ub1 s -> ub_now ub2 (trS (B := D) (X := Y) h2 s).
  Proof.
    intros (l & s2 & TR & UB). exists (trL h2 l), (trS h2 s2).
    split; [now apply trans_tr |]. destruct l; cbn in *; auto.
  Qed.

  Lemma srun_tr (P : bool -> S F1 D Y -> Prop) (Q : bool -> S F2 D Y -> Prop) :
    (forall b s, P b s -> Q b (trS h2 s)) ->
    forall b s, srun angs1 P b s -> srun angs2 Q b (trS h2 s).
  Proof.
    intros HPQ b s A. induction A as [| ? ? ? TR _ IH | ? ? ? e k AN TR _ IH].
    - apply sr_done. auto.
    - eapply sr_tau; [exact (trans_tr h2 _ _ _ TR) | exact IH].
    - eapply sr_ang with (e := h2 _ e) (k := fun x => translate h2 (k x)).
      + now apply H_angs.
      + exact (trans_tr h2 _ _ _ TR).
      + exact IH.
  Qed.

  Definition tr_rel (a : S E2 C X) (b : S F2 D Y) : Prop :=
    exists t s, wsim1 t s /\ Seq a (trS h1 t) /\ Seq b (trS h2 s).

  Lemma tr_rel_intro t s a :
    wsim1 t s -> Seq a (trS h1 t) -> tr_rel a (trS h2 s).
  Proof. intros SIM EQ. exists t, s. split; [exact SIM | split; [exact EQ | reflexivity]]. Qed.

  Lemma tr_wsF t s : wsF1 wsim1 t s -> wsF2 tr_rel (trS h1 t) (trS h2 s).
  Proof.
    revert t s. apply wsF_ind'. intros t s (Hτ & Hv & Ha & Hr).
    apply wsF_step. split; [| split; [| split]].
    - (* a silent step *)
      intros t2 TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & EL & EQ).
      destruct l; try discriminate.
      eapply srun_tr; [| exact (Hτ u TR0)].
      intros b s' [UB | [[-> SIM] | [_ W]]].
      + left. now apply ub_now_tr.
      + right. left. split; [reflexivity |]. eapply tr_rel_intro; eauto.
      + right. right. eapply wsF_Seq_l; [symmetry; exact EQ | exact W].
    - (* a visible step *)
      intros l2 t2 NT NR NA TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & -> & EQ).
      assert (NT0 : l <> τ) by (intros ->; now apply NT).
      assert (NR0 : ~ is_rcv l) by (destruct l; auto).
      assert (NA0 : ~ angt_label angt1 l).
      { destruct l; cbn in *; auto. intros AN. now apply NA, H_angt. }
      eapply srun_tr; [| exact (Hv l u NT0 NR0 NA0 TR0)].
      intros b s1 [UB | [OOM | (l' & s2 & TR' & HL & NAs & SIM)]].
      + left. now apply ub_now_tr.
      + right. left. destruct l; cbn in *; auto.
      + right. right. exists (trL h2 l'), (trS h2 s2).
        split; [now apply trans_tr |]. split; [now apply L_tr |].
        split; [| eapply tr_rel_intro; eauto].
        destruct l'; cbn in *; auto. intros AN. now apply NAs, H_angs.
    - (* an angelic event *)
      intros Z e2 k2 AN TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & EL & EQ).
      destruct l; try discriminate. cbn in EL. dependent destruction EL.
      destruct (trans_ask_inv TR0) as (g & EQu).
      rewrite EQu in TR0. apply (trS_Seq h1) in EQu.
      pose proof (EQ' := transitivity EQ EQu). clear EQ EQu. cbn in EQ'. rename EQ' into EQ. dependent destruction EQ.
      eapply srun_tr; [| exact (Ha _ e g (proj1 (H_angt _ e) AN) TR0)].
      intros b s' [UB | (x & [[-> SIM] | [_ W]])].
      + left. now apply ub_now_tr.
      + right. exists x. left. split; [reflexivity |].
        eapply tr_rel_intro; [exact SIM |]. cbn. constructor. apply EQ.
      + right. exists x. right.
        eapply wsF_Seq_l; [| exact W]. cbn. constructor. symmetry. apply EQ.
    - (* an answer *)
      intros l2 t2 RCV TR.
      destruct (trans_tr_inv h1 _ _ _ TR _ (reflexivity _)) as (l & u & TR0 & -> & EQ).
      assert (RCV0 : is_rcv l) by (destruct l; auto).
      destruct (Hr l u RCV0 TR0) as [UB | [(l' & s2 & TR' & HL) ALL]].
      + left. unfold reaches_ub in *. eapply srun_tr; [| exact UB].
        intros ? s'. apply ub_now_tr.
      + right. split.
        * exists (trL h2 l'), (trS h2 s2). split; [now apply trans_tr | now apply L_tr].
        * intros l2' s2' TR2 HL2.
          destruct (trans_tr_inv h2 _ _ _ TR2 _ (reflexivity _)) as (l0 & u0 & TR1 & -> & EQ0).
          exists u, u0. split; [| split; [exact EQ | exact EQ0]].
          apply (ALL l0 u0 TR1). now apply L_tr_rcv_inv.
  Qed.

  Theorem wsim_translate (t : ctree E1 C X) (s : ctree F1 D Y) :
    wsim1 (Active t) (Active s) ->
    wsim L2 oom2 ub2 angt2 angs2
      (Active (translate h1 t)) (Active (translate h2 s)).
  Proof.
    intros SIM.
    assert (HR : tr_rel (Active (translate h1 t)) (Active (translate h2 s))).
    { exists (Active t), (Active s). split; [exact SIM | split; reflexivity]. }
    revert HR.
    generalize (Active (translate h1 t)) as a, (Active (translate h2 s)) as b.
    clear t s SIM. unfold wsim at 1. coinduction R CIH.
    intros a b HR. cbn.
    eapply wsF_mono with (R := tr_rel); [intros ? ? ?; now apply CIH |].
    destruct HR as (t & s & SIM & EQa & EQb).
    eapply wsF_Seq_l; [symmetry; exact EQa |].
    eapply wsF_Seq_r; [| symmetry; exact EQb].
    apply tr_wsF, wsim_unfold, SIM.
  Qed.

End Mono.
