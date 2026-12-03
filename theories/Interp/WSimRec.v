(*|
==========================================
Recursion is monotone for the refinement
==========================================

[interp_mrec] ties a recursive knot with a [Guard] at each call.  The
simulation [wsim] of [Eq.WSim] is weak in [Step], so [interp_mrec] is
not monotone for it: related bodies may differ by silent steps, and a
recursion that only calls is, with guards alone, a tree that has no
transition at all.

[interp_mrecS] takes a [Step] at each call.  Then two related trees
whose calls are answered by related bodies are related.

The events of the trees are not angelic.
|*)

From Stdlib Require Import Program.Equality.

From Coinduction Require Import all.

From ExtLib Require Import
     Structures.Monad.

From ITree Require Import
     Basics.Basics
     Core.Subevent
     Indexed.Sum.

From CTree Require Import
     CTree
     Eq
     Eq.Main.Epsilon
     Eq.WBisim
     Eq.WSim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

(*|
The combinator
--------------
|*)
Definition interp_mrecS {D E B : Type -> Type}
  (ctx : D ~> ctree (D +' E) B) : ctree (D +' E) B ~> ctree E B :=
  fun R =>
    CTree.iter (fun t : ctree (D +' E) B R =>
      match observe t with
      | RetF r => Ret (inr r)
      | StuckF => Stuck
      | StepF t => Step (Ret (inl t))
      | GuardF t => Ret (inl t)
      | VisF (inl1 d) k => Step (Ret (inl (CTree.bind (ctx _ d) k)))
      | VisF (inr1 e) k => Vis e (fun x => Ret (inl (k x)))
      | BrF c k => Br c (fun x => Ret (inl (k x)))
      end).

Arguments interp_mrecS {D E B} ctx [T].

Definition mrecS {D E B : Type -> Type}
  (ctx : D ~> ctree (D +' E) B) : D ~> ctree E B :=
  fun R d => interp_mrecS ctx (ctx _ d).

Arguments mrecS {D E B} ctx [T].

Section Unfold.
  Context {D E B : Type -> Type} (ctx : D ~> ctree (D +' E) B).

  Definition _interp_mrecS {R : Type} (ot : ctreeF (D +' E) B R _) : ctree E B R :=
    match ot with
    | RetF r => Ret r
    | StuckF => Stuck
    | StepF t => Step (Guard (interp_mrecS ctx t))
    | GuardF t => Guard (interp_mrecS ctx t)
    | VisF e k =>
        match e with
        | inl1 d => Step (Guard (interp_mrecS ctx (CTree.bind (ctx _ d) k)))
        | inr1 e => Vis e (fun x => Guard (interp_mrecS ctx (k x)))
        end
    | BrF c k => Br c (fun x => Guard (interp_mrecS ctx (k x)))
    end.

  Lemma unfold_interp_mrecS R (t : ctree (D +' E) B R) :
    interp_mrecS ctx t ≅ _interp_mrecS (observe t).
  Proof.
    unfold interp_mrecS.
    rewrite unfold_iter.
    destruct observe; cbn.
    - rewrite bind_ret_l; reflexivity.
    - rewrite bind_stuck; reflexivity.
    - rewrite bind_step. rewrite bind_ret_l.
      step. constructor.
      step. constructor. reflexivity.
    - rewrite bind_ret_l; reflexivity.
    - destruct e; cbn.
      + rewrite bind_step. rewrite bind_ret_l.
        step. constructor.
        step. constructor. reflexivity.
      + rewrite bind_vis.
        step. constructor. intros.
        rewrite bind_ret_l.
        reflexivity.
    - rewrite bind_br.
      step. constructor. intros.
      rewrite bind_ret_l.
      reflexivity.
  Qed.

  #[global] Instance equ_interp_mrecS {R} :
    Proper (equ eq ==> equ eq) (@interp_mrecS _ _ _ ctx R).
  Proof.
    cbn.
    coinduction C CIH.
    intros t u H.
    rewrite !unfold_interp_mrecS.
    step in H. inv H; cbn.
    - reflexivity.
    - reflexivity.
    - constructor. now apply CIH.
    - constructor. step. constructor. now apply CIH.
    - destruct e.
      + constructor. step. constructor. apply CIH.
        upto_bind_eq. assumption.
      + constructor. intros. step. constructor. apply CIH. apply REL.
    - constructor. intros. step. constructor. apply CIH. apply REL.
  Qed.

  Lemma epsilon_interp_mrecS {X} :
    forall (t t' : ctree (D +' E) B X),
      epsilon t t' ->
      epsilon (interp_mrecS ctx t) (interp_mrecS ctx t').
  Proof.
    intros t t' H; red in H.
    rewrite (ctree_eta t), (ctree_eta t').
    genobs t ot. genobs t' ot'. clear t Heqot t' Heqot'.
    induction H.
    - constructor. rewrite H. reflexivity.
    - rewrite unfold_interp_mrecS. cbn.
      apply epsilon_br with (x := x).
      apply epsilon_guard.
      apply IHepsilon_.
    - rewrite unfold_interp_mrecS. cbn.
      apply epsilon_guard.
      apply IHepsilon_.
  Qed.

(*|
The transitions of a tree are transitions of its interpretation; a call
is a silent step to the body.
|*)
  Lemma trans_val_interp_mrecS {X} (t : ctree (D +' E) B X) u (v : X) :
    trans (val v) (Active t) u ->
    trans (val v) (Active (interp_mrecS ctx t)) (Active Stuck).
  Proof.
    intros TR. apply trans_val_epsilon in TR.
    apply epsilon_interp_mrecS in TR.
    eapply epsilon_trans; [exact TR |].
    rewrite unfold_interp_mrecS. cbn. apply trans_ret.
  Qed.

  Lemma trans_τ_interp_mrecS {X} (t t' : ctree (D +' E) B X) :
    trans τ (Active t) (Active t') ->
    trans τ (Active (interp_mrecS ctx t)) (Active (Guard (interp_mrecS ctx t'))).
  Proof.
    intros TR. apply trans_τ_epsilon in TR as (u & EPS & EQ).
    apply epsilon_interp_mrecS in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_interp_mrecS. cbn. rewrite EQ. apply trans_step.
  Qed.

  Lemma trans_ext_interp_mrecS {X Z} (t : ctree (D +' E) B X) (e : E Z) k :
    trans (ask (inr1 e)) (Active t) (Passive (inr1 e) k) ->
    trans (ask e) (Active (interp_mrecS ctx t))
      (Passive e (fun x => Guard (interp_mrecS ctx (k x)))).
  Proof.
    intros TR. apply trans_ask_epsilon in TR as (k' & EPS & EQ).
    apply epsilon_interp_mrecS in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_interp_mrecS. cbn.
    dependent destruction EQ.
    assert (EQP : Seq (Passive e (fun x => Guard (interp_mrecS ctx (k x))))
                    (Passive e (fun x => Guard (interp_mrecS ctx (k' x))))).
    { apply equ_Seq_passive. intros x. now rewrite (EQ x). }
    rewrite EQP. apply trans_ask.
  Qed.

  Lemma trans_call_interp_mrecS {X Z} (t : ctree (D +' E) B X) (d : D Z) k :
    trans (ask (inl1 d)) (Active t) (Passive (inl1 d) k) ->
    trans τ (Active (interp_mrecS ctx t))
      (Active (Guard (interp_mrecS ctx (CTree.bind (ctx _ d) k)))).
  Proof.
    intros TR. apply trans_ask_epsilon in TR as (k' & EPS & EQ).
    apply epsilon_interp_mrecS in EPS.
    eapply epsilon_trans; [exact EPS |].
    rewrite unfold_interp_mrecS. cbn.
    dependent destruction EQ.
    assert (EQA : Seq (Active (Guard (interp_mrecS ctx (CTree.bind (ctx _ d) k))))
                    (Active (Guard (interp_mrecS ctx (CTree.bind (ctx _ d) k'))))).
    { apply equ_Seq_active.
      assert (EB : CTree.bind (ctx _ d) k ≅ CTree.bind (ctx _ d) k')
        by (upto_bind_eq; intros x; apply EQ).
      now rewrite EB. }
    rewrite EQA. apply trans_step.
  Qed.

(*|
The transitions of an interpretation.
|*)
  Definition mrec_res {X} (l : @label E X) (t : ctree (D +' E) B X)
    (u : S E B X) : Prop :=
    (exists v, trans (val v) (Active t) (Active Stuck) /\
          l = val v /\ Seq u (Active Stuck))
    \/ (exists t', trans τ (Active t) (Active t') /\ l = τ /\
             sub u (Active (interp_mrecS ctx t')))
    \/ (exists Z (d : D Z) k, trans (ask (inl1 d)) (Active t) (Passive (inl1 d) k) /\
                        l = τ /\
                        sub u (Active (interp_mrecS ctx (CTree.bind (ctx _ d) k))))
    \/ (exists Z (e : E Z) k, trans (ask (inr1 e)) (Active t) (Passive (inr1 e) k) /\
                        l = ask e /\
                        Seq u (Passive e (fun x => Guard (interp_mrecS ctx (k x))))).

  Lemma mrec_res_sub {X} (l : @label E X) t1 t0 u :
    sub (Active t1) (Active t0) -> mrec_res l t1 u -> mrec_res l t0 u.
  Proof.
    intros SUB [(v & TR & ? & ?) | [(t' & TR & ? & ?)
                | [(Z & d & k & TR & ? & ?) | (Z & e & k & TR & ? & ?)]]].
    - left. exists v. auto.
    - right. left. exists t'. auto.
    - right. right. left. exists Z, d, k. auto.
    - right. right. right. exists Z, e, k. auto.
  Qed.

  Lemma mrec_head {X} (l : @label E X) (t : ctree (D +' E) B X) u :
    trans l (Active (interp_mrecS ctx t)) u ->
    match observe t with
    | GuardF _ | BrF _ _ => True
    | _ => mrec_res l t u
    end.
  Proof.
    intros TR. pose proof (ET := ctree_eta t).
    destruct (observe t) eqn:OBS; auto;
      rewrite unfold_interp_mrecS, OBS in TR; cbn in TR.
    - apply trans_ret_inv' in TR as [EQu ->].
      left. exists r. split; [rewrite ET; apply trans_ret | auto].
    - now apply trans_stuck_inv in TR.
    - apply trans_step_inv' in TR as [EQu ->].
      right. left. exists t0. split; [rewrite ET; apply trans_step |].
      split; [reflexivity |].
      eapply sub_trans; [apply sub_Seq, EQu | apply sub_guard_l].
    - destruct e.
      + apply trans_step_inv' in TR as [EQu ->].
        right. right. left. exists _, d, k.
        split; [rewrite ET; apply trans_ask |].
        split; [reflexivity |].
        eapply sub_trans; [apply sub_Seq, EQu | apply sub_guard_l].
      + apply trans_vis_inv' in TR as [EQu ->].
        right. right. right. exists _, e, k.
        split; [rewrite ET; apply trans_ask | auto].
  Qed.

  Lemma trans_interp_mrecS_inv_aux {X} (l : @label E X) a u :
    trans l a u ->
    forall T (t0 : ctree (D +' E) B X),
      a = Active T -> T ≅ interp_mrecS ctx t0 -> mrec_res l t0 u.
  Proof.
    intros TR. cbn in TR. induction TR; intros T t0 EA ET;
      inversion EA; subst; clear EA.
    - (* a branch *)
      assert (TR0 : trans l (Active (interp_mrecS ctx t0)) u)
        by (rewrite <- ET; eapply Transbr; eauto).
      pose proof (HD := mrec_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_interp_mrecS, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
      eapply mrec_res_sub with (t1 := Guard (k0 x)).
      + intros l' u' TR'. rewrite ETA. eapply trans_br.
        apply trans_guard_inv. exact TR'.
      + eapply IHTR; [reflexivity |].
        rewrite (unfold_interp_mrecS _ (Guard (k0 x))). cbn. rewrite H0. apply EQ.
    - (* a guard *)
      assert (TR0 : trans l (Active (interp_mrecS ctx t0)) u)
        by (rewrite <- ET; eapply Transguard; eauto).
      pose proof (HD := mrec_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_interp_mrecS, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
      eapply mrec_res_sub; [| eapply IHTR; [reflexivity | exact ET]].
      intros l' u' TR'. rewrite ETA. now apply trans_guard.
    - (* a step *)
      assert (TR0 : trans τ (Active (interp_mrecS ctx t0)) (Active u))
        by (rewrite <- ET; eapply Transstep; eauto).
      pose proof (HD := mrec_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_interp_mrecS, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
    - (* an event *)
      assert (TR0 : trans (ask e) (Active (interp_mrecS ctx t0)) (Passive e k))
        by (rewrite <- ET; eapply Transask; eauto).
      pose proof (HD := mrec_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_interp_mrecS, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
    - (* a value *)
      assert (TR0 : trans (val r) (Active (interp_mrecS ctx t0)) (Active u))
        by (rewrite <- ET; eapply Transval; eauto).
      pose proof (HD := mrec_head _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD;
        rewrite unfold_interp_mrecS, OBS in ET; cbn in ET; rewrite H in ET; inv_equ.
  Qed.

  Lemma trans_interp_mrecS_inv {X} (l : @label E X) (t : ctree (D +' E) B X) u :
    trans l (Active (interp_mrecS ctx t)) u -> mrec_res l t u.
  Proof.
    intros TR. eapply trans_interp_mrecS_inv_aux; [exact TR | reflexivity..].
  Qed.

  (* runs of a tree are runs of its interpretation, up to guards *)
  Lemma srun_interp_mrecS {X} (P : bool -> S (D +' E) B X -> Prop) :
    forall b a, srun (@no_ang (D +' E)) P b a ->
    forall s0, a = Active s0 ->
    srun (@no_ang E) (fun b' r => exists s1, P b' (Active s1) /\
                               sub (Active (interp_mrecS ctx s1)) r)
      b (Active (interp_mrecS ctx s0)).
  Proof.
    induction 1 as [b a p | b a a1 TR _ IH | b a Z e k AN _ _ _]; intros s0 ->.
    - apply sr_done. exists s0. split; [exact p | apply sub_refl].
    - destruct (trans_τ_inv TR) as (s' & EQ). inversion EQ; subst.
      eapply sr_tau; [apply trans_τ_interp_mrecS; exact TR |].
      eapply srun_start; [apply sub_guard_r | | | exact (IH _ eq_refl)].
      + intros (s1 & p & SUB). exists s1. split; [exact p |].
        eapply sub_trans; [exact SUB | apply sub_guard_r].
      + auto.
    - destruct AN.
  Qed.

End Unfold.

(*|
The theorem
-----------

[L1] relates the trees with calls, [L2] what remains.  A call is related
to calls only, and the bodies of two related calls are related, with
answers related by [L1]; an event that is not a call is related to such
events only, and [L1] and [L2] agree on them.  Calls are neither
out-of-memory nor undefined behaviour.
|*)
Section Mono.
  Context {D1 D2 E1 E2 B1 B2 : Type -> Type} {X Y : Type}.
  Variable L1 : lrel (D1 +' E1) (D2 +' E2) X Y.
  Variable L2 : lrel E1 E2 X Y.
  Variable oom1 : forall Z, (D1 +' E1) Z -> Prop.
  Variable ub1 : forall Z, (D2 +' E2) Z -> Prop.
  Variable oom2 : forall Z, E1 Z -> Prop.
  Variable ub2 : forall Z, E2 Z -> Prop.
  Variable ctx1 : D1 ~> ctree (D1 +' E1) B1.
  Variable ctx2 : D2 ~> ctree (D2 +' E2) B2.

  Abbreviation wsimL1 L :=
    (wsim L oom1 ub1 (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2))).
  Abbreviation wsim1 := (wsimL1 L1).
  Abbreviation wsF2 := (wsF L2 oom2 ub2 (@no_ang E1) (@no_ang E2)).

  Hypothesis H_ret : forall x y, RR L1 x y -> RR L2 x y.
  Hypothesis H_call : forall Z Z' (d : D1 Z) (f : (D2 +' E2) Z'),
      Rask L1 (inl1 d) f -> exists d', f = inl1 d'.
  Hypothesis H_ext : forall Z Z' (e : E1 Z) (f : (D2 +' E2) Z'),
      Rask L1 (inr1 e) f -> exists f', f = inr1 f' /\ Rask L2 e f'.
  Hypothesis H_rcv : forall Z Z' (e : E1 Z) (f : E2 Z') x y,
      Rrcv L1 (inr1 e) (inr1 f) x y <-> Rrcv L2 e f x y.
  Hypothesis H_body : forall Z Z' (d : D1 Z) (d' : D2 Z'),
      Rask L1 (inl1 d) (inl1 d') ->
      wsimL1 (upd_rel L1 (Rrcv L1 (inl1 d) (inl1 d')))
        (Active (ctx1 _ d)) (Active (ctx2 _ d')).
  Hypothesis H_oom_call : forall Z (d : D1 Z), ~ oom1 _ (inl1 d).
  Hypothesis H_oom : forall Z (e : E1 Z), oom1 _ (inr1 e) -> oom2 _ e.
  Hypothesis H_ub_call : forall Z (d : D2 Z), ~ ub1 _ (inl1 d).
  Hypothesis H_ub : forall Z (f : E2 Z), ub1 _ (inr1 f) -> ub2 _ f.

  Let I1 := @interp_mrecS _ _ _ ctx1 X.
  Let I2 := @interp_mrecS _ _ _ ctx2 Y.

  (* a source that can ask an event of [ub1] can ask one of [ub2] *)
  Lemma ub_now_mrec (s1 : ctree (D2 +' E2) B2 Y) r :
    ub_now ub1 (Active s1) ->
    sub (Active (I2 s1)) r ->
    ub_now ub2 r.
  Proof.
    intros (l & s2 & TR & UB) SUB.
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    destruct f as [d | f]; [now apply H_ub_call in UB |].
    eexists (ask f), _. split.
    - apply SUB. apply trans_ext_interp_mrecS. exact TR.
    - cbn. now apply H_ub.
  Qed.

  (* the continuations of two related events *)
  Lemma passive_inv {Z Z'} (e : (D1 +' E1) Z) (f : (D2 +' E2) Z')
    (k : Z -> ctree (D1 +' E1) B1 X) (g : Z' -> ctree (D2 +' E2) B2 Y) :
    wsim1 (Passive e k) (Passive f g) ->
    forall x, (exists y, Rrcv L1 e f x y) /\
         forall y, Rrcv L1 e f x y -> wsim1 (Active (k x)) (Active (g y)).
  Proof.
    intros SIM x. apply wsim_unfold in SIM.
    destruct SIM as [(_ & _ & _ & Kr)].
    destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
      as [UB | [(l' & s2 & TR & HL) ALL]].
    - now apply reaches_ub_passive in UB.
    - split.
      + apply trans_passive_inv' in TR as (y & _ & ->).
        dependent destruction HL. now exists y.
      + intros y HXY. apply (ALL (rcv f y) (Active (g y))); [apply trans_rcv |].
        now constructor.
  Qed.

  Definition mrec_rel (a : S E1 B1 X) (b : S E2 B2 Y) : Prop :=
    (exists (t0 : ctree (D1 +' E1) B1 X) (s0 : ctree (D2 +' E2) B2 Y),
        wsim1 (Active t0) (Active s0) /\
        sub a (Active (I1 t0)) /\ sub (Active (I2 s0)) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree (D1 +' E1) B1 X) (g : Z' -> ctree (D2 +' E2) B2 Y),
          (forall x, exists y, Rrcv L2 e f x y) /\
          (forall x y, Rrcv L2 e f x y -> wsim1 (Active (k x)) (Active (g y))) /\
          Seq a (Passive e (fun x => Guard (I1 (k x)))) /\
          Seq b (Passive f (fun y => Guard (I2 (g y))))).

  Lemma mrec_wsF :
    forall a b, wsF L1 oom1 ub1 (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2)) wsim1 a b ->
    forall (t0 : ctree (D1 +' E1) B1 X) (s0 : ctree (D2 +' E2) B2 Y),
    a = Active t0 -> b = Active s0 ->
    wsF2 mrec_rel (Active (I1 t0)) (Active (I2 s0)).
  Proof.
    apply (@wsF_ind' _ _ _ _ _ _ L1 oom1 ub1
             (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2)) wsim1
             (fun a b => forall (t0 : ctree (D1 +' E1) B1 X)
                          (s0 : ctree (D2 +' E2) B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  wsF2 mrec_rel (Active (I1 t0)) (Active (I2 s0)))).
    intros a b (Hτ & Hv & _ & _) t0 s0 -> ->.
    apply wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_interp_mrecS_inv in TR
        as [(v & _ & abs & _) | [(t' & TRt & _ & SUBu)
            | [(Z & d & k & TRa & _ & SUBu) | (Z & e & k & _ & abs & _)]]].
      + discriminate abs.
      + (* a silent step of the tree *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB). destruct p as [u0 | [[e w] | [w q]]].
        * apply sr_done. left. eapply ub_now_mrec; eauto.
        * apply sr_done. right. left. split; [exact e |].
          left. exists t', s1. auto.
        * apply sr_done. right. right.
          eapply wsF_sub_l; [exact SUBu |]. eapply wsF_sub_r; [| exact SUB].
          exact (q t' s1 eq_refl eq_refl).
      + (* a call *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (ask (inl1 d)) (Passive (inl1 d) k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (l' & s2 & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_mrec; eauto.
        * now apply H_oom_call in OOM.
        * dependent destruction HL. rename HR into HA.
          destruct (H_call _ _ _ _ HA) as (d' & ->).
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          apply (wsim_Seq_r EQ) in SIM.
          pose proof (HK := passive_inv _ _ _ _ SIM).
          assert (SIMB : wsim1 (Active (CTree.bind (ctx1 _ d) k))
                           (Active (CTree.bind (ctx2 _ d') g))).
          { eapply wsim_bind with (SS := Rrcv L1 (inl1 d) (inl1 d'));
              [| now apply H_body].
            intros x y HXY. now apply (HK x). }
          eapply sr_tau;
            [apply SUB; apply trans_call_interp_mrecS; exact TR' |].
          apply sr_done. right. left. split; [reflexivity |].
          left. exists (CTree.bind (ctx1 _ d) k), (CTree.bind (ctx2 _ d') g).
          split; [exact SIMB | split; [exact SUBu | apply sub_guard_r]].
      + discriminate abs.
    - intros l u NT NR NA TR. apply trans_interp_mrecS_inv in TR
        as [(v & TRv & -> & EQu) | [(t' & _ & abs & _)
            | [(Z & d & k & _ & abs & _) | (Z & e & k & TRa & -> & EQu)]]].
      + (* a value *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (val v) (Active Stuck) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRv)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [[] | (l' & s2 & TR' & HL & _ & _)]].
        * apply sr_done. left. eapply ub_now_mrec; eauto.
        * apply sr_done. right. right. dependent destruction HL.
          exists (val y), (Active Stuck).
          split; [| split; [| split]].
          -- apply SUB. eapply trans_val_interp_mrecS; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- left. exists Stuck, Stuck.
             split; [| split].
             ++ apply wsim_is_stuck. intros l0 u0 T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite EQu in T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. unfold I2 in T.
                rewrite unfold_interp_mrecS in T. cbn in T.
                now apply trans_stuck_inv in T.
      + now elim NT.
      + now elim NT.
      + (* an event that is not a call *)
        eapply srun_bind;
          [eapply (srun_interp_mrecS ctx2);
           [exact (Hv (ask (inr1 e)) (Passive (inr1 e) k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [OOM | (l' & s2 & TR' & HL & _ & SIM)]].
        * apply sr_done. left. eapply ub_now_mrec; eauto.
        * apply sr_done. right. left. cbn. now apply H_oom.
        * dependent destruction HL. rename HR into HA.
          destruct (H_ext _ _ _ _ HA) as (f' & -> & HA').
          destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
          apply (wsim_Seq_r EQ) in SIM.
          pose proof (HK := passive_inv _ _ _ _ SIM).
          apply sr_done. right. right.
          exists (ask f'), (Passive f' (fun y => Guard (I2 (g y)))).
          split; [| split; [| split]].
          -- apply SUB. apply trans_ext_interp_mrecS. exact TR'.
          -- now constructor.
          -- exact (fun F : False => F).
          -- right. exists _, _, e, f', k, g.
             split; [| split; [| split; [exact EQu | reflexivity]]].
             ++ intros x. destruct (HK x) as [(y & HY) _].
                exists y. now apply H_rcv.
             ++ intros x y HXY. apply (HK x). now apply H_rcv.
    - intros Z0 e0 k0 [].
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsim_interp_mrecS
    (t : ctree (D1 +' E1) B1 X) (s : ctree (D2 +' E2) B2 Y) :
    wsim1 (Active t) (Active s) ->
    wsim L2 oom2 ub2 (@no_ang E1) (@no_ang E2)
      (Active (interp_mrecS ctx1 t)) (Active (interp_mrecS ctx2 s)).
  Proof.
    intros SIM.
    assert (HR : mrec_rel (Active (I1 t)) (Active (I2 s))).
    { left. exists t, s. repeat split; auto using sub_refl. }
    revert HR. fold I1 I2.
    generalize (Active (I1 t)) as a, (Active (I2 s)) as b.
    clear t s SIM. unfold wsim at 1. coinduction R CIH.
    intros a b HR. cbn.
    eapply wsF_mono with (R := mrec_rel); [intros ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & SIM & SUBa & SUBb)
                   | (Z & Z' & e & f & k & g & EX & ALL & EQa & EQb)].
    - eapply wsF_sub_l; [exact SUBa |]. eapply wsF_sub_r; [| exact SUBb].
      eapply mrec_wsF; [apply wsim_unfold, SIM | reflexivity..].
    - eapply wsF_Seq_l; [symmetry; exact EQa |].
      eapply wsF_Seq_r; [| symmetry; exact EQb].
      apply wsF_step. split; [| split; [| split]].
      + intros t' TR. apply trans_passive_inv' in TR as (x & _ & abs).
        discriminate abs.
      + intros l t' NT NR NA TR. apply trans_passive_inv' in TR as (x & _ & ->).
        now elim NR.
      + intros Z0 e0 k0 [].
      + intros l t' RCV TR. apply trans_passive_inv' in TR as (x & EQ & ->).
        right. split.
        * destruct (EX x) as (y & HY).
          exists (rcv f y), (Active (Guard (I2 (g y)))).
          split; [apply (trans_rcv f (fun y => Guard (I2 (g y)))) | now constructor].
        * intros l' s2 T HL. apply trans_passive_inv' in T as (y & EQ' & ->).
          dependent destruction HL.
          left. exists (k x), (g y).
          split; [now apply ALL | split].
          -- eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
          -- eapply sub_trans; [apply sub_guard_r | apply sub_Seq; symmetry; exact EQ'].
  Qed.

End Mono.

(*|
Related calls unfold to related trees.
|*)
Section MonoRec.
  Context {D1 D2 E1 E2 B1 B2 : Type -> Type}.
  Variable Rc : forall [A B], D1 A -> D2 B -> Prop.
  Variable Ra : forall [A B], D1 A -> D2 B -> A -> B -> Prop.
  Variable Re : forall [A B], E1 A -> E2 B -> Prop.
  Variable Rv : forall [A B], E1 A -> E2 B -> A -> B -> Prop.
  Variable oom : forall Z, E1 Z -> Prop.
  Variable ub : forall Z, E2 Z -> Prop.
  Variable ctx1 : D1 ~> ctree (D1 +' E1) B1.
  Variable ctx2 : D2 ~> ctree (D2 +' E2) B2.

  (* the relations of the trees with calls *)
  Definition sum_ask [A B] (e : (D1 +' E1) A) (f : (D2 +' E2) B) : Prop :=
    match e, f with
    | inl1 d, inl1 d' => Rc d d'
    | inr1 e, inr1 f => Re e f
    | _, _ => False
    end.

  Definition sum_rcv [A B] (e : (D1 +' E1) A) (f : (D2 +' E2) B) : A -> B -> Prop :=
    match e, f with
    | inl1 d, inl1 d' => Ra d d'
    | inr1 e, inr1 f => Rv e f
    | _, _ => fun _ _ => False
    end.

  Definition sum_lrel {X Y} (RR : rel X Y) : lrel (D1 +' E1) (D2 +' E2) X Y :=
    {| RR := RR; Rask := sum_ask; Rrcv := sum_rcv |}.

  Definition ext_lrel {X Y} (RR : rel X Y) : lrel E1 E2 X Y :=
    {| RR := RR; Rask := Re; Rrcv := Rv |}.

  Definition ext_oom : forall Z, (D1 +' E1) Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => oom _ e end.

  Definition ext_ub : forall Z, (D2 +' E2) Z -> Prop :=
    fun Z e => match e with inl1 _ => False | inr1 e => ub _ e end.

  Hypothesis H_body : forall A B (d : D1 A) (d' : D2 B),
      Rc d d' ->
      wsim (sum_lrel (Ra d d')) ext_oom ext_ub
        (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2))
        (Active (ctx1 _ d)) (Active (ctx2 _ d')).

  Theorem wsim_interp_mrecS_sum {X Y} (RR : rel X Y)
    (t : ctree (D1 +' E1) B1 X) (s : ctree (D2 +' E2) B2 Y) :
    wsim (sum_lrel RR) ext_oom ext_ub
      (@no_ang (D1 +' E1)) (@no_ang (D2 +' E2)) (Active t) (Active s) ->
    wsim (ext_lrel RR) oom ub (@no_ang E1) (@no_ang E2)
      (Active (interp_mrecS ctx1 t)) (Active (interp_mrecS ctx2 s)).
  Proof.
    apply wsim_interp_mrecS; cbn; auto.
    - intros Z Z' d [d' | f] H; [now exists d' | destruct H].
    - intros Z Z' e [d' | f] H; [destruct H | now exists f].
  Qed.

  Theorem wsim_mrecS A B (d : D1 A) (d' : D2 B) :
    Rc d d' ->
    wsim (ext_lrel (Ra d d')) oom ub (@no_ang E1) (@no_ang E2)
      (Active (mrecS ctx1 d)) (Active (mrecS ctx2 d')).
  Proof. intros HC. apply wsim_interp_mrecS_sum, H_body, HC. Qed.

End MonoRec.
