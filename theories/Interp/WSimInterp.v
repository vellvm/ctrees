(*|
=============================================
Interpretation is monotone for the refinement
=============================================

The simulation [wsim] of [Eq.WSim] is weak in [Step], so interpretation
with arbitrary handlers is not monotone for it: a handler that returns
without a step turns a visible loop into a silent one that has no
transition at all.  Here handlers take a step after each event
([stepping]); then two related trees interpreted by related handlers are
related.
|*)

From Stdlib Require Import Program.Equality.

From Coinduction Require Import all.

From ExtLib Require Import
     Structures.Monad.

From ITree Require Import
     Core.Subevent
     Events.State
     CategoryOps.
Import Basics.Monads.

From CTree Require Import
     CTree
     Fold
     FoldCTree
     FoldStateT
     Eq
     Eq.Main.Epsilon
     Eq.WBisim
     Eq.WSim.

Import CoindNotations.
Import CTree.
Import CTreeNotations.

(* a handler that takes a step after each event *)
Definition stepping {E F C St} (h : E ~> stateT St (ctree F C)) :
  E ~> stateT St (ctree F C) :=
  fun T e σ => CTree.bind (h T e σ) (fun x : St * T => Step (Ret x)).

Section Inv.
  Context {E F B C : Type -> Type} {X St : Type} `{HasB : B -< C}.
  Variable h0 : E ~> stateT St (ctree F C).
  Let h := stepping h0.

  (* what follows the handler of an event *)
  Definition kstep {Z} (k : Z -> ctree E B X) : St * Z -> ctree F C (St * X) :=
    fun sx => Step (Guard (interp_state h (k (snd sx)) (fst sx))).

  Lemma stepping_bind {Z} (e : E Z) (k : Z -> ctree E B X) σ :
    (h _ e σ >>= fun sx => Guard (interp_state h (k (snd sx)) (fst sx)))
      ≅ h0 _ e σ >>= kstep k.
  Proof.
    unfold h, stepping. rewrite bind_bind.
    setoid_rewrite bind_step. setoid_rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma interp_stepping_vis {Z} (e : E Z) (k : Z -> ctree E B X) σ :
    interp_state h (Vis e k) σ ≅ h0 _ e σ >>= kstep k.
  Proof. rewrite interp_state_vis. apply stepping_bind. Qed.

  (* the transitions of an interpreted tree *)
  Definition inv_res (l : @label F (St * X)) (t : ctree E B X) (σ : St)
    (u : S F C (St * X)) : Prop :=
    (exists v, trans (val v) (Active t) (Active Stuck) /\
          l = val (σ, v) /\ Seq u (Active Stuck))
    \/ (exists t', trans τ (Active t) (Active t') /\ l = τ /\
             sub u (Active (interp_state h t' σ)))
    \/ (exists Z (e : E Z) k, trans (ask e) (Active t) (Passive e k) /\
                        trans l (Active (h0 _ e σ >>= kstep k)) u).

  Lemma inv_res_sub l t1 t0 σ u :
    sub (Active t1) (Active t0) -> inv_res l t1 σ u -> inv_res l t0 σ u.
  Proof.
    intros SUB [(v & TR & ? & ?) | [(t' & TR & ? & ?) | (Z & e & k & TR & ?)]].
    - left. exists v. auto.
    - right. left. exists t'. auto.
    - right. right. exists Z, e, k. auto.
  Qed.

  Lemma inv_head l t σ u :
    trans l (Active (interp_state h t σ)) u ->
    match observe t with
    | GuardF _ | BrF _ _ => True
    | _ => inv_res l t σ u
    end.
  Proof.
    intros TR. pose proof (ET := ctree_eta t).
    destruct (observe t) eqn:OBS; auto; rewrite ET in TR.
    - rewrite interp_state_ret in TR. apply trans_ret_inv' in TR as [EQu ->].
      left. exists r. split; [rewrite ET; apply trans_ret | auto].
    - rewrite interp_state_stuck in TR. now apply trans_stuck_inv in TR.
    - rewrite interp_state_step in TR. apply trans_step_inv' in TR as [EQu ->].
      right. left. exists t0. split; [rewrite ET; apply trans_step |].
      split; [reflexivity |].
      eapply sub_trans; [apply sub_Seq, EQu | apply sub_guard_l].
    - rewrite interp_stepping_vis in TR.
      right. right. exists _, e, k. split; [rewrite ET; apply trans_ask | exact TR].
  Qed.

  Lemma trans_interp_stepping_inv_aux l a u σ :
    trans l a u ->
    forall T t0, a = Active T -> T ≅ interp_state h t0 σ -> inv_res l t0 σ u.
  Proof.
    intros TR. cbn in TR. induction TR; intros T t0 EA ET;
      inversion EA; subst; clear EA.
    - (* a branch *)
      assert (TR0 : trans l (Active (interp_state h t0 σ)) u)
        by (rewrite <- ET; eapply Transbr; eauto).
      pose proof (HD := inv_head _ _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD; rewrite ETA in ET.
      + rewrite interp_state_guard, H in ET. inv_equ.
      + rewrite interp_state_br in ET. cbn in ET. rewrite bind_branch, H in ET. inv_equ.
        eapply inv_res_sub with (t1 := Guard (k0 x)).
        * intros l' u' TR'. rewrite ETA. eapply trans_br.
          apply trans_guard_inv. exact TR'.
        * eapply IHTR; [reflexivity |].
          rewrite interp_state_guard, H0. apply EQ.
    - (* a guard *)
      assert (TR0 : trans l (Active (interp_state h t0 σ)) u)
        by (rewrite <- ET; eapply Transguard; eauto).
      pose proof (HD := inv_head _ _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD; rewrite ETA in ET.
      + rewrite interp_state_guard, H in ET. inv_equ.
        eapply inv_res_sub; [| eapply IHTR; [reflexivity | exact ET]].
        intros l' u' TR'. rewrite ETA. now apply trans_guard.
      + rewrite interp_state_br in ET. cbn in ET. rewrite bind_branch, H in ET. inv_equ.
    - (* a step *)
      assert (TR0 : trans τ (Active (interp_state h t0 σ)) (Active u))
        by (rewrite <- ET; eapply Transstep; eauto).
      pose proof (HD := inv_head _ _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD; rewrite ETA in ET.
      + rewrite interp_state_guard, H in ET. inv_equ.
      + rewrite interp_state_br in ET. cbn in ET. rewrite bind_branch, H in ET. inv_equ.
    - (* an event *)
      assert (TR0 : trans (ask e) (Active (interp_state h t0 σ)) (Passive e k))
        by (rewrite <- ET; eapply Transask; eauto).
      pose proof (HD := inv_head _ _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD; rewrite ETA in ET.
      + rewrite interp_state_guard, H in ET. inv_equ.
      + rewrite interp_state_br in ET. cbn in ET. rewrite bind_branch, H in ET. inv_equ.
    - (* a value *)
      assert (TR0 : trans (val r) (Active (interp_state h t0 σ)) (Active u))
        by (rewrite <- ET; eapply Transval; eauto).
      pose proof (HD := inv_head _ _ _ _ TR0). pose proof (ETA := ctree_eta t0).
      destruct (observe t0) eqn:OBS; try exact HD; rewrite ETA in ET.
      + rewrite interp_state_guard, H in ET. inv_equ.
      + rewrite interp_state_br in ET. cbn in ET. rewrite bind_branch, H in ET. inv_equ.
  Qed.

  Lemma trans_interp_stepping_inv l (t : ctree E B X) σ u :
    trans l (Active (interp_state h t σ)) u -> inv_res l t σ u.
  Proof.
    intros TR. eapply trans_interp_stepping_inv_aux; [exact TR | reflexivity..].
  Qed.

End Inv.

(*|
Silent runs of a tree are silent runs of its interpretation, up to the
guards that interpretation adds.
|*)
Section Src.
  Context {E F B C : Type -> Type} {X St : Type} `{HasB : B -< C}.
  Variable h : E ~> stateT St (ctree F C).

  Lemma taus_interp_state (s0 : ctree E B X) a σ :
    taus (Active s0) a -> forall s1, a = Active s1 ->
    exists r, taus (Active (interp_state h s0 σ)) r /\
         sub (Active (interp_state h s1 σ)) r.
  Proof.
    intros TS. remember (Active s0) as a0 eqn:E0. revert s0 E0.
    induction TS as [a | a b c TR TS IH]; intros s0 -> s1 E1.
    - inversion E1; subst. eexists. split; [constructor | apply sub_refl].
    - destruct (trans_τ_inv TR) as (s' & EQ). inversion EQ; subst.
      destruct (IH _ eq_refl s1 eq_refl) as (r & TSr & SUBr).
      assert (TRi : trans τ (Active (interp_state h s0 σ))
                      (Active (Guard (interp_state h t σ))))
        by now apply trans_τ_interp_state.
      destruct (taus_sub (@sub_guard_r _ _ _ (interp_state h t σ)) TSr) as (r' & TSr' & SUB').
      exists r'. split; [eapply taus_step; eauto | eapply sub_trans; eauto].
  Qed.

  Lemma tausp_interp_state (s0 s1 : ctree E B X) σ :
    tausp (Active s0) (Active s1) ->
    exists r, tausp (Active (interp_state h s0 σ)) r /\
         sub (Active (interp_state h s1 σ)) r.
  Proof.
    intros (a & TR & TS).
    destruct (trans_τ_inv TR) as (s' & EQ). inversion EQ; subst.
    destruct (taus_interp_state _ _ σ TS _ eq_refl) as (r & TSr & SUBr).
    assert (TRi : trans τ (Active (interp_state h s0 σ))
                    (Active (Guard (interp_state h t σ))))
      by now apply trans_τ_interp_state.
    destruct (taus_sub (@sub_guard_r _ _ _ (interp_state h t σ)) TSr) as (r' & TSr' & SUB').
    exists r'. split; [exists (Active (Guard (interp_state h t σ))); auto |].
    eapply sub_trans; eauto.
  Qed.

End Src.

(*|
The theorem.  [L1], [oom1] and [ub1] are about the events that are
interpreted, [L2], [oom2] and [ub2] about those that remain.  Handlers
are related on related events and related states; their answers are
related states and answers related by [L1].  An event of [oom1] is
handled by a tree that can only run out of memory, an event of [ub1] by
one that reaches [ub2].
|*)
Section Mono.
  Context {E1 E2 F1 F2 B1 B2 C1 C2 : Type -> Type} {X Y St1 St2 : Type}
    `{HasB1 : B1 -< C1} `{HasB2 : B2 -< C2}.
  Variable L1 : lrel E1 E2 X Y.
  Variable L2 : lrel F1 F2 (St1 * X) (St2 * Y).
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, E2 Z -> Prop.
  Variable oom2 : forall Z, F1 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable Rs : St1 -> St2 -> Prop.
  Variable h1 : E1 ~> stateT St1 (ctree F1 C1).
  Variable h2 : E2 ~> stateT St2 (ctree F2 C2).

  Definition ans_rel {Z Z'} (e : E1 Z) (f : E2 Z') : rel (St1 * Z) (St2 * Z') :=
    fun sx sy => Rs (fst sx) (fst sy) /\ Rrcv L1 e f (snd sx) (snd sy).

  Hypothesis H_ret : forall x y σ σ',
      RR L1 x y -> Rs σ σ' -> RR L2 (σ, x) (σ', y).
  Hypothesis H_h : forall Z Z' (e : E1 Z) (f : E2 Z') σ σ',
      Rask L1 e f -> Rs σ σ' ->
      wsim (upd_rel L2 (ans_rel e f)) oom2 ub2
        (Active (h1 _ e σ)) (Active (h2 _ f σ')).
  Hypothesis H_oom : forall Z (e : E1 Z) σ,
      oom1 _ e -> ooms oom2 (Active (h1 _ e σ)).
  Hypothesis H_ub : forall Z (f : E2 Z) σ',
      ub1 _ f -> reaches_ub ub2 (Active (h2 _ f σ')).

  Let h1' := stepping h1.
  Let h2' := stepping h2.

  Lemma sub_ask_interp {Z} (f : E2 Z) g (s1 : ctree E2 B2 Y) σ' :
    trans (ask f) (Active s1) (Passive f g) ->
    sub (Active (h2 _ f σ' >>= kstep h2 g)) (Active (interp_state h2' s1 σ')).
  Proof.
    intros TR l u TRh.
    eapply trans_ask_interp_state with (h := h2') (st := σ') in TR.
    eapply epsilon_trans; [exact TR |]. rewrite <- stepping_bind in TRh.
    exact TRh.
  Qed.

  Lemma reaches_ub_interp (s0 : ctree E2 B2 Y) σ' :
    reaches_ub ub1 (Active s0) ->
    reaches_ub ub2 (Active (interp_state h2' s0 σ')).
  Proof.
    intros (s1 & l & s2 & TS & TR & UB).
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (taus_active TS) as (s1c & ->).
    destruct (taus_interp_state h2' _ _ σ' TS _ eq_refl) as (r & TSr & SUBr).
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    eapply reaches_ub_taus; [exact TSr |].
    eapply reaches_ub_sub; [exact SUBr |].
    eapply reaches_ub_sub; [exact (sub_ask_interp f g s1c σ' TR) |].
    change (reaches_ub ub2 (bindS (Active (h2 _ f σ')) (kstep h2 g))).
    apply reaches_ub_bindS, H_ub, UB.
  Qed.

  (* interpretations of related trees, possibly inside two related handlers *)
  Definition interp_rel (a : S F1 C1 (St1 * X)) (b : S F2 C2 (St2 * Y)) : Prop :=
    (exists (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y) σ σ',
        wsim L1 oom1 ub1 (Active t0) (Active s0) /\ Rs σ σ' /\
        sub a (Active (interp_state h1' t0 σ)) /\
        sub (Active (interp_state h2' s0 σ')) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) p q,
          (forall x y, Rrcv L1 e f x y ->
                  wsim L1 oom1 ub1 (Active (k x)) (Active (g y))) /\
          wsim (upd_rel L2 (ans_rel e f)) oom2 ub2 p q /\
          Seq a (bindS p (kstep h1 k)) /\ Seq b (bindS q (kstep h2 g))).

  (* inside the handlers *)
  Lemma interp_bind Z Z' (e : E1 Z) (f : E2 Z')
    (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) :
    (forall x y, Rrcv L1 e f x y ->
            wsim L1 oom1 ub1 (Active (k x)) (Active (g y))) ->
    forall p q, wsim (upd_rel L2 (ans_rel e f)) oom2 ub2 p q ->
           wsF L2 oom2 ub2 interp_rel (bindS p (kstep h1 k)) (bindS q (kstep h2 g)).
  Proof.
    intros HK p q SIM.
    eapply wsF_mono; [| eapply wsF_bind with (R0 := interp_rel);
                        [| apply wsim_unfold, SIM]].
    - intros a b [(st & ss & SIMp & EQ & EQ') | HR]; [| exact HR].
      right. exists Z, Z', e, f, k, g, st, ss. auto.
    - intros sx sy [HS HA]. apply wsF_step.
      + intros u TR. apply trans_step_inv' in TR as [EQ _]. right. left.
        exists (Active (Guard (interp_state h2' (g (snd sy)) (fst sy)))). split.
        * eexists. split; [apply trans_step | constructor].
        * right. left. exists (k (snd sx)), (g (snd sy)), (fst sx), (fst sy).
          split; [apply HK, HA | split; [exact HS | split]].
          -- eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
          -- apply sub_guard_r.
      + intros l u NT NR TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
      + intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* at an interpreted tree *)
  Lemma interp_wsF :
    forall a b, wsF L1 oom1 ub1 (wsim L1 oom1 ub1) a b ->
    forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
    a = Active t0 -> b = Active s0 ->
    forall σ σ', Rs σ σ' ->
    wsF L2 oom2 ub2 interp_rel
      (Active (interp_state h1' t0 σ)) (Active (interp_state h2' s0 σ')).
  Proof.
    fix IH 3. intros a b [Hτ Hv Hr] t0 s0 -> -> σ σ' HRs.
    (* the tree asks an event: its handler runs *)
    assert (DC : forall Z (e : E1 Z) k,
               trans (ask e) (Active t0) (Passive e k) ->
               wsF L2 oom2 ub2 interp_rel
                 (Active (h1 _ e σ >>= kstep h1 k))
                 (Active (interp_state h2' s0 σ'))).
    { intros Z e k TRa.
      destruct (Hv (ask e) (Passive e k) ltac:(discriminate)
                  (fun F : False => F) TRa)
        as [UB | [OOM | (l' & s1 & s2 & TS & TR' & HL & SIM)]].
      - apply wsF_ub. now apply reaches_ub_interp.
      - apply wsF_ooms.
        change (ooms oom2 (bindS (Active (h1 _ e σ)) (kstep h1 k))).
        apply ooms_bindS, H_oom, OOM.
      - dependent destruction HL. rename HR into HA.
        destruct (taus_active TS) as (s1c & ->).
        destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
        apply (wsim_Seq_r EQ) in SIM.
        assert (HK : forall x y, Rrcv L1 e f x y ->
                            wsim L1 oom1 ub1 (Active (k x)) (Active (g y))).
        { intros x y HXY. apply wsim_unfold in SIM. destruct SIM as [_ _ Kr].
          destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
            as [UB | [_ ALL]].
          - now apply reaches_ub_passive in UB.
          - apply (ALL (rcv f y) (Active (g y))); [apply trans_rcv |].
            now constructor. }
        destruct (taus_interp_state h2' _ _ σ' TS _ eq_refl) as (r & TSr & SUBr).
        eapply wsF_taus_r; [| exact TSr].
        eapply wsF_sub_r;
          [| eapply sub_trans; [exact (sub_ask_interp f g s1c σ' TR') | exact SUBr]].
        apply (interp_bind _ _ e f k g HK
                 (Active (h1 _ e σ)) (Active (h2 _ f σ'))).
        now apply H_h. }
    apply wsF_step.
    - intros u TR. apply trans_interp_stepping_inv in TR
        as [(v & _ & abs & _) | [(t' & TRt & _ & SUBu) | (Z & e & k & TRa & TRh)]].
      + discriminate abs.
      + destruct (Hτ (Active t') TRt) as [UB | [(s' & TP & SIM') | H]].
        * left. now apply reaches_ub_interp.
        * right. left. destruct (tausp_active TP) as (s'c & ->).
          destruct (tausp_interp_state h2' _ _ σ' TP) as (r & TPr & SUBr).
          exists r. split; [exact TPr |].
          left. exists t', s'c, σ, σ'. auto.
        * right. right. eapply wsF_sub_l; [exact SUBu |].
          exact (IH _ _ H t' s0 eq_refl eq_refl σ σ' HRs).
      + destruct (DC Z e k TRa) as [Dτ _ _]. exact (Dτ u TRh).
    - intros l u NT NR TR. apply trans_interp_stepping_inv in TR
        as [(v & TRv & -> & EQu) | [(t' & _ & abs & _) | (Z & e & k & TRa & TRh)]].
      + destruct (Hv (val v) (Active Stuck) ltac:(discriminate)
                    (fun F : False => F) TRv)
          as [UB | [[] | (l' & s1 & s2 & TS & TR' & HL & _)]].
        * left. now apply reaches_ub_interp.
        * right. right. dependent destruction HL.
          destruct (taus_active TS) as (s1c & ->).
          destruct (taus_interp_state h2' _ _ σ' TS _ eq_refl) as (r & TSr & SUBr).
          pose proof (EQ2 := trans_val_inv' TR'). rewrite EQ2 in TR'.
          exists (val (σ', y)), r, (Active Stuck).
          split; [exact TSr | split; [| split]].
          -- apply SUBr. eapply trans_val_interp_state; exact TR'.
          -- constructor. now apply H_ret.
          -- left. exists Stuck, Stuck, σ, σ'.
             split; [| split; [exact HRs | split]].
             ++ apply wsim_is_stuck. intros l0 u0 T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite EQu in T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite interp_state_stuck in T.
                now apply trans_stuck_inv in T.
      + now elim NT.
      + destruct (DC Z e k TRa) as [_ Dv _]. exact (Dv l u NT NR TRh).
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsim_interp_state (t : ctree E1 B1 X) (s : ctree E2 B2 Y) σ σ' :
    wsim L1 oom1 ub1 (Active t) (Active s) -> Rs σ σ' ->
    wsim L2 oom2 ub2
      (Active (interp_state (stepping h1) t σ))
      (Active (interp_state (stepping h2) s σ')).
  Proof.
    intros SIM HRs.
    assert (HR : interp_rel (Active (interp_state h1' t σ))
                   (Active (interp_state h2' s σ'))).
    { left. exists t, s, σ, σ'. repeat split; auto using sub_refl. }
    revert HR. fold h1' h2'.
    generalize (Active (interp_state h1' t σ)) as a,
               (Active (interp_state h2' s σ')) as b.
    clear t s σ σ' SIM HRs. unfold wsim at 1. coinduction R CIH.
    intros a b HR. cbn.
    eapply wsF_mono with (R := interp_rel); [intros ? ? ?; now apply CIH |].
    destruct HR as [(t0 & s0 & σ & σ' & SIM & HRs & SUBa & SUBb)
                   | (Z & Z' & e & f & k & g & p & q & HK & SIMp & EQa & EQb)].
    - eapply wsF_sub_l; [exact SUBa |]. eapply wsF_sub_r; [| exact SUBb].
      eapply interp_wsF; [apply wsim_unfold, SIM | reflexivity.. | exact HRs].
    - eapply wsF_Seq_l; [symmetry; exact EQa |].
      eapply wsF_Seq_r; [| symmetry; exact EQb].
      now apply interp_bind with (e := e) (f := f).
  Qed.

End Mono.
