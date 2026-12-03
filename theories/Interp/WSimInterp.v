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

The events that are interpreted are not angelic; those that remain may
be, so a handler may ask angelic events.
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
Runs of a tree are runs of its interpretation, up to the guards that
interpretation adds.
|*)
Section Src.
  Context {E F B C : Type -> Type} {X St : Type} `{HasB : B -< C}.
  Variable h : E ~> stateT St (ctree F C).
  Variable ang : forall Z, F Z -> Prop.

  Lemma srun_interp_state (P : bool -> S E B X -> Prop) σ :
    forall b a, srun (@no_ang E) P b a ->
    forall s0, a = Active s0 ->
    srun ang (fun b' r => exists s1, P b' (Active s1) /\
                               sub (Active (interp_state h s1 σ)) r)
      b (Active (interp_state h s0 σ)).
  Proof.
    induction 1 as [b a p | b a a1 TR _ IH | b a Z e k AN _ _ _]; intros s0 ->.
    - apply sr_done. exists s0. split; [exact p | apply sub_refl].
    - destruct (trans_τ_inv TR) as (s' & EQ). inversion EQ; subst.
      eapply sr_tau; [apply trans_τ_interp_state; exact TR |].
      eapply srun_start; [apply sub_guard_r | | | exact (IH _ eq_refl)].
      + intros (s1 & p & SUB). exists s1. split; [exact p |].
        eapply sub_trans; [exact SUB | apply sub_guard_r].
      + auto.
    - destruct AN.
  Qed.

End Src.

(*|
The theorem.  [L1], [oom1] and [ub1] are about the events that are
interpreted, [L2], [oom2], [ub2] and the angelic events [angt2], [angs2]
about those that remain.  Handlers are related on related events and
related states; their answers are related states and answers related by
[L1].  An event of [oom1] is handled by a tree that can only run out of
memory, an event of [ub1] by one that reaches [ub2].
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
  Variable angt2 : forall Z, F1 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable Rs : St1 -> St2 -> Prop.
  Variable h1 : E1 ~> stateT St1 (ctree F1 C1).
  Variable h2 : E2 ~> stateT St2 (ctree F2 C2).

  Abbreviation wsim1 := (wsim L1 oom1 ub1 (@no_ang E1) (@no_ang E2)).
  Abbreviation wsF2 := (wsF L2 oom2 ub2 angt2 angs2).

  Definition ans_rel {Z Z'} (e : E1 Z) (f : E2 Z') : rel (St1 * Z) (St2 * Z') :=
    fun sx sy => Rs (fst sx) (fst sy) /\ Rrcv L1 e f (snd sx) (snd sy).

  Hypothesis H_ret : forall x y σ σ',
      RR L1 x y -> Rs σ σ' -> RR L2 (σ, x) (σ', y).
  Hypothesis H_h : forall Z Z' (e : E1 Z) (f : E2 Z') σ σ',
      Rask L1 e f -> Rs σ σ' ->
      wsim (upd_rel L2 (ans_rel e f)) oom2 ub2 angt2 angs2
        (Active (h1 _ e σ)) (Active (h2 _ f σ')).
  Hypothesis H_oom : forall Z (e : E1 Z) σ,
      oom1 _ e -> ooms oom2 angt2 (Active (h1 _ e σ)).
  Hypothesis H_ub : forall Z (f : E2 Z) σ',
      ub1 _ f -> reaches_ub ub2 angs2 (Active (h2 _ f σ')).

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

  (* a source that can ask an event of [ub1] reaches [ub2] *)
  Lemma ub_now_interp (s1 : ctree E2 B2 Y) σ' r :
    ub_now ub1 (Active s1) ->
    sub (Active (interp_state h2' s1 σ')) r ->
    reaches_ub ub2 angs2 r.
  Proof.
    intros (l & s2 & TR & UB) SUB.
    destruct l as [| Z f | |]; try contradiction. cbn in UB.
    destruct (trans_ask_inv TR) as (g & EQ). rewrite EQ in TR.
    eapply reaches_ub_sub; [exact SUB |].
    eapply reaches_ub_sub; [exact (sub_ask_interp f g s1 σ' TR) |].
    change (reaches_ub ub2 angs2 (bindS (Active (h2 _ f σ')) (kstep h2 g))).
    apply reaches_ub_bindS, H_ub, UB.
  Qed.

  (* interpretations of related trees, possibly inside two related handlers *)
  Definition interp_rel (a : S F1 C1 (St1 * X)) (b : S F2 C2 (St2 * Y)) : Prop :=
    (exists (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y) σ σ',
        wsim1 (Active t0) (Active s0) /\ Rs σ σ' /\
        sub a (Active (interp_state h1' t0 σ)) /\
        sub (Active (interp_state h2' s0 σ')) b)
    \/ (exists Z Z' (e : E1 Z) (f : E2 Z')
          (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) p q,
          (forall x y, Rrcv L1 e f x y ->
                  wsim1 (Active (k x)) (Active (g y))) /\
          wsim (upd_rel L2 (ans_rel e f)) oom2 ub2 angt2 angs2 p q /\
          Seq a (bindS p (kstep h1 k)) /\ Seq b (bindS q (kstep h2 g))).

  (* inside the handlers *)
  Lemma interp_bind Z Z' (e : E1 Z) (f : E2 Z')
    (k : Z -> ctree E1 B1 X) (g : Z' -> ctree E2 B2 Y) :
    (forall x y, Rrcv L1 e f x y ->
            wsim1 (Active (k x)) (Active (g y))) ->
    forall p q, wsim (upd_rel L2 (ans_rel e f)) oom2 ub2 angt2 angs2 p q ->
           wsF2 interp_rel (bindS p (kstep h1 k)) (bindS q (kstep h2 g)).
  Proof.
    intros HK p q SIM.
    eapply wsF_mono; [| eapply wsF_bind with (R0 := interp_rel);
                        [| apply wsim_unfold, SIM]].
    - intros a b [(st & ss & SIMp & EQ & EQ') | HR]; [| exact HR].
      right. exists Z, Z', e, f, k, g, st, ss. auto.
    - intros sx sy [HS HA]. apply wsF_step. split; [| split; [| split]].
      + intros u TR. apply trans_step_inv' in TR as [EQ _].
        eapply sr_tau; [apply trans_step |]. apply sr_done. right. left.
        split; [reflexivity |].
        right. left. exists (k (snd sx)), (g (snd sy)), (fst sx), (fst sy).
        split; [apply HK, HA | split; [exact HS | split]].
        * eapply sub_trans; [apply sub_Seq, EQ | apply sub_guard_l].
        * apply sub_guard_r.
      + intros l u NT NR NA TR. apply trans_step_inv' in TR as [_ ->]. now elim NT.
      + intros Z0 e0 k0 AN TR. apply trans_step_inv' in TR as [_ abs].
        discriminate abs.
      + intros l u RCV TR. apply trans_step_inv' in TR as [_ ->]. destruct RCV.
  Qed.

  (* at an interpreted tree *)
  Lemma interp_wsF :
    forall a b, wsF L1 oom1 ub1 (@no_ang E1) (@no_ang E2) wsim1 a b ->
    forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
    a = Active t0 -> b = Active s0 ->
    forall σ σ', Rs σ σ' ->
    wsF2 interp_rel
      (Active (interp_state h1' t0 σ)) (Active (interp_state h2' s0 σ')).
  Proof.
    apply (@wsF_ind' _ _ _ _ _ _ L1 oom1 ub1 (@no_ang E1) (@no_ang E2) wsim1
             (fun a b => forall (t0 : ctree E1 B1 X) (s0 : ctree E2 B2 Y),
                  a = Active t0 -> b = Active s0 ->
                  forall σ σ', Rs σ σ' ->
                  wsF2 interp_rel (Active (interp_state h1' t0 σ))
                    (Active (interp_state h2' s0 σ')))).
    intros a b (Hτ & Hv & _ & _) t0 s0 -> -> σ σ' HRs.
    (* the tree asks an event: its handler runs *)
    assert (DC : forall Z (e : E1 Z) k,
               trans (ask e) (Active t0) (Passive e k) ->
               wsF2 interp_rel
                 (Active (h1 _ e σ >>= kstep h1 k))
                 (Active (interp_state h2' s0 σ'))).
    { intros Z e k TRa. eapply wsF_srun_r with (b := false).
      eapply srun_mono;
        [| eapply (srun_interp_state h2' angs2);
           [exact (Hv (ask e) (Passive e k) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRa)
           | reflexivity]].
      intros b r (s1 & p & SUB).
      destruct p as [u | [OOM | (l' & s2 & TR' & HL & _ & SIM)]].
      - right. apply wsF_ub. eapply ub_now_interp; eauto.
      - right. apply wsF_ooms.
        change (ooms oom2 angt2 (bindS (Active (h1 _ e σ)) (kstep h1 k))).
        apply ooms_bindS, H_oom, OOM.
      - right. dependent destruction HL. rename HR into HA.
        destruct (trans_ask_inv TR') as (g & EQ). rewrite EQ in TR'.
        apply (wsim_Seq_r EQ) in SIM.
        assert (HK : forall x y, Rrcv L1 e f x y ->
                            wsim1 (Active (k x)) (Active (g y))).
        { intros x y HXY. apply wsim_unfold in SIM.
          destruct SIM as [(_ & _ & _ & Kr)].
          destruct (Kr (rcv e x) (Active (k x)) I (trans_rcv e k x))
            as [UB | [_ ALL]].
          - now apply reaches_ub_passive in UB.
          - apply (ALL (rcv f y) (Active (g y))); [apply trans_rcv |].
            now constructor. }
        eapply wsF_sub_r;
          [| eapply sub_trans; [exact (sub_ask_interp f g s1 σ' TR') | exact SUB]].
        apply (interp_bind _ _ e f k g HK
                 (Active (h1 _ e σ)) (Active (h2 _ f σ'))).
        now apply H_h. }
    apply wsF_step. split; [| split; [| split]].
    - intros u TR. apply trans_interp_stepping_inv in TR
        as [(v & _ & abs & _) | [(t' & TRt & _ & SUBu) | (Z & e & k & TRa & TRh)]].
      + discriminate abs.
      + eapply srun_bind;
          [eapply (srun_interp_state h2' angs2); [exact (Hτ (Active t') TRt) | reflexivity] |].
        intros b r (s1 & p & SUB). destruct p as [u0 | [[e w] | [w q]]].
        * eapply srun_any; [| eapply srun_mono; [| exact (ub_now_interp s1 σ' r u0 SUB)]].
          -- intros ?. apply lf_tau_up.
          -- intros ? ? u'. now left.
        * apply sr_done. right. left. split; [exact e |].
          left. exists t', s1, σ, σ'. auto.
        * apply sr_done. right. right.
          eapply wsF_sub_l; [exact SUBu |]. eapply wsF_sub_r; [| exact SUB].
          exact (q t' s1 eq_refl eq_refl σ σ' HRs).
      + destruct (DC Z e k TRa) as [(Dτ & _)]. exact (Dτ u TRh).
    - intros l u NT NR NA TR. apply trans_interp_stepping_inv in TR
        as [(v & TRv & -> & EQu) | [(t' & _ & abs & _) | (Z & e & k & TRa & TRh)]].
      + eapply srun_bind;
          [eapply (srun_interp_state h2' angs2);
           [exact (Hv (val v) (Active Stuck) ltac:(discriminate)
                     (fun F : False => F) (fun F : False => F) TRv)
           | reflexivity] |].
        intros b r (s1 & p & SUB).
        destruct p as [u0 | [[] | (l' & s2 & TR' & HL & _ & _)]].
        * eapply srun_any; [| eapply srun_mono; [| exact (ub_now_interp s1 σ' r u0 SUB)]].
          -- auto.
          -- intros ? ? u'. now left.
        * apply sr_done. right. right. dependent destruction HL.
          pose proof (EQ2 := trans_val_inv' TR'). rewrite EQ2 in TR'.
          exists (val (σ', y)), (Active Stuck).
          split; [| split; [| split]].
          -- apply SUB. eapply trans_val_interp_state; exact TR'.
          -- constructor. now apply H_ret.
          -- exact (fun F : False => F).
          -- left. exists Stuck, Stuck, σ, σ'.
             split; [| split; [exact HRs | split]].
             ++ apply wsim_is_stuck. intros l0 u0 T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite EQu in T.
                now apply trans_stuck_inv in T.
             ++ intros l0 u0 T. rewrite interp_state_stuck in T.
                now apply trans_stuck_inv in T.
      + now elim NT.
      + destruct (DC Z e k TRa) as [(_ & Dv & _)]. exact (Dv l u NT NR NA TRh).
    - intros Z0 e0 k0 AN TR. apply trans_interp_stepping_inv in TR
        as [(v & _ & abs & _) | [(t' & _ & abs & _) | (Z & e & k & TRa & TRh)]].
      + discriminate abs.
      + discriminate abs.
      + destruct (DC Z e k TRa) as [(_ & _ & Da & _)]. exact (Da Z0 e0 k0 AN TRh).
    - intros l u RCV TR. exfalso. destruct l; try contradiction.
      now apply trans_rcv_active_inv in TR.
  Qed.

  Theorem wsim_interp_state (t : ctree E1 B1 X) (s : ctree E2 B2 Y) σ σ' :
    wsim1 (Active t) (Active s) -> Rs σ σ' ->
    wsim L2 oom2 ub2 angt2 angs2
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

(*|
Without a state
---------------

The same for [interp], through [interp_state] at the state [unit].
|*)
Definition stepping1 {E F C} (h : E ~> ctree F C) : E ~> ctree F C :=
  fun T e => CTree.bind (h T e) (fun x : T => Step (Ret x)).

Lemma interp_stepping_lift {E F B C X} `{HasB : B -< C}
  (h : E ~> ctree F C) (t : ctree E B X) :
  interp (stepping1 h) t
    ≅ CTree.map (fun '(st, x) => x) (interp_state (stepping (lift_handler h)) t tt).
Proof.
  revert t. coinduction R CH. intros.
  rewrite (ctree_eta t). destruct (observe t) eqn:?.
  - rewrite interp_ret, interp_state_ret. rewrite map_ret. reflexivity.
  - rewrite interp_stuck, interp_state_stuck. now rewrite map_stuck.
  - rewrite interp_step, interp_state_step, map_step, map_guard.
    constructor; step; constructor; auto.
  - rewrite interp_guard, interp_state_guard, ?map_guard.
    constructor; auto.
  - rewrite interp_vis, interp_state_vis.
    cbn. unfold stepping1, stepping, lift_handler.
    rewrite map_bind, !bind_bind, bind_map.
    upto_bind_eq; intros ?.
    rewrite !bind_step, !bind_ret_l, map_guard.
    constructor. step. constructor. apply CH.
  - rewrite interp_br, interp_state_br.
    cbn. rewrite bind_branch, map_bind, bind_branch.
    constructor. intros.
    rewrite map_guard.
    step. constructor.
    apply CH.
Qed.

Section Mono1.
  Context {E1 E2 F1 F2 B1 B2 C1 C2 : Type -> Type} {X Y : Type}
    `{HasB1 : B1 -< C1} `{HasB2 : B2 -< C2}.
  Variable L1 : lrel E1 E2 X Y.
  Variable L2 : lrel F1 F2 X Y.
  Variable oom1 : forall Z, E1 Z -> Prop.
  Variable ub1 : forall Z, E2 Z -> Prop.
  Variable oom2 : forall Z, F1 Z -> Prop.
  Variable ub2 : forall Z, F2 Z -> Prop.
  Variable angt2 : forall Z, F1 Z -> Prop.
  Variable angs2 : forall Z, F2 Z -> Prop.
  Variable h1 : E1 ~> ctree F1 C1.
  Variable h2 : E2 ~> ctree F2 C2.

  Hypothesis H_ret : forall x y, RR L1 x y -> RR L2 x y.
  Hypothesis H_h : forall Z Z' (e : E1 Z) (f : E2 Z'),
      Rask L1 e f ->
      wsim (upd_rel L2 (Rrcv L1 e f)) oom2 ub2 angt2 angs2
        (Active (h1 _ e)) (Active (h2 _ f)).
  Hypothesis H_oom : forall Z (e : E1 Z),
      oom1 _ e -> ooms oom2 angt2 (Active (h1 _ e)).
  Hypothesis H_ub : forall Z (f : E2 Z),
      ub1 _ f -> reaches_ub ub2 angs2 (Active (h2 _ f)).

  Let SSu : rel (unit * X) (unit * Y) := fun a b => RR L1 (snd a) (snd b).

  Theorem wsim_interp (t : ctree E1 B1 X) (s : ctree E2 B2 Y) :
    wsim L1 oom1 ub1 (@no_ang E1) (@no_ang E2) (Active t) (Active s) ->
    wsim L2 oom2 ub2 angt2 angs2
      (Active (interp (stepping1 h1) t)) (Active (interp (stepping1 h2) s)).
  Proof.
    intros SIM.
    eapply wsim_Seq_l; [constructor; symmetry; apply interp_stepping_lift |].
    eapply wsim_Seq_r; [constructor; symmetry; apply interp_stepping_lift |].
    unfold CTree.map. eapply wsim_bind with (SS := SSu).
    { intros [[] x] [[] y] HS. apply wsim_ret. now apply H_ret. }
    eapply wsim_interp_state with (Rs := fun _ _ => True) (L1 := L1)
                                  (oom1 := oom1) (ub1 := ub1);
      [| | | | exact SIM | exact I].
    - intros x y σ σ' HR _. exact HR.
    - intros Z Z' e f σ σ' HA _. unfold lift_handler, CTree.map.
      eapply wsim_bind with (SS := Rrcv L1 e f); [| exact (H_h _ _ _ _ HA)].
      intros x y HXY. apply wsim_ret. split; [exact I | exact HXY].
    - intros Z e σ OOM. unfold lift_handler, CTree.map.
      apply (ooms_bindS (fun x => Ret (tt, x)) (H_oom _ _ OOM)).
    - intros Z f σ' UB. unfold lift_handler, CTree.map.
      apply (reaches_ub_bindS (fun x => Ret (tt, x)) (H_ub _ _ UB)).
  Qed.

End Mono1.
