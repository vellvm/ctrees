(** * Embedding Interaction Trees into Choice Trees

    This module is the optional [ctree-itree-compat] bridge: it depends on
    both CTrees and the DeepSpec InteractionTrees library. The two libraries
    define distinct event sums ([CTree.Event.Sum.sum1] and
    [ITree.Indexed.Sum.sum1]), observations and constructors, so names that
    exist on both sides are qualified below. *)

From CTree Require Import
     CTree Eq Interp.Internalize Interp.FoldCTree.

Unset Auto Template Polymorphism.

From ITree Require Import
     ITree Eq Interp InterpFacts.

From ExtLib Require Import Structures.Functor Structures.Monad.

From Stdlib Require Import
     Morphisms Program.
Open Scope ctree.

Set Implicit Arguments.
Set Contextual Implicit.

(** [E ⊕ F] is the ITree event sum and [E +' F] the CTree one. Importing ITree
    rebinds [+'] to its own sum, so it is set back here. *)
#[local] Notation "E ⊕ F" := (ITree.Indexed.Sum.sum1 E F)
  (at level 59, right associativity) : type_scope.
#[local, warnings="-notation-overridden"]
Notation "E +' F" := (CTree.Event.Sum.sum1 E F)
  (at level 59, right associativity) : type_scope.

(** ITrees' [interp] is parameterized by ExtLib's [Functor] and [Monad], and by
    ITrees' own loop class. *)
#[local] Instance Functor_ctree_itree {E B} : ExtLib.Structures.Functor.Functor (ctree E B) :=
  {| fmap := @CTree.map E B |}.
#[local] Instance Monad_ctree_itree {E B} : ExtLib.Structures.Monad.Monad (ctree E B) :=
  {| ret := fun _ x => CTreeDefinitions.Ret x; bind := @CTree.bind E B |}.
#[local] Instance MonadIter_ctree_itree {E B} : ITree.Basics.Basics.MonadIter (ctree E B) :=
  fun R I => @CTree.iter E B R I.

Definition h_embed {E C} : E ~> ctree E C :=
  fun _ e => CTree.trigger e.
Definition embed' {E} : itree E ~> ctree E B01 := ITree.Interp.Interp.interp h_embed.

(** The ITree sum is reflected into the CTree sum before internalization. *)
Definition h_embed_sum {C E} : C ⊕ E ~> ctree (C +' E) B01 :=
  fun _ e => match e with
          | ITree.Indexed.Sum.inl1 c => CTree.trigger (CTree.Event.Sum.inl1 c)
          | ITree.Indexed.Sum.inr1 e => CTree.trigger (CTree.Event.Sum.inr1 e)
          end.

Definition embed {E C} : itree (C ⊕ E) ~> ctree E (B01 +' C) :=
  fun _ t => internalize (ITree.Interp.Interp.interp h_embed_sum t).

Notation "t '-' l '→' u" := (trans l t u)
                              (at level 50, left associativity, only printing,
                                format "t  '-' l '→'  u").

Notation "t '-' l '→' u" := (transR l t u)
                              (at level 50, left associativity, only printing,
                                format "t  '-' l '→'  u").

#[local] Abbreviation iobserve  := ITreeDefinition.observe.
#[local] Abbreviation _iobserve := ITreeDefinition._observe.
#[local] Abbreviation cobserve  := CTreeDefinitions.observe.
#[local] Abbreviation _cobserve := CTreeDefinitions._observe.
#[local] Abbreviation iRet x    := (ITreeDefinition.Ret x).
#[local] Abbreviation iVis e k  := (ITreeDefinition.Vis e k).
#[local] Abbreviation iTau t    := (ITreeDefinition.Tau t).
#[local] Abbreviation iinl1 e   := (ITree.Indexed.Sum.inl1 e).
#[local] Abbreviation iinr1 e   := (ITree.Indexed.Sum.inr1 e).
#[local] Abbreviation cRet x    := (CTreeDefinitions.Ret x).
#[local] Abbreviation cGuard t  := (CTreeDefinitions.Guard t).
#[local] Abbreviation cVis e k  := (CTreeDefinitions.Vis e k).
#[local] Abbreviation csubevent := CTree.Event.Subevent.subevent.

(** Unfolding of [interp]. *)
Definition _interp {E F C R} (f : E ~> ctree F C) (ot : itreeF E R _)
  : ctree F C R :=
  match ot with
  | ITreeDefinition.RetF r => cRet r
  | ITreeDefinition.TauF t => cGuard (ITree.Interp.Interp.interp f t)
  | ITreeDefinition.VisF e k => CTree.bind (f _ e) (fun x => cGuard (ITree.Interp.Interp.interp f (k x)))
  end.

Lemma unfold_interp_ctree {E F C X} (h: E ~> ctree F C) (t : itree E X):
  (ITree.Interp.Interp.interp h t ≅ _interp h (iobserve t))%ctree.
Proof.
  revert t.
  coinduction R CIH.
  intros; cbn.
  Opaque CTree.bind.
  unfold cobserve; cbn.
  destruct (iobserve t) eqn:ot; try now cbn; auto.
  match goal with
    |- equb _ _ (_cobserve ?t) (_cobserve ?u) =>
      fold (cobserve t);
      fold (cobserve u)
  end.
  Transparent CTree.bind.
  cbn.
  rewrite Equ.bind_map.
  apply fequ_bind_chain_eq.
  intros ?.
  now constructor.
Qed.

(** One-step unfolding of [embed']. *)
Abbreviation embed'_ t :=
  match iobserve t with
  | ITreeDefinition.RetF r => cRet r
  | ITreeDefinition.TauF t => cGuard (embed' t)
  | ITreeDefinition.VisF e k => cVis e (fun x => cGuard (embed' (k x)))
  end.

Lemma unfold_embed' {E X} (t : itree E X) : (embed' t ≅ embed'_ t)%ctree.
Proof.
  unfold embed' at 1.
  rewrite unfold_interp_ctree.
  destruct (iobserve t); cbn; try reflexivity.
  unfold h_embed.
  apply (Equ.bind_trigger e).
Qed.

#[global] Instance embed'_eq {E X}:
  Proper (eq_itree eq ==> equ eq) (@embed' E X).
Proof.
  unfold Proper, respectful.
  coinduction r CIH.
  intros t u bisim.
  rewrite (unfold_embed' t), (unfold_embed' u).
  step in bisim.
  inv bisim; try easy.
  - cbn.
    constructor.
    now apply CIH.
  - cbn.
    constructor; intros.
    step; cbn; constructor.
    apply CIH, REL.
Qed.

From Stdlib Require Import Datatypes.

(* This is actually not trivial.
   There are two ways to encode itrees' taus:
   - If we use tauI, then I believe we have eutt mapping to sbisim I believe.
   Proving so however is tricky: [eutt] has a weird behavior that consists of
   being allowed to either look at taus (tau/tau rule) or ignore them (asymmetric rules).
   In contrast, [sbisim] can only ignore [tauI]. In the Tau/Tau case, it's therefore quite
   unclear how the proof should proceed: fundamentally, the rule is useful in [eutt] if and
   only if the computations are both [spin] from now on --- in all other cases it can be
   replaced by two asymmetric rules.
   And as it turns out, if it is indeed [spin] against [spin], then [sbisim] relate [spinI]
   against itself as well.
   But how do we turn this into a proof?
   - If we use tauV, then [eutt] certainly does not map against sbisim --- actually, it maps
   against [equ] as well in this case. However, I think it should map against [wbisim], but
   that remains to be proved.

 *)

Abbreviation embed_ t :=
  match iobserve t with
  | ITreeDefinition.RetF r => cRet r
  | ITreeDefinition.TauF t => cGuard (embed t)
  | ITreeDefinition.VisF (iinl1 e) k =>
      match e,k with
      | c, k => brS c (fun x => cGuard (cGuard (embed (k x))))
      end
  | ITreeDefinition.VisF (iinr1 e) k => CTreeDefinitions.vis e (fun x => cGuard (cGuard (embed (k x))))
  end.

Lemma unfold_embed {E C X} (t : itree (C ⊕ E) X) : (embed t ≅ embed_ t)%ctree.
Proof.
  unfold embed, internalize at 1.
  rewrite unfold_interp_ctree, FoldCTree.unfold_interp.
  cbn.
  destruct (iobserve t) eqn:EQ; cbn; auto.
  - destruct e.
    + cbn.
      rewrite Equ.unfold_bind at 1.
      cbn.
      step; cbn; constructor; intros ?.
      rewrite Equ.bind_step.
      step; cbn; constructor.
      rewrite Equ.bind_ret_l.
      step; cbn; constructor.
      step; cbn; constructor.
      reflexivity.
    + cbn.
      rewrite Equ.unfold_bind at 1.
      cbn.
      step; cbn; constructor; intros ?.
      rewrite Equ.bind_ret_l.
      step; cbn; constructor.
      rewrite FoldCTree.unfold_interp; cbn.
      step; cbn; constructor.
      reflexivity.
Qed.

#[global] Instance embed_eq {E C X}:
  Proper (eq_itree eq ==> equ eq) (@embed E C X).
Proof.
  unfold Proper, respectful.
  coinduction r CIH.
  intros t u bisim.
  rewrite (unfold_embed t), (unfold_embed u).
  step in bisim.
  inv bisim; try easy.
  - cbn.
    constructor.
    now apply CIH.
  - destruct e; cbn.
    + constructor; intros.
      step; cbn; constructor.
      step; cbn; constructor.
      step; cbn; constructor.
      apply CIH, REL.
    + constructor; intros.
      step; cbn; constructor.
      step; cbn; constructor.
      apply CIH, REL.
Qed.

(** [embed'] reflects structural equality: it is injective up to [eq_itree]. *)
Lemma embed'_injective {E X} (t u : itree E X) :
  equ eq (embed' t) (embed' u) -> eq_itree eq t u.
Proof.
  revert t u.
  icoinduction R CIH.
  intros t u EQ.
  rewrite (unfold_embed' t), (unfold_embed' u) in EQ.
  destruct (iobserve t) as [r1 | t1 | Y1 e1 k1], (iobserve u) as [r2 | t2 | Y2 e2 k2];
    cbn in EQ; try (exfalso; now inv_equ).
  - apply equ_ret_inv in EQ; subst.
    now constructor.
  - apply equ_guard_inv in EQ.
    constructor.
    now apply CIH.
  - pose proof (equ_vis_invT _ _ _ _ EQ); subst.
    apply equ_vis_invE in EQ as [<- HK].
    constructor; intros v.
    apply CIH, equ_guard_inv, HK.
Qed.

(** [embed] reflects structural equality: it is injective up to [eq_itree]. *)
Lemma embed_injective {C E X} (t u : itree (C ⊕ E) X) :
  equ eq (embed t) (embed u) -> eq_itree eq t u.
Proof.
  revert t u.
  icoinduction R CIH.
  intros t u EQ.
  rewrite (unfold_embed t), (unfold_embed u) in EQ.
  destruct (iobserve t) as [r1 | t1 | Y1 [c1 | e1] k1], (iobserve u) as [r2 | t2 | Y2 [c2 | e2] k2];
    cbn in EQ; try (exfalso; now inv_equ).
  - apply equ_ret_inv in EQ; subst.
    now constructor.
  - apply equ_guard_inv in EQ.
    constructor.
    now apply CIH.
  - pose proof (equ_br_invT _ _ _ _ EQ); subst.
    apply equ_br_invE in EQ as [EQC HK].
    cbv [CTree.Event.Subevent.subevent CTree.Event.Subevent.Subevent_inr CTree.Event.Subevent.Subevent_id] in EQC; injection EQC as EQC; subst c2.
    constructor; intros v.
    apply CIH, equ_guard_inv, equ_guard_inv, equ_step_inv, HK.
  - pose proof (equ_vis_invT _ _ _ _ EQ); subst.
    apply equ_vis_invE in EQ as [EQE HK].
    cbv [CTree.Event.Subevent.subevent CTree.Event.Subevent.Subevent_id] in EQE; subst e2.
    constructor; intros v.
    apply CIH, equ_guard_inv, equ_guard_inv, HK.
Qed.

(* TODO THIS IS REDUNDANT WITH THE DEF IN FOLDCTREE! *)
Inductive productive {E X} : itree E X -> Prop :=
| prod_ret {r t} (EQ: eq_itree eq t (iRet r)) : productive t
| prod_vis {Y} {e : E Y} {k t} (EQ: eq_itree eq t (iVis e k)) : productive t
| prod_tau {u t} (EQ: eq_itree eq t (iTau u)) (PROD : productive u) : productive t.

#[global] Instance eq_itree_productive {E X} : Proper (eq_itree eq ==> flip impl) (@productive E X).
Proof.
  intros t u EQ PR.
  revert t EQ.
  induction PR; intros.
  - eapply prod_ret.
    rewrite EQ0; eauto.
  - eapply prod_vis.
    rewrite EQ0; eauto.
  - eapply prod_tau.
    rewrite EQ0; eauto.
    apply IHPR.
    reflexivity.
Qed.

Lemma embed_trans_productive_aux E C X : forall l t (T : ctree E (B01 +' C) X) u,
    trans l T u ->
    (equ eq T (embed t) \/ equ eq T (cGuard (embed t))) ->
    productive t.
Proof.
  intros * TR EQ. cbn in TR.
  remember (Active T) as s eqn:Hs. revert T Hs t EQ.
  induction TR; intros T0 Hs t0 EQ; inversion Hs; subst.
  - destruct EQ as [EQ | EQ]; rewrite H in EQ.
    + rewrite unfold_embed in EQ. rewrite itree_eta.
      destruct (iobserve t0) as [r|t1|Y e k0];
        [inv_equ | inv_equ | destruct e; cbn in EQ; [eapply prod_vis; reflexivity | inv_equ]].
    + inv_equ.
  - destruct EQ as [EQ | EQ]; rewrite H in EQ.
    + rewrite unfold_embed in EQ. rewrite itree_eta.
      destruct (iobserve t0) as [r|t1|Y e k0] eqn:Ht0; [inv_equ | | destruct e; cbn in EQ; inv_equ].
      inv_equ. eapply prod_tau; [reflexivity |]. eapply IHTR; [reflexivity |]. left. exact EQ.
    + inv_equ. eapply IHTR; [reflexivity |]. left. exact EQ.
  - destruct EQ as [EQ | EQ]; rewrite H in EQ.
    + rewrite unfold_embed in EQ.
      destruct (iobserve t0) as [r|t1|Y e k0]; [inv_equ | inv_equ | destruct e; cbn in EQ; inv_equ].
    + inv_equ.
  - destruct EQ as [EQ | EQ]; rewrite H in EQ.
    + rewrite unfold_embed in EQ. rewrite itree_eta.
      destruct (iobserve t0) as [r|t1|Y e' k0];
        [inv_equ | inv_equ | destruct e'; cbn in EQ; [inv_equ | eapply prod_vis; reflexivity]].
    + inv_equ.
  - destruct EQ as [EQ | EQ]; rewrite H in EQ.
    + rewrite unfold_embed in EQ. rewrite itree_eta.
      destruct (iobserve t0) as [r'|t1|Y e k0];
        [eapply prod_ret; reflexivity | inv_equ | destruct e; cbn in EQ; inv_equ].
    + inv_equ.
Qed.


Lemma embed_trans_productive E C X : forall l (t : itree (C ⊕ E) X) u,
    trans l (embed t) u ->
    productive t.
Proof.
  intros * TR.
  eapply embed_trans_productive_aux; eauto.
Qed.

Lemma embed_eutt {E C X}:
  Proper (eutt eq ==> sbisimT Leq) (@embed E C X).
Proof.
  unfold Proper, respectful.
  coinduction r CIH.
  symmetric using idtac.
  - intros * HR * EQ.
    apply HR; symmetry; assumption.
  - intros t u EUTT.
    cbn; intros l st TR.
    pose proof (embed_trans_productive TR) as PROD.
    revert u TR EUTT.
    induction PROD.
    + intros u TR EUTT.
      rewrite EQ in EUTT, TR.
      rewrite unfold_embed in TR; cbn in TR.
      apply trans_ret_inv' in TR as (EQ' & ->).
      exists (val r0), (Main.Trans.Active Stuck).
      split3; [| rewrite EQ'; reflexivity | constructor; reflexivity].
      step in EUTT.
      remember (iobserve (iRet r0)) as ot; remember (iobserve u) as ou.
      revert u Heqou.
      induction EUTT; subst; try now inv Heqot.
      * inv Heqot. intros u Hu.
        rewrite unfold_embed, <- Hu.
        etrans.
      * intros u Hu.
        rewrite unfold_embed, <- Hu. cbn.
        apply trans_guard.
        apply IHEUTT; reflexivity.
    + intros u TR EUTT.
      rewrite EQ in EUTT, TR.
      rewrite unfold_embed in TR; cbn in TR.
      destruct e as [c | e].
      * apply trans_brS_inv' in TR as (x & EQ' & ->).
        step in EUTT.
        remember (iobserve (iVis (iinl1 c) k)) as ot; remember (iobserve u) as ou.
        revert u Heqou.
        induction EUTT; subst; try now inv Heqot.
        ** intros u0 Hu. dependent induction Heqot.
           exists τ, (Main.Trans.Active (cGuard (cGuard (embed (k2 x))))). split3.
           { rewrite unfold_embed, <- Hu. cbn. etrans. }
           { rewrite EQ'. rewrite !sbisim_guard. apply CIH. apply REL. }
           { constructor. }
        ** intros u0 Hu. edestruct IHEUTT as (l' & u' & TR' & HR & HL); try reflexivity.
           exists l', u'. split3; auto.
           rewrite unfold_embed, <- Hu. cbn. apply trans_guard. exact TR'.
      * apply trans_vis_inv' in TR as (EQ' & ->).
        step in EUTT.
        remember (iobserve (iVis (iinr1 e) k)) as ot; remember (iobserve u) as ou.
        revert u Heqou.
        induction EUTT; subst; try now inv Heqot.
        ** intros u0 Hu. dependent induction Heqot.
           exists (ask (csubevent _ e)),
             (Main.Trans.Passive (csubevent _ e) (fun x => cGuard (cGuard (embed (k2 x))))).
           split3.
           { rewrite unfold_embed, <- Hu. cbn. etrans. }
           2: { constructor. constructor. }
           rewrite EQ'. apply (b_chain r). split.
           { intros l' st' TR'. apply trans_passive_inv' in TR' as (x & SEQ & ->).
             exists (rcv (csubevent _ e) x), (Main.Trans.Active (cGuard (cGuard (embed (k2 x))))). split3.
             { econstructor; reflexivity. }
             { rewrite SEQ. rewrite !sbisim_guard. apply CIH. apply REL. }
             { constructor. constructor. } }
           { intros l' st' TR'. apply trans_passive_inv' in TR' as (x & SEQ & ->).
             exists (rcv (csubevent _ e) x), (Main.Trans.Active (cGuard (cGuard (embed (k x))))). split3.
             { econstructor; reflexivity. }
             { rewrite SEQ. cbn. rewrite !sbisim_guard. apply CIH. apply REL. }
             { apply flipL_flip. constructor. constructor. } }
        ** intros u0 Hu. edestruct IHEUTT as (l' & u' & TR' & HR & HL); try reflexivity.
           exists l', u'. split3; auto.
           rewrite unfold_embed, <- Hu. cbn. apply trans_guard. exact TR'.
    + intros u0 TR EUTT.
      rewrite EQ in EUTT, TR.
      rewrite unfold_embed in TR; cbn in TR.
      apply trans_guard_inv in TR.
      apply IHPROD; auto.
      rewrite tau_eutt in EUTT; auto.
Qed.

(* Other things to consider if time permitted:
   - partial inverse
   - embedded itrees are internally deterministic
 *)
