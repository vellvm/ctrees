(*|
==================
Stateful recursion
==================

An experiment.  Interpreting a state commutes with tying a recursive knot.

Take a table of bodies [ctx : D ~> ctree (D +' E) B], whose calls are the
events of [D], and a stateful handler [h : E ~> stateT S (ctree F C)] for the
other events.  There are two ways to get a tree over [F] from a tree with
calls:

- tie the knot ([interp_mrecS ctx]), then interpret the state
  ([interp_state h]);
- interpret the state first, and tie the knot afterwards.

For the second, a call that is still pending when the state is interpreted
has to say in which state it is made, and to answer with the state in which
it returns.  This is the wrapper event [callS S D]: [CallS σ d] is the call
[d] made in the state [σ], and its answer is a pair of a state and an answer
to [d].  The table of bodies over these events is [ctxS]: the body of
[CallS σ d] is the body of [d], interpreted from [σ].

The theorem ([interp_state_interp_mrecS]) is that the two agree up to strong
bisimulation:

    interp_state h (interp_mrecS ctx t) σ
      ≃ interp_mrecS (ctxS ctx h) (interp_state (lift_call h) t σ)

Nothing here depends on what the calls, the events or the state are.

The two sides are not [equ]: they take the same [Step]s and ask the same
events, but their [Guard]s differ, and not only by a bounded number at each
node.  On the left a call costs one more [Guard] when it is entered; on the
right, one more when it returns.  So the trees that the two sides run after
a call are not the same tree: the one on the right has a [Guard] at each
pending return.  [gframes] is the relation between them.

.. coq::none
|*)
From Stdlib Require Import Program.Equality.

From ExtLib Require Import
     Structures.Functor
     Structures.Monad.

(* ITree must be imported before CTree: [ITree.Basics.Utils] defines its own
   [step in] tactic notation, which would otherwise shadow CTree's. *)
From ITree Require Import
     Basics.Utils
     Basics.Category
     Basics.Basics
     Basics.Function
     Indexed.Sum
     Indexed.Function
     Indexed.Relation.

From CTree Require Import
  CTreeDefinitions
  Eq
  Eq.IterFacts
  Eq.Main.Epsilon
  Eq.Alt.SSim
  Eq.Alt.SBisim
  Eq.MainAltEquiv.TransEquiv
  Eq.MainAltEquiv.SSimEquiv
  Eq.MainAltEquiv.SBisimEquiv
  Interp.Fold
  Interp.FoldCTree
  Interp.FoldStateT
  Interp.WSimRec.

Import CTreeNotations.
Import Basics.Monads.
Open Scope ctree_scope.

(*|
The wrapper event
-----------------
|*)
Variant callS (S : Type) (D : Type -> Type) : Type -> Type :=
| CallS {R : Type} (σ : S) (d : D R) : callS S D (S * R).

Arguments CallS {S D R} σ d.

Section Definitions.
  Context {D E F B C : Type -> Type} {S : Type} `{HasB : B -< C}.
  Variable ctx : D ~> ctree (D +' E) B.
  Variable h : E ~> stateT S (ctree F C).

  (* The handler of a tree with calls: a call is asked again, with the
     state; another event is handled by [h]. *)
  Definition lift_call : (D +' E) ~> stateT S (ctree (callS S D +' F) C) :=
    fun _ e σ =>
      match e with
      | inl1 d => Vis (inl1 (CallS σ d)) (fun x => Ret x)
      | inr1 e => translate inr1 (h _ e σ)
      end.

  (* The bodies of the stateful calls. *)
  Definition ctxS : callS S D ~> ctree (callS S D +' F) C :=
    fun _ c =>
      match c with
      | CallS σ d => interp_state lift_call (ctx _ d) σ
      end.

End Definitions.

(*|
Two facts about [interp_mrecS]
------------------------------
|*)
Section MrecS.
  Context {D E B : Type -> Type} (ctx : D ~> ctree (D +' E) B).

  Lemma interp_mrecS_bind {U T} (t : ctree (D +' E) B U) (k : U -> ctree (D +' E) B T) :
    interp_mrecS ctx (CTree.bind t k) ≅
    CTree.bind (interp_mrecS ctx t) (fun x => interp_mrecS ctx (k x)).
  Proof.
    revert t k.
    coinduction R CIH.
    intros t k.
    rewrite (unfold_interp_mrecS _ _ t).
    rewrite (unfold_bind t).
    destruct (observe t); cbn.
    - rewrite bind_ret_l. reflexivity.
    - rewrite unfold_interp_mrecS. cbn. rewrite bind_stuck. reflexivity.
    - rewrite unfold_interp_mrecS. cbn. rewrite bind_step, bind_guard.
      constructor. step. constructor. apply CIH.
    - rewrite unfold_interp_mrecS. cbn. rewrite bind_guard.
      constructor. apply CIH.
    - rewrite unfold_interp_mrecS. cbn. destruct e.
      + rewrite bind_step, bind_guard.
        constructor. step. constructor.
        rewrite <- bind_bind. apply CIH.
      + rewrite bind_vis. constructor. intros x.
        rewrite bind_guard. step. constructor. apply CIH.
    - rewrite unfold_interp_mrecS. cbn. rewrite bind_br.
      constructor. intros x.
      rewrite bind_guard. step. constructor. apply CIH.
  Qed.

  Lemma interp_mrecS_ret {T} (x : T) : interp_mrecS ctx (Ret x) ≅ Ret x.
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_stuck {T} : interp_mrecS ctx (Stuck : ctree _ _ T) ≅ Stuck.
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_step {T} (t : ctree (D +' E) B T) :
    interp_mrecS ctx (Step t) ≅ Step (Guard (interp_mrecS ctx t)).
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_guard {T} (t : ctree (D +' E) B T) :
    interp_mrecS ctx (Guard t) ≅ Guard (interp_mrecS ctx t).
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_call {T Z} (d : D Z) (k : Z -> ctree (D +' E) B T) :
    interp_mrecS ctx (Vis (inl1 d) k)
      ≅ Step (Guard (interp_mrecS ctx (CTree.bind (ctx _ d) k))).
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_ext {T Z} (e : E Z) (k : Z -> ctree (D +' E) B T) :
    interp_mrecS ctx (Vis (inr1 e) k)
      ≅ Vis e (fun x => Guard (interp_mrecS ctx (k x))).
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  Lemma interp_mrecS_br {T Z} (c : B Z) (k : Z -> ctree (D +' E) B T) :
    interp_mrecS ctx (Br c k) ≅ Br c (fun x => Guard (interp_mrecS ctx (k x))).
  Proof. rewrite unfold_interp_mrecS. reflexivity. Qed.

  (* A tree that makes no call is not changed, up to its [Guard]s. *)
  Lemma interp_mrecS_translate {X} (t : ctree E B X) :
    interp_mrecS ctx (translate inr1 t) ≃ t.
  Proof.
    apply sbisim_sbisim'. red. revert t.
    coinduction R CIH. intros t side.
    cbn [o2n_S].
    rewrite (ctree_eta t).
    destruct (observe t) as [x | | t' | t' | Z e k | Z c k].
    - rewrite translate_ret, interp_mrecS_ret. reflexivity.
    - rewrite unfold_translate. cbn. rewrite interp_mrecS_stuck. reflexivity.
    - rewrite translate_step, interp_mrecS_step.
      apply step_sb'_step; [constructor |].
      intros side'. apply step_sb'_guard_l'. intros. apply CIH.
    - rewrite translate_guard, interp_mrecS_guard.
      apply step_sb'_guard. apply CIH.
    - rewrite translate_vis, interp_mrecS_ext.
      apply step_sb'_vis_id; [| repeat constructor].
      intros side'. apply (b_chain R).
      apply step_sb'_passive_id; [| repeat constructor].
      intros side'' x. apply step_sb'_guard_l'. intros. apply CIH.
    - rewrite translate_br, interp_mrecS_br.
      apply step_sb'_br; intros x; exists x;
        apply step_sb'_guard_l'; intros; apply CIH.
  Qed.

End MrecS.

(*|
Guards at the pending returns
-----------------------------

[gframes u u']: [u'] is [u] with [Guard]s added in front of some of its
pending continuations.  It is the least relation that contains [equ] and is
closed under [bind] on the right of a common prefix and under a [Guard] on
the right.  It is inductive: there are finitely many pending returns.
|*)
Section GFrames.
  Context {E B : Type -> Type}.

  Inductive gframes {X : Type} : ctree E B X -> ctree E B X -> Prop :=
  | gf_equ t t' : t ≅ t' -> gframes t t'
  | gf_bind {Y : Type} (t : ctree E B Y) (k k' : Y -> ctree E B X) u u' :
      u ≅ CTree.bind t k -> u' ≅ CTree.bind t k' ->
      (forall y, gframes (k y) (k' y)) -> gframes u u'
  | gf_guard a b b' : b' ≅ Guard b -> gframes a b -> gframes a b'.

  (* One layer: the same head, after finitely many [Guard]s on the right. *)
  Inductive gstep {X : Type} : ctree E B X -> ctree E B X -> Prop :=
  | gs_ret x u u' : u ≅ Ret x -> u' ≅ Ret x -> gstep u u'
  | gs_stuck u u' : u ≅ Stuck -> u' ≅ Stuck -> gstep u u'
  | gs_step t t' u u' :
      u ≅ Step t -> u' ≅ Step t' -> gframes t t' -> gstep u u'
  | gs_guard t t' u u' :
      u ≅ Guard t -> u' ≅ Guard t' -> gframes t t' -> gstep u u'
  | gs_vis {Z} (e : E Z) (k k' : Z -> ctree E B X) u u' :
      u ≅ Vis e k -> u' ≅ Vis e k' ->
      (forall z, gframes (k z) (k' z)) -> gstep u u'
  | gs_br {Z} (c : B Z) (k k' : Z -> ctree E B X) u u' :
      u ≅ Br c k -> u' ≅ Br c k' ->
      (forall z, gframes (k z) (k' z)) -> gstep u u'
  | gs_guard_r u t' u' : u' ≅ Guard t' -> gstep u t' -> gstep u u'.

  Lemma gstep_equ {X} (u v u' v' : ctree E B X) :
    u ≅ v -> u' ≅ v' -> gstep u u' -> gstep v v'.
  Proof.
    intros EQ EQ' G. revert v v' EQ EQ'.
    induction G; intros v v' EQ EQ'.
    - eapply gs_ret; [rewrite <- EQ | rewrite <- EQ']; eassumption.
    - eapply gs_stuck; [rewrite <- EQ | rewrite <- EQ']; eassumption.
    - eapply gs_step; [rewrite <- EQ | rewrite <- EQ' |]; eassumption.
    - eapply gs_guard; [rewrite <- EQ | rewrite <- EQ' |]; eassumption.
    - eapply gs_vis; [rewrite <- EQ | rewrite <- EQ' |]; eassumption.
    - eapply gs_br; [rewrite <- EQ | rewrite <- EQ' |]; eassumption.
    - eapply gs_guard_r; [rewrite <- EQ'; eassumption |].
      apply IHG; [exact EQ | reflexivity].
  Qed.

  Lemma gframes_refl {X} (t : ctree E B X) : gframes t t.
  Proof. now apply gf_equ. Qed.

  Lemma gframes_gstep {X} (u u' : ctree E B X) : gframes u u' -> gstep u u'.
  Proof.
    induction 1 as [t t' EQ | Y t k k' u u' EQ EQ' HK IH | a b b' EQ G IH].
    - assert (ETA : t ≅ go (observe t)) by (now rewrite <- ctree_eta).
      destruct (observe t) as [x | | t0 | t0 | Z e k | Z c k].
      + eapply gs_ret; [exact ETA | rewrite <- EQ; exact ETA].
      + eapply gs_stuck; [exact ETA | rewrite <- EQ; exact ETA].
      + eapply gs_step; [exact ETA | rewrite <- EQ; exact ETA | apply gframes_refl].
      + eapply gs_guard; [exact ETA | rewrite <- EQ; exact ETA | apply gframes_refl].
      + eapply gs_vis; [exact ETA | rewrite <- EQ; exact ETA | intros; apply gframes_refl].
      + eapply gs_br; [exact ETA | rewrite <- EQ; exact ETA | intros; apply gframes_refl].
    - assert (ETA : t ≅ go (observe t)) by (now rewrite <- ctree_eta).
      destruct (observe t) as [x | | t0 | t0 | Z e k0 | Z c k0].
      + eapply gstep_equ; [| | apply (IH x)].
        * rewrite EQ, ETA, bind_ret_l. reflexivity.
        * rewrite EQ', ETA, bind_ret_l. reflexivity.
      + eapply gs_stuck.
        * rewrite EQ, ETA, bind_stuck. reflexivity.
        * rewrite EQ', ETA, bind_stuck. reflexivity.
      + eapply gs_step.
        * rewrite EQ, ETA, bind_step. reflexivity.
        * rewrite EQ', ETA, bind_step. reflexivity.
        * eapply gf_bind; [reflexivity | reflexivity | exact HK].
      + eapply gs_guard.
        * rewrite EQ, ETA, bind_guard. reflexivity.
        * rewrite EQ', ETA, bind_guard. reflexivity.
        * eapply gf_bind; [reflexivity | reflexivity | exact HK].
      + eapply gs_vis.
        * rewrite EQ, ETA, bind_vis. reflexivity.
        * rewrite EQ', ETA, bind_vis. reflexivity.
        * intros z. eapply gf_bind; [reflexivity | reflexivity | exact HK].
      + eapply gs_br.
        * rewrite EQ, ETA, bind_br. reflexivity.
        * rewrite EQ', ETA, bind_br. reflexivity.
        * intros z. eapply gf_bind; [reflexivity | reflexivity | exact HK].
    - eapply gs_guard_r; eassumption.
  Qed.

End GFrames.

(*|
The theorem
-----------
|*)
Section Commute.
  Context {D E F B C : Type -> Type} {S : Type} `{HasB : B -< C}.
  Variable ctx : D ~> ctree (D +' E) B.
  Variable h : E ~> stateT S (ctree F C).

  Abbreviation hS := (lift_call h).
  Abbreviation cS := (ctxS ctx h).

  (* a choice makes no call either *)
  Lemma interp_mrecS_branch {Z} (c : B Z) :
    interp_mrecS cS (branch c : ctree _ C Z) ≃ (branch c : ctree F C Z).
  Proof.
    unfold branch. rewrite interp_mrecS_br.
    apply sbisim_br_id. intros x.
    rewrite interp_mrecS_ret. apply sbisim_guard.
  Qed.

  (* the two cases of the handler *)
  Lemma interp_state_lift_call {X Z} (d : D Z) (k : Z -> ctree (D +' E) B X) σ :
    interp_state hS (Vis (inl1 d) k) σ
      ≅ Vis (inl1 (CallS σ d))
          (fun sx => Guard (interp_state hS (k (snd sx)) (fst sx))).
  Proof.
    rewrite interp_state_vis. cbn.
    rewrite bind_vis. step. constructor. intros sx.
    rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma interp_state_lift_ext {X Z} (e : E Z) (k : Z -> ctree (D +' E) B X) σ :
    interp_state hS (Vis (inr1 e) k) σ
      ≅ CTree.bind (translate inr1 (h _ e σ))
          (fun sx => Guard (interp_state hS (k (snd sx)) (fst sx))).
  Proof. rewrite interp_state_vis. reflexivity. Qed.

  Lemma interp_state_interp_mrecS_aux {X} :
    forall (u u' : ctree (D +' E) B X) (σ : S),
      gframes u u' ->
      Guard (interp_state h (interp_mrecS ctx u) σ)
        ≃ Guard (interp_mrecS cS (interp_state hS u' σ)).
  Proof.
    intros u u' σ G. apply sbisim_sbisim'. red.
    revert u u' σ G.
    coinduction R CIH. intros u u' σ G side.
    cbn [o2n_S].
    apply step_sb'_guard.
    revert side. apply gframes_gstep in G.
    induction G as [x u u' EQ EQ' | u u' EQ EQ' | t t' u u' EQ EQ' G
                   | t t' u u' EQ EQ' G | Z e k k' u u' EQ EQ' G
                   | Z c k k' u u' EQ EQ' G | u t' u' EQ' G IH];
      intros side.
    - rewrite EQ, EQ', interp_mrecS_ret, !interp_state_ret, interp_mrecS_ret.
      reflexivity.
    - rewrite EQ, EQ', interp_mrecS_stuck, !interp_state_stuck, interp_mrecS_stuck.
      reflexivity.
    - rewrite EQ, EQ', interp_mrecS_step, !interp_state_step, interp_state_guard,
        interp_mrecS_step, interp_mrecS_guard.
      apply (b_chain R). apply step_sb'_step; [constructor |].
      intros side'. apply (b_chain R). apply step_sb'_guard.
      apply CIH. exact G.
    - rewrite EQ, EQ', interp_mrecS_guard, !interp_state_guard, interp_mrecS_guard.
      apply CIH. exact G.
    - destruct e as [d | e].
      + (* a call *)
        rewrite EQ, EQ', interp_mrecS_call, interp_state_step, interp_state_guard,
          interp_state_lift_call, interp_mrecS_call.
        cbn [ctxS].
        assert (EQB :
          CTree.bind (interp_state hS (ctx Z d) σ)
            (fun sx => Guard (interp_state hS (k' (snd sx)) (fst sx)))
          ≅ interp_state hS (CTree.bind (ctx Z d) (fun x => Guard (k' x))) σ).
        { rewrite interp_state_bind. upto_bind_eq. intros [s x]. cbn.
          rewrite interp_state_guard. reflexivity. }
        rewrite EQB.
        apply (b_chain R). apply step_sb'_step; [constructor |].
        intros side'. apply step_sb'_guard_l'. intros side''.
        apply CIH.
        eapply gf_bind; [reflexivity | reflexivity |].
        intros z. eapply gf_guard; [reflexivity | apply G].
      + (* another event *)
        rewrite EQ, EQ', interp_mrecS_ext, interp_state_vis,
          interp_state_lift_ext, interp_mrecS_bind.
        apply (sb'_clo_bind_lift_eq (R := R)).
        * symmetry. apply interp_mrecS_translate.
        * intros side' [s x]. cbn.
          rewrite interp_state_guard, interp_mrecS_guard.
          apply step_sb'_guard_l'. intros side''.
          apply CIH. apply G.
    - (* a choice *)
      rewrite EQ, EQ', interp_mrecS_br, !interp_state_br.
      unfold Monad.bind, Monad_ctree. rewrite interp_mrecS_bind.
      apply (sb'_clo_bind_lift_eq (R := R)).
      * symmetry. apply interp_mrecS_branch.
      * intros side' x.
        rewrite interp_state_guard, interp_mrecS_guard.
        apply step_sb'_guard_l'. intros side''.
        apply CIH. apply G.
    - rewrite EQ', interp_state_guard, interp_mrecS_guard.
      apply step_sb'_guard_r'. exact IH.
  Qed.

  Theorem interp_state_interp_mrecS {X} (t : ctree (D +' E) B X) (σ : S) :
    interp_state h (interp_mrecS ctx t) σ
      ≃ interp_mrecS cS (interp_state hS t σ).
  Proof.
    rewrite <- (sbisim_guard (interp_state h (interp_mrecS ctx t) σ)).
    rewrite <- (sbisim_guard (interp_mrecS cS (interp_state hS t σ))).
    apply interp_state_interp_mrecS_aux, gframes_refl.
  Qed.

  (* For a call: the knot of the stateful bodies, at the stateful call. *)
  Corollary interp_state_mrecS {Z} (d : D Z) (σ : S) :
    interp_state h (mrecS ctx d) σ ≃ mrecS cS (CallS σ d).
  Proof. apply interp_state_interp_mrecS. Qed.

End Commute.

(*|
Without a state
---------------

The same theorem for [interp].  No wrapper is needed: a call that is still
pending is asked again as it is, and the bodies over the new events are the
interpreted bodies.
|*)
Section Stateless.
  Context {D E F B C : Type -> Type} `{HasB : B -< C}.
  Variable ctx : D ~> ctree (D +' E) B.
  Variable h : E ~> ctree F C.

  (* The handler of a tree with calls: a call is asked again; another event
     is handled by [h]. *)
  Definition keep_call : (D +' E) ~> ctree (D +' F) C :=
    fun _ e =>
      match e with
      | inl1 d => Vis (inl1 d) (fun x => Ret x)
      | inr1 e => translate inr1 (h _ e)
      end.

  (* The interpreted bodies. *)
  Definition ctxI : D ~> ctree (D +' F) C :=
    fun _ d => interp keep_call (ctx _ d).

  Lemma interp_mrecS_branch' {Z} (c : B Z) :
    interp_mrecS ctxI (branch c : ctree _ C Z) ≃ (branch c : ctree F C Z).
  Proof.
    unfold branch. rewrite interp_mrecS_br.
    apply sbisim_br_id. intros x.
    rewrite interp_mrecS_ret. apply sbisim_guard.
  Qed.

  Lemma interp_keep_call {X Z} (d : D Z) (k : Z -> ctree (D +' E) B X) :
    interp keep_call (Vis (inl1 d) k)
      ≅ Vis (inl1 d) (fun x => Guard (interp keep_call (k x))).
  Proof.
    rewrite interp_vis. cbn.
    rewrite bind_vis. step. constructor. intros x.
    rewrite bind_ret_l. reflexivity.
  Qed.

  Lemma interp_keep_ext {X Z} (e : E Z) (k : Z -> ctree (D +' E) B X) :
    interp keep_call (Vis (inr1 e) k)
      ≅ CTree.bind (translate inr1 (h _ e))
          (fun x => Guard (interp keep_call (k x))).
  Proof. rewrite interp_vis. reflexivity. Qed.

  Lemma interp_interp_mrecS_aux {X} :
    forall (u u' : ctree (D +' E) B X),
      gframes u u' ->
      Guard (interp h (interp_mrecS ctx u))
        ≃ Guard (interp_mrecS ctxI (interp keep_call u')).
  Proof.
    intros u u' G. apply sbisim_sbisim'. red.
    revert u u' G.
    coinduction R CIH. intros u u' G side.
    cbn [o2n_S].
    apply step_sb'_guard.
    revert side. apply gframes_gstep in G.
    induction G as [x u u' EQ EQ' | u u' EQ EQ' | t t' u u' EQ EQ' G
                   | t t' u u' EQ EQ' G | Z e k k' u u' EQ EQ' G
                   | Z c k k' u u' EQ EQ' G | u t' u' EQ' G IH];
      intros side.
    - rewrite EQ, EQ', interp_mrecS_ret, !interp_ret, interp_mrecS_ret.
      reflexivity.
    - rewrite EQ, EQ', interp_mrecS_stuck, !interp_stuck, interp_mrecS_stuck.
      reflexivity.
    - rewrite EQ, EQ', interp_mrecS_step, !interp_step, interp_guard,
        interp_mrecS_step, interp_mrecS_guard.
      apply (b_chain R). apply step_sb'_step; [constructor |].
      intros side'. apply (b_chain R). apply step_sb'_guard.
      apply CIH. exact G.
    - rewrite EQ, EQ', interp_mrecS_guard, !interp_guard, interp_mrecS_guard.
      apply CIH. exact G.
    - destruct e as [d | e].
      + (* a call *)
        rewrite EQ, EQ', interp_mrecS_call, interp_step, interp_guard,
          interp_keep_call, interp_mrecS_call.
        unfold ctxI at 2.
        assert (EQB :
          CTree.bind (interp keep_call (ctx Z d))
            (fun x => Guard (interp keep_call (k' x)))
          ≅ interp keep_call (CTree.bind (ctx Z d) (fun x => Guard (k' x)))).
        { rewrite interp_bind. upto_bind_eq. intros x.
          rewrite interp_guard. reflexivity. }
        rewrite EQB.
        apply (b_chain R). apply step_sb'_step; [constructor |].
        intros side'. apply step_sb'_guard_l'. intros side''.
        apply CIH.
        eapply gf_bind; [reflexivity | reflexivity |].
        intros z. eapply gf_guard; [reflexivity | apply G].
      + (* another event *)
        rewrite EQ, EQ', interp_mrecS_ext, interp_vis,
          interp_keep_ext, interp_mrecS_bind.
        apply (sb'_clo_bind_lift_eq (R := R)).
        * symmetry. apply interp_mrecS_translate.
        * intros side' x.
          rewrite interp_guard, interp_mrecS_guard.
          apply step_sb'_guard_l'. intros side''.
          apply CIH. apply G.
    - (* a choice *)
      rewrite EQ, EQ', interp_mrecS_br, !interp_br.
      unfold Monad.bind, Monad_ctree. rewrite interp_mrecS_bind.
      apply (sb'_clo_bind_lift_eq (R := R)).
      * symmetry. apply interp_mrecS_branch'.
      * intros side' x.
        rewrite interp_guard, interp_mrecS_guard.
        apply step_sb'_guard_l'. intros side''.
        apply CIH. apply G.
    - rewrite EQ', interp_guard, interp_mrecS_guard.
      apply step_sb'_guard_r'. exact IH.
  Qed.

  Theorem interp_interp_mrecS {X} (t : ctree (D +' E) B X) :
    interp h (interp_mrecS ctx t) ≃ interp_mrecS ctxI (interp keep_call t).
  Proof.
    rewrite <- (sbisim_guard (interp h (interp_mrecS ctx t))).
    rewrite <- (sbisim_guard (interp_mrecS ctxI (interp keep_call t))).
    apply interp_interp_mrecS_aux, gframes_refl.
  Qed.

  Corollary interp_mrecS_knot {Z} (d : D Z) :
    interp h (mrecS ctx d) ≃ mrecS ctxI d.
  Proof. apply interp_interp_mrecS. Qed.

End Stateless.
