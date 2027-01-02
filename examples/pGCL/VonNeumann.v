(*|
=============================
A fair coin from a biased one
=============================

Von Neumann's extractor (Various techniques used in connection with random
digits, 1951): toss a biased coin [c] twice, start again as long as both tosses
agree, and answer with the first one.

    x := 0; y := 0;
    while (x = y) {
      x := 1 [c] x := 0;
      y := 1 [c] y := 0
    }

The program is equivalent to one toss of a fair coin, in every carrier whose
independent draws commute, for every coin [c] that always answers and whose two
draws, repeated, almost surely differ at some point. Weights appear only at the
end, in the corollaries for [spmf].

.. coq:: none
|*)

From Stdlib Require Import Setoid Morphisms QArith PeanoNat Strings.String.

From CTree Require Import
     CTree
     Eq.Main.Trans
     Event.Sum
     Utils.Classes
     Utils.StringEnv
     Event.Prob
     Eq.Prob.Trans
     Eq.Prob.PBisim
     Eq.Prob.Termination.

From CTreePGCL Require Import Lang.

Import ProbNotations.
Import CutNotations.
Import PBisimNotations.

Set Implicit Arguments.

Local Open Scope Q_scope.
Local Open Scope string_scope.

(*|
Stores
------
|*)
Definition bit (b : bool) : nat := if b then 1%nat else 0%nat.
Definition agree (s : store) : bool := Nat.eqb (lookup "x" s) (lookup "y" s).
Definition set2 (a b : nat) (s : store) : store := update "y" b (update "x" a s).

Lemma lookup_update x v s : lookup x (update x v s) = v.
Proof. unfold lookup, update. cbn [List.find fst]. now rewrite String.eqb_refl. Qed.

Lemma agree_set2 a b s : agree (set2 (bit a) (bit b) s) = negb (xorb a b).
Proof. now destruct a, b. Qed.

Lemma set2_set2 a b c d s : set2 a b (set2 c d s) = set2 a b s.
Proof.
  assert (H : forall (f g : string * nat -> bool) l,
    List.filter f (List.filter g (List.filter f (List.filter g l))) = List.filter f (List.filter g l)).
  { intros f g l. induction l as [|p l IH]; [reflexivity|]. cbn.
    destruct (g p) eqn:G; cbn; [|exact IH]. destruct (f p) eqn:F; cbn; [|exact IH].
    rewrite G; cbn. rewrite F. now rewrite IH. }
  unfold set2, update at 1 2 5 6. cbn. do 2 f_equal. apply H.
Qed.

Section VonNeumann.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

(*|
Programs
--------
|*)
  Definition toss (x : string) (c : M bool) : com M :=
    Choice c (Assign x (fun _ => 1%nat)) (Assign x (fun _ => 0%nat)).

  Definition von_neumann (c : M bool) : com M :=
    Seq (Assign "x" (fun _ => 0%nat)) (Seq (Assign "y" (fun _ => 0%nat))
      (While agree (Seq (toss "x" c) (toss "y" c)))).

  Definition fair_coin (h : M bool) : com M :=
    Choice h (Seq (Assign "x" (fun _ => 1%nat)) (Assign "y" (fun _ => 0%nat)))
             (Seq (Assign "x" (fun _ => 0%nat)) (Assign "y" (fun _ => 1%nat))).

  Definition differ (c : M bool) : M bool := c >>=p (fun a => c >>=p (fun b => ret (xorb a b))).

  Abbreviation moves := (M (label void1 store * S void1 (draw M) store)).

  Lemma pnext_toss x c s :
    pnext (⟦toss x c⟧ s) ==p (c >>=p (fun b => ret (val (update x (bit b) s), Active Stuck)) : moves).
  Proof.
    etransitivity; [apply pnext_br|]. apply pbind_proper; [reflexivity|]. intros []; apply pnext_ret.
  Qed.

(*|
The loop
--------
|*)
  Section Extractor.
    Context {CM : SPMFComm M} (c h : M bool) (Hc : lossless c) (Hh : fair h) (Hx : exits (differ c)).

(*|
Exchanging the two draws exchanges the two answers, so the answer may as well
come from [h].
|*)
    Lemma differ_fair {A} (D : bool -> M A) (n : M A) :
      c >>=p (fun a => c >>=p (fun b => if xorb a b then D a else n)) ==p
      c >>=p (fun a => c >>=p (fun b => if xorb a b then h >>=p D else n)).
    Proof.
      destruct Hh as [Hl Hn].
      set (round := fun D : bool -> M A => c >>=p (fun a => c >>=p (fun b => if xorb a b then D a else n))).
      assert (Swap : round D ==p round (fun a => D (negb a))).
      { unfold round. rewrite (pbind_comm c c).
        apply pbind_proper; [reflexivity | intro a]. apply pbind_proper; [reflexivity | intro b].
        now destruct a, b. }
      transitivity (h >>=p (fun t => round (fun a => D (xorb t a)))).
      { symmetry. etransitivity; [| exact (pbind_lossless (round D) Hl)].
        apply pbind_proper; [reflexivity | intros []; [now symmetry | reflexivity]]. }
      unfold round. rewrite (pbind_comm h c). apply pbind_proper; [reflexivity | intro a].
      rewrite (pbind_comm h c). apply pbind_proper; [reflexivity | intro b].
      destruct (xorb a b); [| now apply pbind_lossless]. destruct a.
      - rewrite <- Hn at 2. rewrite pbind_assoc. apply pbind_proper; [reflexivity | intro t].
        rewrite pbind_ret_l. now destruct t.
      - apply pbind_proper; [reflexivity | intro t]. now destruct t.
    Qed.

    Let body (s : store) : ctree void1 (draw M) (store + store) :=
      if agree s then CTree.bind (⟦Seq (toss "x" c) (toss "y" c)⟧ s) (fun s' => Ret (inl s')) else Ret (inr s).
    Let loop (s : store) : ctree void1 (draw M) store := CTree.iter body s.
    Let answer (s : store) (a : bool) : moves := ret (val (set2 (bit a) (bit (negb a)) s), Active Stuck).

    Lemma body_agree {A} s (g : label void1 (store + store) * S void1 (draw M) (store + store) -> M A) :
      agree s = true ->
      pnext (body s) >>=p g ==p
      c >>=p (fun a => c >>=p (fun b => g (val (inl (set2 (bit a) (bit b) s)), Active Stuck))).
    Proof.
      intro Hs. unfold body. rewrite Hs, pnext_bind. cbn [denote].
      rewrite pnext_bind, pnext_toss, !pbind_assoc.
      apply pbind_proper; [reflexivity | intro a]. rewrite pbind_ret_l. cbn [bind_move fst].
      rewrite pnext_toss, !pbind_assoc.
      apply pbind_proper; [reflexivity | intro b]. rewrite pbind_ret_l. cbn [bind_move fst].
      now rewrite pnext_ret, pbind_ret_l.
    Qed.

    Lemma body_differ {A} s (g : label void1 (store + store) * S void1 (draw M) (store + store) -> M A) :
      agree s = false -> pnext (body s) >>=p g ==p g (val (inr s), Active Stuck).
    Proof. intro Hs. unfold body. now rewrite Hs, pnext_ret, pbind_ret_l. Qed.

    Lemma loop_differ s : agree s = false -> pnext (loop s) ==p ret (val s, Active Stuck).
    Proof. intro Hs. unfold loop. rewrite pnext_iter, (body_differ _ _ Hs). apply pnext_ret. Qed.

    Lemma loop_set2 a b s : agree s = true -> agree (set2 a b s) = true ->
      pnext (loop (set2 a b s)) ==p pnext (loop s).
    Proof.
      intros Hs Hs'. unfold loop. rewrite !pnext_iter, (body_agree _ _ Hs), (body_agree _ _ Hs').
      apply pbind_proper; [reflexivity | intro]. apply pbind_proper; [reflexivity | intro].
      now rewrite set2_set2.
    Qed.

    Lemma loop_agree s : agree s = true ->
      pnext (loop s) ==p c >>=p (fun a => c >>=p (fun b => if xorb a b then answer s a else pnext (loop s))).
    Proof.
      intro Hs. unfold loop at 1. rewrite pnext_iter, (body_agree _ _ Hs).
      apply pbind_proper; [reflexivity | intro a]. apply pbind_proper; [reflexivity | intro b].
      cbn [bind_move fst iter_k]. rewrite pnext_guard. fold (loop (set2 (bit a) (bit b) s)).
      pose proof (agree_set2 a b s) as Hab. destruct (xorb a b) eqn:H; cbn [negb] in Hab.
      - rewrite (loop_differ _ Hab). unfold answer. now destruct a, b.
      - now apply loop_set2.
    Qed.

(*|
The least solution of the loop is below the fair answer, and it is above since
each round adds a share of that answer until a round exits.
|*)
    Lemma loop_fair s : agree s = true -> pnext (loop s) ==p h >>=p answer s.
    Proof.
      intro Hs. split.
      - set (v := fun s => if agree s then h >>=p answer s else ret (val s, Active Stuck) : moves).
        enough (H : forall s, pnext (loop s) <=p v s) by (specialize (H s); unfold v in H; now rewrite Hs in H).
        clear s Hs. apply pnext_iter_least. intro s. destruct (agree s) eqn:Hs.
        + rewrite (body_agree _ _ Hs). cbn [fst].
          transitivity (c >>=p (fun a => c >>=p (fun b => if xorb a b then answer s a else h >>=p answer s))).
          * apply pbind_mono; [reflexivity | intro a]. apply pbind_mono; [reflexivity | intro b].
            unfold v. rewrite agree_set2. destruct (xorb a b) eqn:H; cbn.
            -- unfold answer. now destruct a, b.
            -- apply pbind_mono; [reflexivity | intro]. unfold answer. now rewrite set2_set2.
          * rewrite differ_fair. unfold v. rewrite Hs. etransitivity; [|apply (pbind_lossless _ Hc)].
            apply pbind_mono; [reflexivity | intro a]. etransitivity; [|apply (pbind_lossless _ Hc)].
            apply pbind_mono; [reflexivity | intro b]. now destruct (xorb a b).
        + rewrite (body_differ _ _ Hs). unfold v. rewrite Hs. cbn. apply pnext_ret.
      - apply Hx. etransitivity; [| exact (proj2 (loop_agree _ Hs))]. rewrite differ_fair. unfold differ. rewrite pbind_assoc.
        apply pbind_mono; [reflexivity | intro a]. rewrite pbind_assoc.
        apply pbind_mono; [reflexivity | intro b]. now rewrite pbind_ret_l.
    Qed.

    Lemma pnext_von_neumann s : pnext (⟦von_neumann c⟧ s) ==p h >>=p answer s.
    Proof.
      transitivity (pnext (loop (set2 0 0 s))); [now apply pnext_observe|].
      rewrite loop_fair by reflexivity. apply pbind_proper; [reflexivity | intro a].
      unfold answer. now rewrite set2_set2.
    Qed.

    Theorem von_neumann_fair (s : store) : ⟦von_neumann c⟧ s ≃p ⟦fair_coin h⟧ s.
    Proof.
      apply pnext_pbisim. rewrite pnext_von_neumann. symmetry.
      etransitivity; [apply pnext_br|]. apply pbind_proper; [reflexivity|].
      intros []; (etransitivity; [|apply pnext_ret]); now apply pnext_observe.
    Qed.

(*|
The binary branch of the library, read as the coin [h].
|*)
    #[local] Instance coin_B2 : MonadBr B2 M := fun X c => match c in B2 X return M X with branch2 => h end.

    Theorem von_neumann_coin (s : store) :
      CTree.map (lookup "x") (⟦von_neumann c⟧ s) ≃p (Br branch2 (fun b => Ret (bit b)) : ctree void1 B2 nat).
    Proof.
      apply pbisim_active. eapply prel_proper.
      - symmetry. unfold CTree.map. rewrite pnext_bind, pnext_von_neumann. apply pbind_assoc.
      - symmetry. apply pnext_br.
      - eapply prel_bind; [now apply prel_eq|]. intros a ? <-.
        eapply prel_proper; [symmetry; etransitivity; [apply pbind_ret_l | apply pnext_ret] | symmetry; apply pnext_ret |].
        apply prel_ret. split; [constructor; now destruct a | apply pbisim_stuck].
    Qed.
  End Extractor.

(*|
One toss determines its coin.
|*)
  Theorem toss_inj (x : string) (c d : M bool) (s : store) : ⟦toss x c⟧ s ≃p ⟦toss x d⟧ s <-> c ==p d.
  Proof.
    split.
    - intros H%pbisim_labels.
      set (read := fun l : label void1 store =>
        ret (match l with val s => Nat.eqb (lookup x s) 1 | _ => false end) : M bool).
      assert (Read : forall c, pnext (⟦toss x c⟧ s) >>=p (fun m => ret (fst m)) >>=p read ==p c).
      { intro e. rewrite pnext_toss, !pbind_assoc. rewrite <- (pbind_ret_r _ e) at 2.
        apply pbind_proper; [reflexivity | intro b]. rewrite !pbind_ret_l. unfold read. cbn [fst].
        rewrite lookup_update. now destruct b. }
      now rewrite <- (Read c), H, Read.
    - intro H. apply pnext_pbisim. now rewrite !pnext_toss, H.
  Qed.
End VonNeumann.

(*|
Weights
-------
|*)
Corollary von_neumann_spmf (c : spmf bool) (s : store) :
  lossless c -> possible c (fun b => b) -> possible c negb ->
  ⟦von_neumann c⟧ s ≃p ⟦fair_coin (bernoulli half)⟧ s.
Proof.
  intros Hc H1 H0. apply von_neumann_fair; [assumption | exact fair_bernoulli |].
  apply exits_spmf.
  - apply lossless_bind; [assumption | intro a]. apply lossless_bind; [assumption | intro b]. apply lossless_ret.
  - apply (possible_bind _ _ _ _ H1). intros a Ha. apply (possible_bind _ _ _ _ H0). intros b Hb.
    apply possible_ret. now destruct a, b.
Qed.

Corollary von_neumann_bernoulli (p : prob) (s : store) : 0 < p < 1 ->
  ⟦von_neumann (bernoulli p)⟧ s ≃p ⟦fair_coin (bernoulli half)⟧ s.
Proof.
  intros [? ?]. apply von_neumann_spmf; [apply lossless_bernoulli | apply possible_bernoulli ..]; auto.
Qed.

Corollary biased_not_fair (p : prob) (s : store) : ~ p == 1#2 ->
  ~ ⟦toss "x" (bernoulli p)⟧ s ≃p ⟦toss "x" (bernoulli half)⟧ s.
Proof. intros Hp H%toss_inj%bernoulli_inj. exact (Hp H). Qed.
