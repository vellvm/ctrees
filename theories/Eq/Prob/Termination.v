(*|
================================
Almost sure termination of loops
================================

A loop ends almost surely when its transition is [lossless]. [lossless_iter]
proves it from a bound on the expected number of rounds. Loops that end almost
surely but take infinitely many rounds on average, such as a symmetric random
walk, need another argument.

.. coq:: none
|*)

From Stdlib Require Import Setoid Morphisms QArith Qminmax Lqa ZArith Lia.

From CTree Require Import
     CTree
     Eq.Main.Trans
     Event.Sum
     Event.Prob
     Utils.Classes
     Eq.Prob.Trans.

Import CTree.
Import ProbNotations.
Import CutNotations.

Set Implicit Arguments.

Local Open Scope Q_scope.

(*|
.. coq::
|*)
Section Lossless.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.
  Context {E B : Type -> Type} {W : MonadBr B M}.

  Lemma lossless_pnext_ret {X} (x : X) : lossless (pnext (Ret x : ctree E B X)).
  Proof. unfold lossless. rewrite pnext_ret. apply lossless_ret. Qed.

  Lemma lossless_pnext_bind {X Y} (t : ctree E B X) (k : X -> ctree E B Y) :
    lossless (pnext t) -> (forall x, lossless (pnext (k x))) -> lossless (pnext (CTree.bind t k)).
  Proof.
    intros Ht Hk. unfold lossless. rewrite pnext_bind. apply lossless_bind; [exact Ht|].
    intros [[] ?]; [apply lossless_ret .. | apply Hk].
  Qed.

  Lemma lossless_pnext_br {X Y} (c : B Y) (k : Y -> ctree E B X) :
    lossless (mbr c) -> (forall y, lossless (pnext (k y))) -> lossless (pnext (Br c k)).
  Proof. intros Hc Hk. unfold lossless. rewrite pnext_br. now apply lossless_bind. Qed.
End Lossless.

Section Expected.
  (* the carrier must hold moves, which live above the types of the branches *)
  Universes u v.
  Context {E B : Type -> Type} {W : MonadBr@{_ _ u v} B spmf@{u v}}.

(*|
The expected value of [F] on what [t] returns in its first transition.
|*)
  Definition expected {X} (t : ctree E B X) (F : X -> cut) : cut :=
    expect (pnext t) (fun m => match fst m with val x => F x | _ => czero end).

  Lemma expected_mono {X} (t : ctree E B X) F G : (forall x, F x <=c G x) -> expected t F <=c expected t G.
  Proof. intro H. apply (expect_mono (pnext t)). intros [[] ?]; [apply cle_refl .. | apply H]. Qed.

  Lemma expected_ret {X} (x : X) F : expected (Ret x) F <=c F x.
  Proof. exact (proj1 (expect_peq _ (pnext_ret x))). Qed.

  Lemma expected_bind {X Y} (t : ctree E B X) (k : X -> ctree E B Y) F :
    expected (CTree.bind t k) F <=c expected t (fun x => expected (k x) F).
  Proof.
    eapply cle_trans; [apply (proj1 (expect_peq _ (pnext_bind t k)))|].
    apply (expect_mono (pnext t)). intros [[] ?]; apply cle_refl.
  Qed.

  Lemma expected_br {X Y} (c : B Y) (k : Y -> ctree E B X) F :
    expected (Br c k) F <=c expect (mbr c) (fun y => expected (k y) F).
  Proof. exact (proj1 (expect_peq _ (pnext_br c k))). Qed.

(*|
[k] may diverge from what [t] never returns.
|*)
  Lemma lossless_pnext_bind_post {X Y} (P : X -> bool) (t : ctree E B X) (k : X -> ctree E B Y) :
    lossless (pnext t) -> expected t (fun x => if P x then czero else cone) <=c czero ->
    (forall x, P x = true -> lossless (pnext (k x))) -> lossless (pnext (CTree.bind t k)).
  Proof.
    intros Ht HP Hk. apply lossless_mass.
    eapply cle_trans; [|apply (proj2 (expect_peq _ (pnext_bind t k)))].
    eapply cle_trans; [exact (proj2 Ht (fun _ => cone))|].
    (* each [x] either goes on to return, or has weight zero *)
    eapply cle_trans; [apply (expect_mono (pnext t)) with (G := fun m => expect (bind_move k m) (fun _ => cone)
      +c match fst m with val x => if P x then czero else cone | _ => czero end)|].
    - intros [[| | |x] ?]; [apply cadd_l .. |]. cbn [fst]. destruct (P x) eqn:Hx; [|apply cadd_r].
      eapply cle_trans; [exact (proj2 (Hk x Hx) (fun _ => cone)) | apply cadd_l].
    - eapply cle_trans; [apply expect_add_le|]. intros q (? & a & b & [Ha|Ha] & [Hb|Hb] & ?); try destruct (HP _ Hb).
      + exfalso; lra.
      + apply (cut_down _ Ha); [assumption | lra].
  Qed.

  Context {I R : Type} (step : I -> ctree E B (I + R)).

(*|
What a loop returns weighs at most any [V] that absorbs one more round.
|*)
  Lemma expected_iter (V : I -> cut) (F : R -> cut) :
    (forall j, expected (step j) (fun x => match x with inl j' => V j' | inr r => F r end) <=c V j) ->
    forall i, expected (CTree.iter step i) F <=c V i.
  Proof.
    intros H i. apply cseq_least. intro n. revert i. induction n as [|n IH]; intro i; [intros q []|].
    eapply cle_trans; [exact (pnext_n_bind (M := spmf) (Datatypes.S n) (step i) (iter_k step) _)|].
    eapply cle_trans; [|apply H].
    apply (expect_mono (pnext (step i))). intros [[| | |[j|r]] ?]; try apply cle_refl. apply IH.
  Qed.

(*|
If every round keeps [Inv], and returns only values in [P], then so does the loop.
This is the hypothesis of [lossless_pnext_bind_post].
|*)
  Corollary expected_iter_inv (Inv : I -> bool) (P : R -> bool) :
    (forall j, Inv j = true -> expected (step j) (fun x =>
      if match x with inl j' => Inv j' | inr r => P r end then czero else cone) <=c czero) ->
    forall i, Inv i = true -> expected (CTree.iter step i) (fun r => if P r then czero else cone) <=c czero.
  Proof.
    intros H i Hi. eapply cle_trans; [apply expected_iter with (V := fun j => if Inv j then czero else cone)|].
    - intro j. destruct (Inv j) eqn:Hj.
      + eapply cle_trans; [|exact (H j Hj)]. apply expected_mono. intros []; apply cle_refl.
      + eapply cle_trans; [|apply (expect_mass (pnext (step j)))]. apply (expect_mono (pnext (step j))).
        intros [[| | |[k|r]] ?]; cbn [fst]; [easy .. | destruct (Inv k) | destruct (P r)]; easy.
    - cbn. now rewrite Hi.
  Qed.

(*|
[T] bounds the expected number of further rounds: each one costs [1]. It may be
infinite where nothing is claimed, which takes the place of an invariant.
|*)
  Theorem lossless_iter (T : I -> cut) (i : I) (r : Q) :
    (forall j, lossless (pnext (step j))) ->
    (forall j, expected (step j) (fun x => match x with inl j' => cone +c T j' | inr _ => czero end) <=c T j) ->
    T i <=c cbelow r -> lossless (pnext (CTree.iter step i)).
  Proof.
    intros Hs HT Hr. set (N := fun n => inject_Z (Z.of_nat n)).
    assert (HN : forall n, 0 <= N n) by (intro; unfold N, Qle; cbn; lia).
    assert (HS : forall n, N (Datatypes.S n) == 1 + N n)
      by (intro; unfold N; now rewrite Nat2Z.inj_succ, <- Z.add_1_l, inject_Z_plus).
    (* from [j], all but [T j / n] of the weight returns *)
    assert (Gap : forall n j, cbelow (N n) <=c T j +c expect (pnext (CTree.iter step j)) (fun _ => cbelow (N n))).
    { induction n as [|n IH]; intro j; [intros q [? H]; change (N 0%nat) with 0 in H; exfalso; lra|].
      eapply cle_trans; [exact (proj2 (Hs j) (fun _ => cbelow (N (Datatypes.S n))))|].
      eapply cle_trans; [|apply cadd_mono; [apply HT | apply (expect_peq _ (pnext_iter step j))]].
      eapply cle_trans; [|apply (expect_add_le (pnext (step j)))].
      apply (expect_mono (pnext (step j))). intros [[| | |[k|x]] ?]; try apply cadd_r.
      2: { eapply cle_trans; [|apply cadd_r]. exact (proj2 (lossless_pnext_ret x) (fun _ => cbelow (N (Datatypes.S n)))). }
      eapply cle_trans; [|apply cadd_assoc]. eapply cle_trans with (v := cone +c cbelow (N n)).
      { intros q [? ?]. rewrite HS in *. apply cbelow_add; [lra | apply HN | now split]. }
      apply cadd_mono; [apply cle_refl|]. eapply cle_trans; [apply (IH k)|]. apply cadd_mono; [apply cle_refl|].
      eapply cle_trans; [|exact (proj2 (pnext_guard _) _)]. apply (expect_mono (pnext (CTree.iter step k))).
      intros _ q [? ?]. split; [|rewrite HS]; lra. }
    (* any weight [y < 1] returns: take more than [r / (1 - y)] rounds *)
    apply lossless_mass. intros y [Hy Hy'].
    destruct (@Qarchimedean_scale (Qmax r 0) (1 - y)) as [n Hn]; [lra|]. fold (N n) in Hn.
    pose proof (Q.le_max_l r 0). pose proof (Q.le_max_r r 0).
    assert (0 <= N n * y) by (apply Qmult_le_0_compat; [apply HN | assumption]).
    destruct (Gap n i (N n * y + Qmax r 0)) as (_ & a & b & Ha & Hb & ?); [split; lra|].
    assert (a <= Qmax r 0) by (destruct Ha as [|Ha]; [|apply Hr in Ha as [_ ?]]; lra).
    destruct Hb as [|Hb]; [exfalso; lra|].
    apply (expect_mono _ _ (fun _ => cscal (N n) cone)), (expect_scal_le _ _ (HN n)) in Hb as (_ & x & Hx & ?).
    - apply (cut_down _ Hx); [assumption|]. apply Qlt_le_weak, (@Qmult_lt_l _ _ (N n)); [specialize (HN n); nra | lra].
    - intros _ z [? ?]. apply (@cbelow_scal _ 1); [apply HN | apply cle_refl | split; lra].
  Qed.

(*|
A loop that ends at each round with a weight above [e] runs at most [1 / e]
rounds on average.
|*)
  Corollary lossless_iter_often (e : Q) : 0 < e ->
    (forall j, lossless (pnext (step j))) ->
    (forall j, expect (pnext (step j)) (fun m => match fst m with val (inl _) => czero | _ => cone end) e) ->
    forall i, lossless (pnext (CTree.iter step i)).
  Proof.
    intros He Hs H i. assert (0 < / e) by (now apply Qinv_lt_0_compat). assert (/ e * e == 1) by (field; lra).
    apply lossless_iter with (T := fun _ => cbelow (/ e)) (r := / e); [exact Hs | intros j q Hq | apply cle_refl].
    split; [exact (cut_pos _ _ Hq)|]. apply Qnot_le_lt. intro Hqe.
    (* the weights of going on, [q], and of ending, [e], would exceed [1] *)
    destruct (cut_open _ _ Hq) as (q' & ? & Hq'). set (V := 1 + / e). assert (HV : V == 1 + / e) by reflexivity. clearbody V.
    enough (K : cbelow V V) by (destruct K; lra).
    apply (expect_const_le (pnext (step j))). eapply expect_mono; cycle 1.
    - apply (proj2 (expect_super (pnext (step j))) 1 V); [lra .. |]. split; [lra|].
      exists ((q + q') * (1#2)), 1. repeat split; [right; split; [lra | exists q'; split; [exact Hq' | lra]] | | lra].
      right; split; [lra | exists e; split; [apply H | rewrite HV; lra]].
    - intros [[| | |[k|x]] ?] y (? & a & b & Ha & Hb & ?); cbn [fst] in *; (split; [assumption|]).
      4: destruct Ha as [|(_ & ? & Ha & ?)], Hb as [|(_ & ? & [] & _)]; try apply cbelow_add_le in Ha as [_ ?]; lra.
      all: destruct Ha as [|(_ & ? & [] & _)], Hb as [|(_ & ? & [? ?] & ?)]; nra.
  Qed.
End Expected.
Arguments expected_ret {E B W X} x F.

(*|
A draw of [d], repeated until it says [true].
|*)
Theorem exits_spmf (d : spmf bool) : lossless d -> possible d (fun b => b) -> exits d.
Proof.
  intros Hd Hp A m n Hn. destruct (cut_open _ _ Hp) as (e & He & Hde).
  set (step := fun _ : unit =>
    Br (d : draw spmf bool) (fun b : bool => Ret (if b then inr tt else inl tt)) : ctree void1 (draw spmf) (unit + unit)).
  assert (H : lossless (pnext (CTree.iter step tt))).
  { apply lossless_iter_often with (e := e); [exact He | intros [] ..].
    - apply lossless_pnext_br; [exact Hd | intro; apply lossless_pnext_ret].
    - apply (expect_peq _ (pnext_br _ _)). revert Hde. apply (expect_mono d).
      intros []; intros q Hq; now apply (expect_peq _ (pnext_ret _)). }
  rewrite <- (pbind_lossless m H). apply pnext_iter_bind_least with (v := fun _ => n). intros [].
  unfold step at 1. rewrite pnext_br, pbind_assoc. etransitivity; [|exact Hn].
  apply pbind_mono; [reflexivity | intros []; rewrite pnext_ret, pbind_ret_l]; cbn [fst]; [|reflexivity].
  apply (pbind_lossless m (lossless_pnext_ret tt)).
Qed.
