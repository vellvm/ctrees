(*|
===============================
Almost sure termination in pGCL
===============================

The rule for [CTree.iter] ([Eq.Prob.Termination]) as a rule for [While]: a bound
on the expected number of rounds.

.. coq:: none
|*)

From Stdlib Require Import QArith Lqa ZArith Lia Strings.String.

From CTree Require Import
     CTree
     Eq.Main.Trans
     Event.Sum
     Utils.Classes
     Utils.StringEnv
     Event.Prob
     Eq.Prob.Trans
     Eq.Prob.Termination.

From CTreePGCL Require Import Lang.

Import ProbNotations.
Import CutNotations.

Set Implicit Arguments.

Local Open Scope Q_scope.

(*|
[c] returns with probability one from [s].
|*)
Definition halts (c : com spmf) (s : store) : Prop := lossless (pnext (M := spmf) (⟦c⟧ s)).

(*|
If a round costs [1] and [T] bounds the expected cost of what remains, then the
loop ends almost surely wherever [T] is finite. [T] may be infinite elsewhere,
which takes the place of an invariant. A command denotes a tree, so the lemmas on
trees compute both hypotheses for its body.
|*)
Theorem while_halts (b : store -> bool) (c : com spmf) (T : store -> cut) (s : store) (r : Q) :
  (forall s, b s = true -> halts c s) ->
  (forall s, b s = true -> expected (⟦c⟧ s) (fun s' => cone +c T s') <=c T s) ->
  T s <=c cbelow r -> halts (While b c) s.
Proof.
  intros Hc HT Hr. apply lossless_iter with (T := T) (r := r); [| |exact Hr]; intro s'; destruct (b s') eqn:Hb.
  - apply lossless_pnext_bind; [now apply Hc | intro; apply lossless_pnext_ret].
  - apply lossless_pnext_ret.
  - eapply cle_trans; [apply expected_bind|]. eapply cle_trans; [|now apply HT].
    apply expected_mono. intro x. exact (expected_ret (inl x) _).
  - eapply cle_trans; [exact (expected_ret (inr s') _) | easy].
Qed.

(*|
Example
-------
Count down from any number, where each decrement happens with probability [p]:

    while (0 < x) { x := x - 1 [p] skip }

The number of rounds has no bound, and no bound on the chance to end holds in
every state, but [x / p] rounds are expected.
|*)
Definition countdown (x : string) (p : prob) : com spmf :=
  While (fun s => Nat.ltb 0 (lookup x s))
    (Choice (bernoulli p) (Assign x (fun s => pred (lookup x s))) Skip).

Theorem countdown_halts x (p : prob) s : 0 < p -> halts (countdown x p) s.
Proof.
  intro Hp. pose proof (prob_range p). set (N := fun s => inject_Z (Z.of_nat (lookup x s))).
  assert (HN : forall s, 0 <= N s / p).
  { intro. apply Qle_shift_div_l; [assumption|]. unfold N, Qle; cbn; lia. }
  apply while_halts with (T := fun s => cbelow (N s / p)) (r := N s / p); [| |apply cle_refl]; clear s; intros s Hs.
  - apply lossless_pnext_br; [apply lossless_bernoulli | intros []; apply lossless_pnext_ret].
  - set (s' := update x (pred (lookup x s)) s).
    assert (HS : N s == N s' + 1).
    { apply Nat.ltb_lt in Hs. unfold N, s', update. unfold lookup at 2. cbn [List.find fst].
      rewrite String.eqb_refl. cbn [snd]. unfold Qeq; cbn; lia. }
    assert (HU : p * (N s / p) == p * (N s' / p) + 1) by (rewrite HS; field; lra).
    pose proof (HN s). pose proof (HN s').
    eapply cle_trans; [apply expected_br|]. intros q (Hq & a & b & Ha & Hb & ?). split; [assumption|].
    assert (a <= p * (1 + N s' / p)).
    { destruct Ha as [|(_ & y & Hy & ?)]; [nra|].
      apply expected_ret, (@cbelow_add_le 1 (N s' / p)) in Hy as [_ ?]; [nra | lra | assumption]. }
    assert (b <= (1 - p) * (1 + N s / p)).
    { destruct Hb as [|(_ & y & Hy & ?)]; [nra|].
      apply expected_ret, (@cbelow_add_le 1 (N s / p)) in Hy as [_ ?]; [nra | lra | assumption]. }
    lra.
Qed.
