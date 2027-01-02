(*|
=======================================
Soundness of probabilistic bisimilarity
=======================================

Over [pset], where weights are forgotten, the transition of a tree is the set of
all its moves. If any branch of a [Br] may be taken, these are the moves that
[trans] makes one at a time, so the two bisimilarities are the same relation:

    pbisim (M := pset) L s u  <->  sbisim L s u

On trees and equal labels, [≃p] is then [≃].

.. coq:: none
|*)

From Coinduction Require Import all.

From CTree Require Import
     CTree
     Utils
     Eq.Equ
     Eq.Main.Trans
     Eq.Main.SBisim
     Event.Sum
     Event.Prob
     Eq.Prob.Trans
     Eq.Prob.PBisim.

Import CTree.
Import EquNotations.

Set Implicit Arguments.

(*|
Any branch may be taken. The hint is local: a draw of [draw pset] lists the
branches that it allows, and there the two relations differ.
|*)
#[local] Hint Extern 0 (MonadBr _ pset) => exact (fun _ _ _ => True) : typeclass_instances.

(*|
A state makes the same moves in both systems. A limit of sets is their union, so
a move of [pnext t] lies behind finitely many silent nodes, as in [trans]. The
two agree up to [Seq], since [trans] is closed under [≅] and [pnext] is not.
|*)
Lemma trans_ptrans {E B : Type -> Type} {X : Type} (s : S E B X) l s' :
  trans l s s' <-> exists s'', (ptrans (M := pset) s (l, s'') \/ answers s (l, s'')) /\ Seq s' s''.
Proof.
  split.
  - intro TR. enough (H : forall u, Seq s u ->
      exists s'', (ptrans (M := pset) u (l, s'') \/ answers u (l, s'')) /\ Seq s' s'') by now apply H.
    induction TR as [Y c x k l t t' s' H H' _ IH | t t' s' l H _ IH | t t' s' H H' | Y e t k H | Y e x k t H
                    | r t s' H H']; intros u EQ; dependent destruction EQ;
      try (pose proof (proj2 (pnext_unfold (M := pset) u)) as N; rewrite EQ, (ctree_eta u) in H;
           destruct (observe u); inv_equ H).
    + destruct (IH (Active (k0 x))) as (s'' & [Hm | []] & ?); [now rewrite H', EQ0|].
      exists s''. split; [left; apply N; now exists x | assumption].
    + destruct (IH (Active t0)) as (s'' & [Hm | []] & ?); [now rewrite H|].
      exists s''. split; [left; now apply N | assumption].
    + exists (Active t0). split; [left; now apply N | now rewrite H', H].
    + exists (Passive e k0). split; [left; now apply N | symmetry; now constructor].
    + exists (Active (g x)). split; [right; now exists x | now rewrite <- H, EQ].
    + exists (Active Stuck). split; [left; now apply N | now rewrite H'].
  - intros (s'' & Hm & ->). destruct s as [t | A e k].
    + destruct Hm as [[n Hn] | []]. revert t Hn; induction n as [|n IH]; intros t Hn; [destruct Hn|].
      rewrite (ctree_eta t). cbn in Hn. destruct (observe t); cbn in Hn; try injection Hn as <- <-;
        [| destruct Hn | | | | destruct Hn as (y & _ & Hn); apply trans_br with y]; etrans.
    + destruct Hm as [[] | [a Hm]]. injection Hm as -> ->. apply trans_rcv.
Qed.

(*|
Only a waiting state receives an answer, so a draw is never matched by one.
|*)
Lemma draw_answer {E F C D : Type -> Type} {X Y : Type} (L : lrel E F X Y)
    {s : S E C X} {u : S F D Y} {l s' l' u'} :
  ptrans (M := pset) s (l, s') -> answers u (l', u') -> L l l' -> False.
Proof.
  intros Hm Hn HL. destruct s as [t | ], u as [| A f h]; try contradiction. destruct Hn as [b [= -> ->]].
  dependent destruction HL. eapply trans_rcv_active_inv, trans_ptrans. now eauto.
Qed.

Theorem pbisim_sbisim {E F C D : Type -> Type} {X Y : Type} (L : lrel E F X Y)
    (s : S E C X) (u : S F D Y) :
  pbisim (M := pset) L s u <-> sbisim L s u.
Proof.
  split.
  - unfold sbisim. revert s u. coinduction R CIH. intros s u [[Fp Bp] [Fa Ba]]%pbisim_unfold.
    split; intros l s' (s'' & [Hm | Hm] & EQ)%trans_ptrans;
      [apply Fp in Hm | apply Fa in Hm | apply Bp in Hm | apply Ba in Hm];
      destruct Hm as ([l' u'] & Hn & Hl & Hs); exists l', u'; (split; [apply trans_ptrans; now eauto |]);
      (split; [rewrite EQ; now apply CIH | first [exact Hl | now apply flipL_flip]]).
  - unfold pbisim. revert s u. coinduction R CIH. intros s u [Fw Bw]%(gfp_fp (sb L)).
    split; split; intros [l s'] Hm;
      (first [destruct (Fw l s') as (l' & u' & (u'' & Hn & EQ)%trans_ptrans & HR & HL)
             |destruct (Bw l s') as (l' & u' & (u'' & Hn & EQ)%trans_ptrans & HR & HL)];
       [apply trans_ptrans; now eauto |]);
      rewrite EQ in HR; exists (l', u''); (split; [| split; [first [exact HL | now apply flipL_flip] | now apply CIH]]);
      destruct Hn as [Hn | Hn]; try exact Hn; exfalso;
      first [exact (draw_answer Hm Hn HL) | exact (draw_answer Hn Hm (proj2 (flipL_flip _ _ _) HL))].
Qed.
