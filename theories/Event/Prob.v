(** * Probabilistic branching *)

(** The meaning of a random branch is a subdistribution over its outcomes. This
    file fixes what a carrier [M] of subdistributions must provide, and builds
    one, [spmf], from the rationals alone. Two more carriers, [pset] and [family],
    and a few distributions built from coins show how general the interface is.

    The interface is that of Lochbihler's type of discrete subprobability
    distributions (Probabilistic Functions and Cryptographic Oracles in Higher
    Order Logic, ESOP 2016). Unit and sequencing are those of [Monad]; a branch
    signature [B] gets its meaning from [MonadBr B M]. The names correspond to
    those of the Isabelle theory [SPMF] as follows:
<<
    ret, bind, pzero             return_spmf, bind_spmf, return_pmf None
    ple, plub, prel              ord_spmf (=), lub_spmf, rel_spmf
    pbind_ret_l, pbind_ret_r     return_bind_spmf, bind_return_spmf
    pbind_assoc, pbind_mono      bind_spmf_assoc, bind_spmf_mono'
    pbind_comm, lossless         bind_commute_spmf, lossless_spmf
    pzero_le                     ord_spmf_None
    plub_ub, plub_least          lub_spmf_upper, lub_spmf_least
    pbind_lub_l, pbind_lub_r     bind_lub_spmf, bind_lub_spmf2
    prel_eq, prel_sym            spmf_rel_eq, spmf_rel_conversep
    prel_mono, prel_ret          rel_spmf_mono, return_spmf_parametric
    prel_bind, prel_lub          rel_spmf_bindI, admissible_rel_spmf
    prel_comp                    the relator distributes over composition
                                 (stated in the paper)
>>
    Everything here is universe polymorphic: a carrier has to hold observed moves
    together with the trees that follow them, which live strictly above the types
    that the branches of a tree range over. *)

(* begin hide *)
From Stdlib Require Import Setoid Morphisms QArith Lqa ZArith PeanoNat Lia.
From CTree Require Import Event.Sum Utils.Classes.

Set Implicit Arguments.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
(* end hide *)

(** ** Carriers *)

(** Subdistributions are ordered by approximation; increasing chains have least
    upper bounds. [prel R] is the lifting of [R] to subdistributions. *)
Class SPMF@{u v} (M : Type@{u} -> Type@{v}) {MM : Monad@{u v} M} := {
  pzero : forall {A : Type@{u}}, M A;
  ple   : forall {A : Type@{u}}, M A -> M A -> Prop;
  plub  : forall {A : Type@{u}} (c : nat -> M A), (forall n, ple (c n) (c (S n))) -> M A;
  prel  : forall {A B : Type@{u}}, (A -> B -> Prop) -> M A -> M B -> Prop
}.
Arguments SPMF M {MM}.
Arguments plub {M MM _ A} c Hc.

(** Equality is mutual approximation. *)
Definition peq {M} `{SPMF M} {A} (m n : M A) : Prop := ple m n /\ ple n m.
Definition pchain {M} `{SPMF M} {A} (c : nat -> M A) : Prop := forall n, ple (c n) (c (S n)).

Module ProbNotations.
  Infix "<=p" := ple (at level 70).
  Infix "==p" := peq (at level 70).
  Notation "m >>=p k" := (Classes.bind m k) (at level 58, left associativity).
End ProbNotations.
Import ProbNotations.

(** Continuity of [bind] is stated through upper bounds, which avoids carrying
    around proofs that the sequenced chains are increasing. *)
Class SPMFLaws@{u v} (M : Type@{u} -> Type@{v}) {MM : Monad@{u v} M} {SM : SPMF@{u v} M} : Prop := {
  ple_refl  : forall (A : Type@{u}) (m : M A), m <=p m;
  ple_trans : forall (A : Type@{u}) (m n p : M A), m <=p n -> n <=p p -> m <=p p;
  pzero_le  : forall (A : Type@{u}) (m : M A), pzero <=p m;
  plub_ub   : forall (A : Type@{u}) c (Hc : pchain c) n, c n <=p plub (A := A) c Hc;
  plub_least : forall (A : Type@{u}) c (Hc : pchain c) z,
      (forall n, c n <=p z) -> plub (A := A) c Hc <=p z;

  pbind_mono : forall (A B : Type@{u}) (m n : M A) (k h : A -> M B),
      m <=p n -> (forall a, k a <=p h a) -> m >>=p k <=p n >>=p h;
  pbind_ret_l : forall (A B : Type@{u}) (a : A) (k : A -> M B), ret a >>=p k ==p k a;
  pbind_ret_r : forall (A : Type@{u}) (m : M A), m >>=p (fun a => ret a) ==p m;
  pbind_assoc : forall (A B C : Type@{u}) (m : M A) (k : A -> M B) (h : B -> M C),
      m >>=p k >>=p h ==p m >>=p (fun a => k a >>=p h);
  pbind_zero : forall (A B : Type@{u}) (k : A -> M B), pzero >>=p k <=p pzero;
  pbind_lub_l : forall (A B : Type@{u}) c (Hc : pchain c) (k : A -> M B) z,
      (forall n, c n >>=p k <=p z) -> plub c Hc >>=p k <=p z;
  pbind_lub_r : forall (A B : Type@{u}) (m : M A) (c : A -> nat -> M B)
      (Hc : forall a, pchain (c a)) z,
      (forall n, m >>=p (fun a => c a n) <=p z) -> m >>=p (fun a => plub (c a) (Hc a)) <=p z;

  prel_mono : forall (A B : Type@{u}) (R S : A -> B -> Prop) (m : M A) (n : M B),
      (forall a b, R a b -> S a b) -> prel R m n -> prel S m n;
  prel_eq   : forall (A : Type@{u}) (m n : M A), prel eq m n <-> m ==p n;
  prel_sym  : forall (A B : Type@{u}) (R : A -> B -> Prop) (m : M A) (n : M B),
      prel R m n -> prel (fun b a => R a b) n m;
  prel_comp : forall (A B C : Type@{u}) (R : A -> B -> Prop) (S : B -> C -> Prop)
      (m : M A) (n : M B) (p : M C),
      prel R m n -> prel S n p -> prel (fun a c => exists b, R a b /\ S b c) m p;
  prel_ret  : forall (A B : Type@{u}) (R : A -> B -> Prop) a b, R a b -> prel R (ret a : M A) (ret b);
  prel_bind : forall (A B C D : Type@{u}) (R : A -> B -> Prop) (S : C -> D -> Prop)
      (m : M A) (n : M B) k h,
      prel R m n -> (forall a b, R a b -> prel S (k a) (h b)) -> prel S (m >>=p k) (n >>=p h);
  prel_lub  : forall (A B : Type@{u}) (R : A -> B -> Prop) (c : nat -> M A) (d : nat -> M B)
      (Hc : pchain c) (Hd : pchain d),
      (forall n, prel R (c n) (d n)) -> prel R (plub c Hc) (plub d Hd)
}.
Arguments SPMFLaws M {_ _}.

(** Independent draws commute. A carrier with state does not have this. *)
Class SPMFComm@{u v} (M : Type@{u} -> Type@{v}) {MM : Monad@{u v} M} {SM : SPMF@{u v} M} : Prop :=
  pbind_comm : forall (A B C : Type@{u}) (m : M A) (n : M B) (k : A -> B -> M C),
      m >>=p (fun a => n >>=p (fun b => k a b)) ==p n >>=p (fun b => m >>=p (fun a => k a b)).
Arguments SPMFComm M {_ _}.
Arguments pbind_comm {M MM SM _ A B C} m n k.

Section Derived.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

  #[global] Instance ple_preorder {A} : PreOrder (@ple M _ _ A).
  Proof. split; [exact (@ple_refl M _ _ _ A) | exact (@ple_trans M _ _ _ A)]. Qed.

  #[global] Instance peq_equiv {A} : Equivalence (@peq M _ _ A).
  Proof.
    split.
    - intro m; split; reflexivity.
    - intros m n [? ?]; split; assumption.
    - intros m n p [? ?] [? ?]; split; etransitivity; eassumption.
  Qed.

  #[global] Instance ple_peq_proper {A} : Proper (peq ==> peq ==> iff) (@ple M _ _ A).
  Proof.
    intros m m' [? ?] n n' [? ?]; split; intro.
    - transitivity m; [assumption|]. transitivity n; assumption.
    - transitivity m'; [assumption|]. transitivity n'; assumption.
  Qed.

  #[global] Instance pbind_proper {A B} :
    Proper (peq ==> pointwise_relation A peq ==> peq) (@Classes.bind M MM A B).
  Proof. intros m n [? ?] k h Hk; split; apply pbind_mono; auto; intro a; apply Hk. Qed.

  Lemma prel_proper {A B} (R : A -> B -> Prop) (m m' : M A) (n n' : M B) :
    m ==p m' -> n ==p n' -> prel R m n -> prel R m' n'.
  Proof.
    intros Hm Hn HR.
    apply prel_mono with (R := fun a b => exists b', (exists a', a = a' /\ R a' b') /\ b' = b).
    - intros a b (b' & (a' & -> & r) & ->); exact r.
    - eapply prel_comp; [eapply prel_comp; [|exact HR]|]; apply prel_eq; [now symmetry | assumption].
  Qed.

  Lemma prel_zero {A B} (R : A -> B -> Prop) : prel R (pzero : M A) (pzero : M B).
  Proof.
    eapply prel_proper;
      [split; [apply pbind_zero | apply pzero_le] .. |].
    eapply prel_bind with (R := eq) (k := fun f : Empty_set => match f with end)
      (h := fun f : Empty_set => match f with end); [now apply prel_eq | intros []].
  Qed.
End Derived.

(** ** Nondeterminism *)

(** The set of possible outcomes, without weights. *)
Definition pset (A : Type) : Type := A -> Prop.

#[global] Instance Monad_pset : Monad pset :=
  {| ret A a := fun b => a = b; bind A B m k := fun b => exists a, m a /\ k a b |}.

#[global] Instance SPMF_pset : SPMF pset := {|
  pzero A := fun _ => False;
  ple A m n := forall a, m a -> n a;
  plub A c _ := fun a => exists n, c n a;
  prel A B R m n := (forall a, m a -> exists b, n b /\ R a b) /\ (forall b, n b -> exists a, m a /\ R a b)
|}.

#[global] Instance SPMFLaws_pset : SPMFLaws pset.
Proof.
  constructor; unfold peq, pchain; cbn.
  18: { intros A B C D R S m n k h [H1 H2] HK. split.
        - intros c (a & Ha & Hc). destruct (H1 a Ha) as (b & ? & r).
          destruct (proj1 (HK a b r) c Hc) as (d & ? & ?). eauto.
        - intros d (b & Hb & Hd). destruct (H2 b Hb) as (a & ? & r).
          destruct (proj2 (HK a b r) d Hd) as (c & ? & ?). eauto. }
  all: firstorder (subst; eauto).
Qed.

#[global] Instance SPMFComm_pset : SPMFComm pset.
Proof. unfold SPMFComm, peq; cbn. firstorder. Qed.

(** ** Parameters *)

(** The draws of [M] may depend on a parameter fixed beforehand, such as an
    unknown bias: [bernoulli : family prob spmf bool]. *)
Definition family (I : Type) (M : Type -> Type) (A : Type) : Type := I -> M A.

Section Family.
  Context {I : Type} {M : Type -> Type} {MM : Monad M} {SM : SPMF M}.

  #[global] Instance Monad_family : Monad (family I M) :=
    {| ret A a := fun _ => ret a; bind A B m k := fun i => m i >>=p (fun a => k a i) |}.

  #[global] Instance SPMF_family : SPMF (family I M) := {|
    pzero A := fun _ => pzero;
    ple A m n := forall i, m i <=p n i;
    plub A c Hc := fun i => plub (fun n => c n i) (fun n => Hc n i);
    prel A B R m n := forall i, prel R (m i) (n i)
  |}.

  #[global] Instance SPMFLaws_family {LM : SPMFLaws M} : SPMFLaws (family I M).
  Proof.
    constructor; cbn.
    - intros A m i. apply ple_refl.
    - intros A m n p H K i. eapply ple_trans; eauto.
    - intros A m i. apply pzero_le.
    - intros A c Hc n i. exact (plub_ub (c := fun n => c n i) (fun n => Hc n i) n).
    - intros A c Hc z H i. apply plub_least. intro n. apply H.
    - intros A B m n k h H K i. apply pbind_mono; auto.
    - intros A B a k. split; intro i; apply (pbind_ret_l _ a (fun a => k a i)).
    - intros A m. split; intro i; apply (pbind_ret_r _ (m i)).
    - intros A B C m k h. split; intro i; apply (pbind_assoc _ (m i) (fun a => k a i) (fun b => h b i)).
    - intros A B k i. apply pbind_zero.
    - intros A B c Hc k z H i. apply pbind_lub_l. intro n. apply H.
    - intros A B m c Hc z H i.
      apply (pbind_lub_r (m i) (fun a n => c a n i) (fun a n => Hc a n i)). intro n. apply H.
    - intros A B R S m n H K i. eapply prel_mono; eauto.
    - intros A m n. split.
      + intro H. split; intro i; apply (proj1 (prel_eq _ _ _) (H i)).
      + intros [H K] i. apply prel_eq. split; auto.
    - intros A B R m n H i. apply prel_sym, H.
    - intros A B C R S m n p H K i. eapply prel_comp; eauto.
    - intros A B R a b r i. now apply prel_ret.
    - intros A B C D R S m n k h H K i. eapply prel_bind; [apply H | intros a b r; now apply K].
    - intros A B R c d Hc Hd H i. apply prel_lub. intro n. apply H.
  Qed.

  #[global] Instance SPMFComm_family {CM : SPMFComm M} : SPMFComm (family I M).
  Proof.
    intros A B C m n k. split; intro i; apply (pbind_comm (m i) (n i) (fun a b => k a b i)).
  Qed.
End Family.

(** ** Coins and draws *)

Section Coins.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

  (** The total weight is one. *)
  Definition lossless {A} (m : M A) : Prop := m >>=p (fun _ => ret tt) ==p ret tt.

  (** Exchanging the two outcomes changes nothing; no number is involved. *)
  Definition fair (h : M bool) : Prop := lossless h /\ h >>=p (fun b => ret (negb b)) ==p h.

  (** Drawing [d] until it says [true] ends almost surely: whatever absorbs [m]
      each time [d] says [true] is at least [m]. *)
  Definition exits (d : M bool) : Prop :=
    forall A (m n : M A), d >>=p (fun b : bool => if b then m else n) <=p n -> m <=p n.

  Lemma pbind_lossless {A B} (m : M A) (n : M B) : lossless m -> m >>=p (fun _ => n) ==p n.
  Proof.
    unfold lossless. intro Hm. transitivity (m >>=p (fun _ => ret tt) >>=p (fun _ => n)).
    - rewrite pbind_assoc. apply pbind_proper; [reflexivity | intro]. now rewrite pbind_ret_l.
    - rewrite Hm. apply pbind_ret_l.
  Qed.

  Lemma lossless_ret {A} (a : A) : lossless (ret a).
  Proof. exact (pbind_ret_l _ a (fun _ => ret tt)). Qed.

  Lemma lossless_bind {A B} (m : M A) (k : A -> M B) :
    lossless m -> (forall a, lossless (k a)) -> lossless (m >>=p k).
  Proof.
    intros Hm Hk. unfold lossless. rewrite pbind_assoc.
    transitivity (m >>=p (fun _ => ret tt)); [apply pbind_proper; [reflexivity | exact Hk] | exact Hm].
  Qed.
End Coins.

(** The carrier as a branch signature: trees that draw from [M] directly have
    type [ctree E (draw M) X]. The restriction to a lower universe is needed,
    since observed moves live above the types that branches range over. *)
Definition draw@{b u v | b <= u} (M : Type@{u} -> Type@{v}) : Type@{b} -> Type@{v} := fun X => M X.
#[global] Instance MonadBr_draw@{b u v | b <= u} (M : Type@{u} -> Type@{v}) :
  MonadBr@{b v u v} (draw@{b u v} M) M := fun X m => m.

(** ** Distributions from coins *)

Section Distributions.
  Context {M : Type -> Type} {MM : Monad M} {SM : SPMF M} {LM : SPMFLaws M}.

  (** The number of successes in [n] independent draws of [c]. *)
  Fixpoint binomial (c : M bool) (n : nat) : M nat :=
    match n with
    | O => ret 0%nat
    | S n => c >>=p (fun b : bool => binomial c n >>=p (fun k => ret (if b then S k else k)))
    end.

  (** The index of the first success in a sequence of coins, which need not
      end. *)
  Fixpoint first_n (n : nat) (c : nat -> M bool) : M nat :=
    match n with
    | O => pzero
    | S n => c 0%nat >>=p (fun b : bool => if b then ret 0%nat else first_n n (fun i => c (S i)) >>=p (fun k => ret (S k)))
    end.

  Lemma first_chain c : pchain (fun n => first_n n c).
  Proof.
    intro n; revert c; induction n as [|n IH]; intro c; [apply pzero_le|].
    apply pbind_mono; [reflexivity | intros []]; [reflexivity|].
    apply pbind_mono; [apply IH | reflexivity].
  Qed.

  Definition first (c : nat -> M bool) : M nat := plub _ (first_chain c).

  Lemma first_unfold c :
    first c ==p c 0%nat >>=p (fun b : bool => if b then ret 0%nat else first (fun i => c (S i)) >>=p (fun k => ret (S k))).
  Proof.
    split.
    - apply plub_least. intros [|n]; [apply pzero_le|].
      apply pbind_mono; [reflexivity | intros []]; [reflexivity|].
      apply pbind_mono; [apply (plub_ub (first_chain (fun i => c (S i)))) | reflexivity].
    - set (d := fun (b : bool) n =>
        if b then ret 0%nat else first_n n (fun i => c (S i)) >>=p (fun k => ret (S k))).
      assert (Hd : forall b, pchain (d b)).
      { intros [] n; [reflexivity|]. apply pbind_mono; [apply first_chain | reflexivity]. }
      transitivity (c 0%nat >>=p (fun b => plub (d b) (Hd b))).
      + apply pbind_mono; [reflexivity | intros []]; [exact (plub_ub (Hd true) 0)|].
        apply pbind_lub_l. exact (plub_ub (Hd false)).
      + apply pbind_lub_r. intro n. exact (plub_ub (first_chain c) (S n)).
  Qed.

  (** The number of failures before the first success. *)
  Definition geometric (c : M bool) : M nat := first (fun _ => c).
End Distributions.

(** ** Weights *)

Local Open Scope Q_scope.

(** A weight [v], possibly infinite, is the set of rationals [q] such that
    [0 <= q < v]. The set is open: without [cut_open], a draw whose branches all
    agree would not weigh the same as its branch. *)
Record cut := {
  cut_mem :> Q -> Prop;
  cut_pos  : forall q, cut_mem q -> 0 <= q;
  cut_down : forall p q, cut_mem q -> 0 <= p -> p <= q -> cut_mem p;
  cut_open : forall q, cut_mem q -> exists p, q < p /\ cut_mem p
}.
Definition cle (u v : cut) : Prop := forall q, u q -> v q.
Definition ceq (u v : cut) : Prop := cle u v /\ cle v u.

Lemma cle_refl u : cle u u.
Proof. intro; auto. Qed.
Lemma cle_trans u v w : cle u v -> cle v w -> cle u w.
Proof. intros H K q ?; auto. Qed.

Program Definition czero : cut := {| cut_mem q := False |}.
Solve All Obligations with easy.

Program Definition cbelow (r : Q) : cut := {| cut_mem q := 0 <= q /\ q < r |}.
Next Obligation. lra. Qed.
Next Obligation. exists ((q + r) * (1#2)). split; [|split]; lra. Qed.
Definition cone := cbelow 1.

Program Definition csup {I : Type} (P : I -> Prop) (u : I -> cut) : cut :=
  {| cut_mem q := exists i, P i /\ u i q |}.
Next Obligation. eapply cut_pos; eauto. Qed.
Next Obligation. eexists; split; [eauto|]. eapply cut_down; eauto. Qed.
Next Obligation. destruct (cut_open _ _ H1) as (p & ? & ?). eauto. Qed.

Definition cseq (u : nat -> cut) : cut := csup (fun _ => True) u.

(** The zero weight is the empty set. Sums are therefore taken over [cut0 u],
    which adds the rational [0] back. *)
Definition cut0 (u : cut) (a : Q) : Prop := a == 0 \/ u a.
Lemma cut0_pos u a : cut0 u a -> 0 <= a.
Proof. intros [->|H]; [lra | eapply cut_pos; eauto]. Qed.
Lemma cut0_mono u v a : cle u v -> cut0 u a -> cut0 v a.
Proof. intros H [|]; [left | right]; auto. Qed.

Program Definition cadd (u v : cut) : cut :=
  {| cut_mem q := 0 <= q /\ exists a b, cut0 u a /\ cut0 v b /\ q < a + b |}.
Next Obligation. split; [assumption|]. exists H2, H3. repeat split; auto. lra. Qed.
Next Obligation.
  exists ((q + (H0 + H1)) * (1#2)). split; [lra|]. split; [lra|]. exists H0, H1. repeat split; auto; lra.
Qed.

Program Definition cscal (p : Q) (u : cut) : cut :=
  {| cut_mem q := 0 <= q /\ exists a, u a /\ q < p * a |}.
Next Obligation. split; [assumption|]. exists H2. split; auto. lra. Qed.
Next Obligation.
  exists ((q + p * H0) * (1#2)). split; [lra|]. split; [lra|]. exists H0. split; auto; lra.
Qed.

Module CutNotations.
  Infix "<=c" := cle (at level 70).
  Infix "==c" := ceq (at level 70).
  Infix "+c" := cadd (at level 50, left associativity).
End CutNotations.
Import CutNotations.

Lemma cadd_mono u u' v v' : u <=c u' -> v <=c v' -> u +c v <=c u' +c v'.
Proof.
  intros H K q (? & a & b & ? & ? & ?). split; auto. exists a, b.
  repeat split; auto; eapply cut0_mono; eauto.
Qed.
Lemma cscal_mono p u v : u <=c v -> cscal p u <=c cscal p v.
Proof. intros H q (? & a & ? & ?). split; auto. exists a. auto. Qed.

Lemma cseq_ub u n : u n <=c cseq u.
Proof. intros q ?. exists n; auto. Qed.
Lemma cseq_least u v : (forall n, u n <=c v) -> cseq u <=c v.
Proof. intros H q (n & _ & ?). eapply H; eauto. Qed.
Lemma cchain_le u : (forall n, u n <=c u (S n)) -> forall m n, (m <= n)%nat -> u m <=c u n.
Proof. intros H m n; induction 1; [apply cle_refl | eapply cle_trans; eauto]. Qed.

Lemma cadd_cseq u v : (forall n, u n <=c u (S n)) -> (forall n, v n <=c v (S n)) ->
  cseq u +c cseq v <=c cseq (fun n => u n +c v n).
Proof.
  intros Hu Hv q (? & a & b & Ha & Hb & ?).
  assert (exists i, cut0 (u i) a) as [i Hi]
    by (destruct Ha as [|(i & _ & ?)]; [exists O; now left | exists i; now right]).
  assert (exists j, cut0 (v j) b) as [j Hj]
    by (destruct Hb as [|(j & _ & ?)]; [exists O; now left | exists j; now right]).
  exists (Nat.max i j). split; [trivial|]. split; [assumption|]. exists a, b. repeat split; auto.
  - eapply cut0_mono; [apply (cchain_le _ Hu) with (m := i); lia | exact Hi].
  - eapply cut0_mono; [apply (cchain_le _ Hv) with (m := j); lia | exact Hj].
Qed.

Lemma Qsplit_lt q a b : 0 <= a -> 0 <= b -> 0 <= q -> q < a + b ->
  exists a' b', 0 <= a' /\ 0 <= b' /\ (a' == 0 \/ a' < a) /\ (b' == 0 \/ b' < b) /\ q < a' + b'.
Proof.
  intros. set (d := (a + b - q) * (1#3)). assert (0 < d) by (unfold d; lra).
  assert (3 * d == a + b - q) by (unfold d; field).
  destruct (Qlt_le_dec a d), (Qlt_le_dec b d).
  - exfalso; lra.
  - exists 0, (b - d). repeat split; try lra; auto with qarith; right; lra.
  - exists (a - d), 0. repeat split; try lra; auto with qarith; right; lra.
  - exists (a - d), (b - d). repeat split; try lra; right; lra.
Qed.

Lemma cadd_medial u v w x : (u +c v) +c (w +c x) <=c (u +c w) +c (v +c x).
Proof.
  intros q (Hq & a & b & Ha & Hb & Hab).
  assert (exists a1 a2, cut0 u a1 /\ cut0 v a2 /\ a <= a1 + a2) as (a1 & a2 & A1 & A2 & A)
    by (destruct Ha as [Ha|(_ & a1 & a2 & ? & ? & ?)];
        [exists 0, 0; repeat split; try (left; reflexivity); lra | exists a1, a2; repeat split; auto; lra]).
  assert (exists b1 b2, cut0 w b1 /\ cut0 x b2 /\ b <= b1 + b2) as (b1 & b2 & B1 & B2 & B)
    by (destruct Hb as [Hb|(_ & b1 & b2 & ? & ? & ?)];
        [exists 0, 0; repeat split; try (left; reflexivity); lra | exists b1, b2; repeat split; auto; lra]).
  pose proof (cut0_pos A1); pose proof (cut0_pos A2); pose proof (cut0_pos B1); pose proof (cut0_pos B2).
  destruct (@Qsplit_lt q (a1 + b1) (a2 + b2)) as (c & d & ? & ? & C & D & ?); try lra.
  split; [assumption|]. exists c, d. repeat split; try assumption.
  - destruct C; [now left | right]. split; auto. exists a1, b1. auto.
  - destruct D; [now left | right]. split; auto. exists a2, b2. auto.
Qed.

Lemma cscal_add p u v : 0 <= p -> cscal p (u +c v) <=c cscal p u +c cscal p v.
Proof.
  intros Hp q (Hq & c & (Hc & a & b & Ha & Hb & Hab) & Hqc).
  pose proof (cut0_pos Ha); pose proof (cut0_pos Hb).
  assert (0 <= p * a) by (now apply Qmult_le_0_compat).
  assert (0 <= p * b) by (now apply Qmult_le_0_compat).
  assert (p * c <= p * a + p * b) by nra.
  destruct (@Qsplit_lt q (p * a) (p * b)) as (a' & b' & ? & ? & A & B & ?); try lra.
  split; [assumption|]. exists a', b'. repeat split; try assumption.
  - destruct A as [|A]; [now left|]. destruct Ha as [Ha|Ha]; [exfalso; rewrite Ha in A; lra|].
    right; split; eauto.
  - destruct B as [|B]; [now left|]. destruct Hb as [Hb|Hb]; [exfalso; rewrite Hb in B; lra|].
    right; split; eauto.
Qed.

Lemma cadd_scal p u v : 0 <= p -> cscal p u +c cscal p v <=c cscal p (u +c v).
Proof.
  intros Hp q (Hq & a & b & Ha & Hb & Hab).
  assert (exists a', cut0 u a' /\ (a <= p * a')) as (a' & A & ?)
    by (destruct Ha as [Ha|(_ & a' & ? & ?)];
        [exists 0; split; [now left | lra] | exists a'; split; [now right | lra]]).
  assert (exists b', cut0 v b' /\ (b <= p * b')) as (b' & B & ?)
    by (destruct Hb as [Hb|(_ & b' & ? & ?)];
        [exists 0; split; [now left | lra] | exists b'; split; [now right | lra]]).
  pose proof (cut0_pos A); pose proof (cut0_pos B).
  destruct (Qlt_le_dec 0 p) as [P|P]; [|exfalso; nra].
  (* pick a value strictly between q/p and a'+b' *)
  set (c := (q / p + (a' + b')) * (1#2)).
  assert (p * (q / p) == q) by (field; lra).
  assert (q / p < a' + b') by (apply Qmult_lt_l with (z := p); lra).
  assert (0 <= q / p) by (apply Qle_shift_div_l; lra).
  assert (c < a' + b' /\ q / p < c) as [? Hc] by (unfold c; split; lra).
  split; [assumption|]. exists c. split.
  - split; [lra|]. exists a', b'; auto.
  - apply Qmult_lt_l with (z := p) in Hc; lra.
Qed.

Lemma cscal_cont p (u : nat -> cut) : cscal p (cseq u) <=c cseq (fun n => cscal p (u n)).
Proof. intros q (? & a & (n & _ & ?) & ?). exists n. split; [trivial|]. split; eauto. Qed.

Lemma cscal_le p r u : p <= r -> cscal p u <=c cscal r u.
Proof.
  intros H q (? & a & Ha & ?). split; [assumption|]. exists a. split; [assumption|].
  pose proof (cut_pos _ _ Ha). nra.
Qed.

Lemma cscal_ext p r u : p == r -> cscal p u <=c cscal r u.
Proof. intros H q (? & a & ? & Hq). split; [assumption|]. exists a. split; [assumption | now rewrite <- H]. Qed.

Lemma Qscale_open p q x : 0 <= p -> 0 <= q -> q < p * x -> exists y, 0 <= y /\ y < x /\ q < p * y.
Proof.
  intros Hp Hq H. destruct (Qlt_le_dec 0 p) as [P|P]; [|exfalso; assert (E : p == 0) by lra; rewrite E in H; lra].
  assert (E : p * (q / p) == q) by (field; lra).
  assert (q / p < x) by (apply Qmult_lt_l with (z := p); lra).
  assert (0 <= q / p) by (apply Qle_shift_div_l; lra).
  exists ((q / p + x) * (1#2)). repeat split; lra.
Qed.

Lemma cscal_comm p r u : 0 <= p -> 0 <= r -> cscal p (cscal r u) <=c cscal r (cscal p u).
Proof.
  intros Hp Hr q (Hq & a & (Ha & b & Hb & Hab) & Hqa).
  assert (p * a <= p * (r * b)) by (rewrite !(Qmult_comm p); apply Qmult_le_compat_r; lra).
  destruct (@Qscale_open r q (p * b)) as (c & ? & ? & ?); [lra | lra | |].
  - setoid_replace (r * (p * b)) with (p * (r * b)) by ring. lra.
  - split; [assumption|]. exists c. repeat split; try assumption. now exists b.
Qed.

Lemma cadd_comm u v : u +c v <=c v +c u.
Proof. intros q (? & a & b & ? & ? & ?). split; [assumption|]. exists b, a. repeat split; auto; lra. Qed.

Lemma cadd_r u v : v <=c u +c v.
Proof.
  intros q Hq. destruct (cut_open _ _ Hq) as (p & ? & ?). split; [eapply cut_pos; eauto|].
  exists 0, p. repeat split; [now left | now right | lra].
Qed.

Lemma cadd_l u v : u <=c u +c v.
Proof. eapply cle_trans; [apply cadd_r | apply cadd_comm]. Qed.

Lemma cadd_assoc u v w : u +c (v +c w) <=c (u +c v) +c w.
Proof.
  intros q (Hq & a & b & Ha & [Hb|(_ & c & d & Hc & Hd & ?)] & ?); pose proof (cut0_pos Ha).
  - split; [assumption|]. exists a, 0. repeat split; [|now left | lra].
    destruct Ha as [|Ha]; [now left | right; now apply cadd_l].
  - pose proof (cut0_pos Hc). pose proof (cut0_pos Hd).
    destruct (@Qsplit_lt q (a + c) d) as (x & y & ? & ? & X & Y & ?); [lra .. |].
    split; [assumption|]. exists x, y. repeat split; [| | assumption].
    + destruct X; [now left | right]. split; [assumption | now exists a, c].
    + destruct Y; [now left|]. destruct Hd as [|Hd]; [exfalso; lra | right; apply (cut_down _ Hd); lra].
Qed.

Lemma cbelow_add x y : 0 <= x -> 0 <= y -> cbelow (x + y) <=c cbelow x +c cbelow y.
Proof.
  intros Hx Hy q [Hq H]. destruct (Qsplit_lt Hx Hy Hq H) as (a & b & ? & ? & A & B & ?).
  split; [assumption|]. exists a, b. repeat split; try assumption.
  - destruct A; [now left | right; now split].
  - destruct B; [now left | right; now split].
Qed.

Lemma cbelow_scal p x u : 0 <= p -> cbelow x <=c u -> cbelow (p * x) <=c cscal p u.
Proof.
  intros Hp Hu q [Hq H]. destruct (@Qscale_open p q x) as (y & ? & ? & ?); auto.
  split; [assumption|]. exists y. split; [apply Hu; now split | assumption].
Qed.

Lemma cbelow_add_le x y : 0 <= x -> 0 <= y -> cbelow x +c cbelow y <=c cbelow (x + y).
Proof.
  intros Hx Hy q (Hq & a & b & Ha & Hb & ?). split; [assumption|].
  assert (a <= x) by (destruct Ha as [|[? ?]]; lra). assert (b <= y) by (destruct Hb as [|[? ?]]; lra). lra.
Qed.

Lemma cscal_merge p u : 0 <= p <= 1 -> cscal p u +c cscal (1 - p) u ==c u.
Proof.
  intros [Hp Hp']. split.
  - intros q (Hq & a & b & Ha & Hb & Hab).
    assert (HA : a == 0 \/ exists x, u x /\ a < p * x) by (destruct Ha as [|[_ ?]]; auto).
    assert (HB : b == 0 \/ exists x, u x /\ b < (1 - p) * x) by (destruct Hb as [|[_ ?]]; auto).
    assert (exists x, u x /\ q <= x) as (x & Hx & ?); [| exact (cut_down _ Hx Hq H)].
    destruct HA as [HA|(x & Hx & ?)], HB as [HB|(y & Hy & ?)].
    + lra.
    + pose proof (cut_pos _ _ Hy). exists y. split; [assumption | nra].
    + pose proof (cut_pos _ _ Hx). exists x. split; [assumption | nra].
    + pose proof (cut_pos _ _ Hx). pose proof (cut_pos _ _ Hy).
      destruct (Qlt_le_dec x y); [exists y | exists x]; (split; [assumption | nra]).
  - intros q Hq. destruct (cut_open _ _ Hq) as (r & ? & Hr).
    pose proof (cut_pos _ _ Hq). pose proof (cut_pos _ _ Hr).
    assert (Hb : cbelow r <=c u) by (intros x [? ?]; apply (cut_down _ Hr); [assumption | lra]).
    assert (0 <= p * r) by (apply Qmult_le_0_compat; lra).
    assert (0 <= (1 - p) * r) by (apply Qmult_le_0_compat; lra).
    eapply cadd_mono; [apply cbelow_scal; [lra | exact Hb] .. |].
    apply cbelow_add; [assumption .. |]. split; [assumption | lra].
Qed.

(** ** Expectations *)

(** A subdistribution over [A] is represented by how it weighs every test on
    [A]. The first field makes the functional monotone and superadditive;
    [expect_jensen] is Jensen's inequality, the average of [ν] over the points is
    at most [ν] of the average, and makes independent draws commute. *)
Definition superlinear {A : Type} (m : (A -> cut) -> cut) : Prop :=
  (forall F G, (forall a, F a <=c G a) -> m F <=c m G) /\
  (forall p r F G, 0 <= p -> 0 <= r ->
     cscal p (m F) +c cscal r (m G) <=c m (fun a => cscal p (F a) +c cscal r (G a))).

Record spmf (A : Type) := {
  expect :> (A -> cut) -> cut;
  expect_super  : superlinear expect;
  expect_cont   : forall F : nat -> A -> cut, (forall n a, F n a <=c F (S n) a) ->
      expect (fun a => cseq (fun n => F n a)) <=c cseq (fun n => expect (F n));
  expect_mass   : expect (fun _ => cone) <=c cone;
  expect_jensen : forall ν : ((A -> cut) -> cut) -> cut, superlinear ν ->
      expect (fun a => ν (fun F => F a)) <=c ν expect
}.

Lemma expect_mono {A} (m : spmf A) (F G : A -> cut) : (forall a, F a <=c G a) -> m F <=c m G.
Proof. apply (expect_super m). Qed.

Lemma expect_comm {A B} (m : spmf A) (n : spmf B) (F : A -> B -> cut) :
  m (fun a => n (F a)) <=c n (fun b => m (fun a => F a b)).
Proof.
  apply (expect_jensen m (ν := fun G => n (fun b => G (fun a => F a b)))). split.
  - intros G H HGH. apply expect_mono. intro b. apply HGH.
  - intros p r G H Hp Hr. now apply (expect_super n).
Qed.

(** Weighing is linear. *)
Lemma expect_add_scal {A} (m : spmf A) p F G : 0 <= p ->
  m (fun a => F a +c cscal p (G a)) <=c m F +c cscal p (m G).
Proof.
  intro Hp. apply (expect_jensen m (ν := fun m => m F +c cscal p (m G))). split.
  - intros H K HK. apply cadd_mono; [|apply cscal_mono]; apply HK.
  - intros x r H K Hx Hr. eapply cle_trans; [apply cadd_mono; now apply cscal_add|].
    eapply cle_trans; [apply cadd_medial|]. apply cadd_mono; [apply cle_refl|].
    eapply cle_trans; [apply cadd_mono; now apply cscal_comm | now apply cadd_scal].
Qed.

(** A constant weighs at most itself. *)
Lemma expect_const_le {A} (m : spmf A) u : m (fun _ => u) <=c u.
Proof.
  set (ν := fun G : (A -> cut) -> cut => csup (fun x => u x) (fun x => cscal x (G (fun _ => cone)))).
  eapply cle_trans; [|eapply cle_trans; [apply (expect_jensen m (ν := ν))|]].
  - apply expect_mono. intros a q Hq. destruct (cut_open _ _ Hq) as (p & ? & Hp). exists p. split; [exact Hp|].
    pose proof (cut_pos _ _ Hq). apply (@cbelow_scal p 1); [lra | apply cle_refl | split; lra].
  - split.
    + intros G H HGH q (x & Hx & Hq). exists x. split; [exact Hx | exact (cscal_mono (HGH _) Hq)].
    + intros p r G H Hp Hr q (Hq & a & b & Ha & Hb & ?).
      assert (exists x, u x /\ cut0 (cscal p (cscal x (G (fun _ => cone)))) a /\
        cut0 (cscal r (cscal x (H (fun _ => cone)))) b) as (x & Hx & Ha' & Hb').
      { destruct Ha as [Ha|(? & a' & (x & Hx & Ha') & ?)], Hb as [Hb|(? & b' & (y & Hy & Hb') & ?)].
        - exfalso; lra.
        - exists y. split; [exact Hy|]. split; [now left | right; split; eauto].
        - exists x. split; [exact Hx|]. split; [right; split; eauto | now left].
        - destruct (Qlt_le_dec x y); [exists y | exists x]; (split; [assumption|]); split; right; (split; [assumption|]);
            (eexists; split; [|eassumption]); first [eassumption | eapply cscal_le; [|eassumption]; lra]. }
      exists x. split; [exact Hx|]. pose proof (cut_pos _ _ Hx). apply cadd_scal; [assumption|].
      eapply cadd_mono; [now apply cscal_comm .. |]. split; [assumption | now exists a, b].
  - intros q (x & Hx & Hq & a & Ha & ?). apply expect_mass in Ha as [? ?].
    pose proof (cut_pos _ _ Hx). apply (cut_down _ Hx); [assumption | nra].
Qed.

Program Definition spmf_ret {A} (a : A) : spmf A := {| expect F := F a |}.
Next Obligation. split; intros; [auto | apply cle_refl]. Qed.
Next Obligation. apply cle_refl. Qed.
Next Obligation. apply cle_refl. Qed.
Next Obligation. apply cle_refl. Qed.

Program Definition spmf_bind {A B} (m : spmf A) (k : A -> spmf B) : spmf B :=
  {| expect F := m (fun a => k a F) |}.
Next Obligation.
  split; intros.
  - apply expect_mono; intro a. now apply expect_mono.
  - eapply cle_trans; [now apply (expect_super m) | apply expect_mono; intro a].
    now apply (expect_super (k a)).
Qed.
Next Obligation.
  eapply cle_trans; [apply expect_mono; intro a; now apply expect_cont|].
  apply expect_cont. intros n a. now apply expect_mono.
Qed.
Next Obligation. eapply cle_trans; [apply expect_mono; intro a; apply expect_mass | apply expect_mass]. Qed.
Next Obligation.
  eapply cle_trans; [apply expect_mono; intro a; now apply (expect_jensen (k a) (ν := ν))|].
  destruct H as [Hm Hs].
  apply (expect_jensen m (ν := fun G => ν (fun F => G (fun a => k a F)))). split.
  - intros G G' HG. apply Hm. intro F. apply HG.
  - intros p r G G' Hp Hr. now apply Hs.
Qed.

Program Definition spmf_zero {A} : spmf A := {| expect F := czero |}.
Next Obligation.
  split; [easy|]. intros p r _ _ _ _ q (? & a & b & [?|(_ & ? & [] & _)] & [?|(_ & ? & [] & _)] & ?). lra.
Qed.
Next Obligation. easy. Qed.
Next Obligation. easy. Qed.
Next Obligation. easy. Qed.

Definition spmf_le {A} (m n : spmf A) : Prop := forall F, m F <=c n F.

Program Definition spmf_lub {A} (c : nat -> spmf A) (Hc : forall n, spmf_le (c n) (c (S n))) : spmf A :=
  {| expect F := cseq (fun n => c n F) |}.
Next Obligation.
  split; intros.
  - apply cseq_least; intro n.
    eapply cle_trans; [now apply expect_mono | apply (cseq_ub (fun n => c n G) n)].
  - eapply cle_trans; [apply cadd_mono; apply cscal_cont|].
    eapply cle_trans; [apply cadd_cseq; intro; apply cscal_mono, Hc|].
    apply cseq_least; intro n. eapply cle_trans; [now apply (expect_super (c n))|].
    apply (cseq_ub (fun n => c n _) n).
Qed.
Next Obligation.
  apply cseq_least; intro n. eapply cle_trans; [now apply expect_cont|].
  apply cseq_least; intro k. eapply cle_trans; [|apply (cseq_ub (fun k => cseq (fun n => c n (F k))) k)].
  apply (cseq_ub (fun n => c n (F k)) n).
Qed.
Next Obligation. apply cseq_least; intro n. apply expect_mass. Qed.
Next Obligation.
  apply cseq_least; intro n. eapply cle_trans; [now apply (expect_jensen (c n) (ν := ν))|].
  apply H. intro F. apply (cseq_ub (fun n => c n F) n).
Qed.

(** Two functionals are related when every pair of tests ordered along [R] gets
    ordered weights, in both directions. *)
Definition spmf_rel {A B} (R : A -> B -> Prop) (m : spmf A) (n : spmf B) : Prop :=
  (forall F G, (forall a b, R a b -> F a <=c G b) -> m F <=c n G) /\
  (forall F G, (forall a b, R a b -> G b <=c F a) -> n G <=c m F).

#[global] Instance Monad_spmf : Monad spmf := {| ret := @spmf_ret; bind := @spmf_bind |}.
#[global] Instance SPMF_spmf : SPMF spmf :=
  {| pzero := @spmf_zero; ple := @spmf_le; plub := @spmf_lub; prel := @spmf_rel |}.

Lemma expect_peq {A} (m n : spmf A) F : m ==p n -> m F ==c n F.
Proof. intros [H K]. split; [apply H | apply K]. Qed.

#[global] Instance SPMFLaws_spmf : SPMFLaws spmf.
Proof.
  constructor; cbn.
  - intros A m F. apply cle_refl.
  - intros A m n p H K F. eapply cle_trans; eauto.
  - intros A m F q [].
  - intros A c Hc n F. apply (cseq_ub (fun n => c n F)).
  - intros A c Hc z H F. apply cseq_least; intro n. apply H.
  - intros A B m n k h H K F. cbn. eapply cle_trans; [apply H | apply expect_mono; intro a; apply K].
  - intros; split; intro; apply cle_refl.
  - intros; split; intro; apply cle_refl.
  - intros; split; intro; apply cle_refl.
  - intros A B k F. apply cle_refl.
  - intros A B c Hc k z H F. apply cseq_least; intro n. apply H.
  - intros A B m c Hc z H F. cbn. eapply cle_trans; [apply expect_cont; intros n a; apply Hc|].
    apply cseq_least; intro n. apply (H n F).
  - intros A B R S m n H [K1 K2]. split; intros F G HFG; auto.
  - intros A m n; split.
    + intros [H K]; split; intro F; [apply H | apply K]; intros ? ? <-; apply cle_refl.
    + intros [H K]; split; intros F G HFG;
        (eapply cle_trans; [apply expect_mono; intro a; now apply HFG | auto]).
  - intros A B R m n [H K]; split; intros F G HFG; auto.
  - intros A B C R S m n p [H1 H2] [K1 K2]; split; intros F G HFG.
    + set (H := fun b => csup (fun a => R a b) F). eapply cle_trans; [apply (H1 F H)|].
      * intros a b r q Hq. exists a; auto.
      * apply K1. intros b c s q (a & r & Hq). eapply HFG; eauto.
    + set (H := fun b => csup (fun c => S b c) G). eapply cle_trans; [apply (K2 H G)|].
      * intros b c s q Hq. exists c; auto.
      * apply H2. intros a b r q (c & s & Hq). eapply HFG; eauto.
  - intros A B R a b r; split; intros F G HFG; exact (HFG _ _ r).
  - intros A B C D R S m n k h [H1 H2] HK; split; intros F G HFG; cbn; [apply H1 | apply H2];
      intros a b r; apply (HK a b r); exact HFG.
  - intros A B R c d Hc Hd H; split; intros F G HFG; apply cseq_least; intro n;
      (eapply cle_trans; [apply (H n); exact HFG |]);
      [apply (cseq_ub (fun n => d n G)) | apply (cseq_ub (fun n => c n F))].
Qed.

#[global] Instance SPMFComm_spmf : SPMFComm spmf.
Proof. intros A B C m n k; split; intro F; apply expect_comm. Qed.

Lemma lossless_mass {A} (m : spmf A) : cone <=c m (fun _ => cone) -> lossless m.
Proof.
  intro Hm. split; intro F; [exact (expect_const_le m (F tt))|]. intros q Hq.
  destruct (cut_open _ _ Hq) as (p & ? & Hp). pose proof (cut_pos _ _ Hq).
  assert (K : m (fun _ => cscal p cone +c cscal 0 cone) q).
  { apply (expect_super m); [lra .. |]. apply cadd_l, (@cbelow_scal p 1); [lra | exact Hm | split; lra]. }
  revert K. apply (expect_mono m) with (G := fun _ => F tt).
  intros _ x (? & a & b & Ha & Hb & ?). apply (cut_down _ Hp); [assumption|].
  destruct Ha as [|(_ & ? & [? ?] & ?)], Hb as [|(_ & ? & _ & ?)]; nra.
Qed.

(** ** The biased coin *)

Record prob := { prob_val :> Q; prob_range : 0 <= prob_val <= 1 }.

Program Definition bernoulli (p : prob) : spmf bool :=
  {| expect F := cscal p (F true) +c cscal (1 - p) (F false) |}.
Next Obligation.
  pose proof (prob_range p) as [Hp Hp']. split.
  - intros F G H. apply cadd_mono; apply cscal_mono, H.
  - intros x r F G Hx Hr.
    eapply cle_trans; [apply cadd_mono; now apply cscal_add|].
    eapply cle_trans; [apply cadd_medial|]. apply cadd_mono;
      (eapply cle_trans; [apply cadd_mono; apply cscal_comm; lra | apply cadd_scal; lra]).
Qed.
Next Obligation.
  eapply cle_trans; [apply cadd_mono; apply cscal_cont|].
  apply cadd_cseq; intro n; apply cscal_mono, H.
Qed.
Next Obligation. apply cscal_merge, prob_range. Qed.
Next Obligation.
  pose proof (prob_range p) as [Hp Hp'].
  apply (proj2 H p (1 - p) (fun F => F true) (fun F => F false)); lra.
Qed.

Definition half : prob :=
  {| prob_val := 1#2; prob_range := conj (Qle_bool_imp_le 0 (1#2) eq_refl) (Qle_bool_imp_le (1#2) 1 eq_refl) |}.

Lemma lossless_bernoulli p : lossless (bernoulli p).
Proof. split; intro F; apply (cscal_merge (F tt) (prob_range p)). Qed.

Lemma fair_bernoulli : fair (bernoulli half).
Proof.
  split; [apply lossless_bernoulli|].
  split; intro F; cbn; (eapply cle_trans; [apply cadd_comm | apply cadd_mono; now apply cscal_ext]).
Qed.

Lemma bernoulli_true (p : prob) :
  bernoulli p (fun b => if b then cone else czero) ==c cbelow p.
Proof.
  destruct (prob_range p) as [Hp Hp']. split; cbn.
  - intros q (Hq & a & b & Ha & [Hb|(_ & ? & [] & _)] & Hab). split; [assumption|].
    destruct Ha as [Ha|(_ & x & [? ?] & ?)]; [lra | nra].
  - intros q Hq.
    assert (H : cscal p cone q)
      by (apply (cbelow_scal (x := 1) Hp (@cle_refl _)); destruct Hq; split; lra).
    destruct (cut_open _ _ H) as (a & ? & Ha).
    split; [apply Hq|]. exists a, 0. repeat split; [now right | left; reflexivity | lra].
Qed.

Lemma bernoulli_inj (p r : prob) : bernoulli p ==p bernoulli r -> p == r.
Proof.
  enough (L : forall p r : prob, bernoulli p <=p bernoulli r -> p <= r)
    by (intros [H K]; apply Qle_antisym; auto).
  intros x y H. destruct (Qlt_le_dec y x) as [Hlt|]; [exfalso | assumption].
  destruct (proj1 (bernoulli_true y) y) as [_ ?]; [| lra].
  apply H, bernoulli_true. split; [apply prob_range | assumption].
Qed.

(** ** Retrying *)

(** [P] has positive weight: a cut contains [0] exactly when its value is
    positive. *)
Definition possible {A} (m : spmf A) (P : A -> bool) : Prop :=
  expect m (fun a => if P a then cone else czero) 0.

Lemma possible_ret {A} (a : A) (P : A -> bool) : P a = true -> possible (ret a) P.
Proof. intro H. unfold possible; cbn. rewrite H. split; lra. Qed.

Lemma Qarchimedean_scale x e : 0 < e -> exists n : nat, x < inject_Z (Z.of_nat n) * e.
Proof.
  intro He. destruct (Qarchimedean (x / e)) as [n Hn]. exists (Pos.to_nat n).
  rewrite positive_nat_Z. apply (Qmult_lt_r _ _ e He) in Hn.
  assert (x / e * e == x) by (field; lra). change (Z.pos n # 1) with (inject_Z (Z.pos n)) in Hn. lra.
Qed.

Lemma possible_bind {A B} (m : spmf A) (k : A -> spmf B) (P : A -> bool) (R : B -> bool) :
  possible m P -> (forall a, P a = true -> possible (k a) R) -> possible (Classes.bind (m := spmf) m k) R.
Proof.
  intros Hm Hk. set (f := fun a => k a (fun b => if R b then cone else czero)).
  set (N := fun n => inject_Z (Z.of_nat n)).
  assert (HN : forall n, 0 <= N n) by (intro; unfold N; change 0 with (inject_Z 0); rewrite <- Zle_Qle; lia).
  assert (HS : forall n, N n <= N (S n)) by (intro; unfold N; rewrite <- Zle_Qle; lia).
  assert (H : m (fun a => cseq (fun n => cscal (N n) (f a))) 0).
  { revert Hm. apply expect_mono. intro a. specialize (Hk a).
    destruct (P a); [| intros q []]. specialize (Hk eq_refl).
    destruct (cut_open _ _ Hk) as (e & He & Hfe).
    destruct (Qarchimedean_scale 1 He) as [n Hn].
    intros q [? ?]. exists n. split; [trivial|]. split; [assumption|].
    exists e. split; [exact Hfe | unfold N; lra]. }
  apply expect_cont in H.
  - destruct H as (n & _ & H).
    apply (expect_jensen m (ν := fun G => cscal (N n) (G f))) in H.
    + destruct H as (_ & a & Ha & _). apply (cut_down _ Ha); [lra | exact (cut_pos _ _ Ha)].
    + split; [intros F G HFG; apply cscal_mono, HFG|]. intros p r F G Hp Hr.
      eapply cle_trans; [apply cadd_mono; apply cscal_comm; auto | now apply cadd_scal].
  - intros n a q (? & x & Hx & ?). split; [assumption|]. exists x. split; [assumption|].
    pose proof (cut_pos _ _ Hx). specialize (HS n).
    apply Qlt_le_trans with (N n * x); [assumption | now apply Qmult_le_compat_r].
Qed.

Lemma possible_bernoulli (p : prob) (P : bool -> bool) :
  (P true = true /\ 0 < p) \/ (P false = true /\ p < 1) -> possible (bernoulli p) P.
Proof.
  pose proof (prob_range p) as [Hp Hp'].
  assert (L : forall x, 0 < x -> cscal x cone (x * (1#2)))
    by (intros x ?; split; [lra | exists (3#4); split; [split; lra | lra]]).
  unfold possible; cbn. intros [[-> H]|[-> H]]; (split; [lra|]).
  - exists (p * (1#2)), 0. repeat split; [right; now apply L | left; reflexivity | lra].
  - exists 0, ((1 - p) * (1#2)). repeat split; [left; reflexivity | right; apply L; lra | lra].
Qed.

(** ** The uniform distribution *)

Program Definition inverse (n : positive) : prob := {| prob_val := 1 # n |}.
Next Obligation. split; unfold Qle; cbn; lia. Qed.

(** Each of [0 .. n] with weight [1 / (n + 1)]. *)
Definition uniform (n : nat) : spmf nat := first (fun i => bernoulli (inverse (Pos.of_succ_nat (n - i)))).

Lemma expect_zero {A} (m : spmf A) : m (fun _ => czero) <=c czero.
Proof.
  apply (expect_jensen m (ν := fun _ => czero)). split; [intros; apply cle_refl|].
  intros p r _ _ _ _ q (? & a & b & [?|(_ & ? & [] & _)] & [?|(_ & ? & [] & _)] & ?). lra.
Qed.

Lemma uniform_unfold n (F : nat -> cut) :
  expect (uniform n) F ==c
  expect (bernoulli (inverse (Pos.of_succ_nat n))) (fun b => if b then F 0%nat else
    expect (first (fun i => bernoulli (inverse (Pos.of_succ_nat (n - S i))))) (fun i => F (S i))).
Proof.
  rewrite <- (Nat.sub_0_r n) at 2.
  destruct (first_unfold (fun i => bernoulli (inverse (Pos.of_succ_nat (n - i))))) as [H1 H2].
  split; [eapply cle_trans; [exact (H1 F)|] | eapply cle_trans; [|exact (H2 F)]];
    apply (expect_mono (bernoulli (inverse (Pos.of_succ_nat (n - 0))))); intros []; apply cle_refl.
Qed.

Lemma uniform_weight n k : (k <= n)%nat ->
  expect (uniform n) (fun i => if Nat.eqb i k then cone else czero) ==c cbelow (1 # Pos.of_succ_nat n).
Proof.
  revert k; induction n as [|n IH]; intros [|k] Hk; try lia.
  1, 2: match goal with |- expect (uniform ?n) _ ==c _ =>
      destruct (uniform_unfold n (fun i => if Nat.eqb i 0 then cone else czero)) as [H1 H2];
      destruct (bernoulli_true (inverse (Pos.of_succ_nat n))) as [K1 K2] end;
    split; [eapply cle_trans; [exact H1|]; eapply cle_trans; [|exact K1]
           | eapply cle_trans; [exact K2|]; eapply cle_trans; [|exact H2]];
    apply expect_mono; intros []; [apply cle_refl | apply expect_zero | apply cle_refl | easy].
  (* the tail of [uniform (S n)] is [uniform n] *)
  destruct (uniform_unfold (S n) (fun i => if Nat.eqb i (S k) then cone else czero)) as [H1 H2].
  destruct (IH k) as [K1 K2]; [lia|].
  set (p := inverse (Pos.of_succ_nat (S n))) in *.
  assert (Hp : (1 - p) * (1 # Pos.of_succ_nat n) == 1 # Pos.of_succ_nat (S n))
    by (unfold p, Qeq, Qminus, Qplus, Qopp, Qmult; cbn [prob_val inverse Qnum Qden Pos.of_succ_nat];
        rewrite !Pos2Z.inj_mul, !Pos2Z.inj_succ; ring).
  destruct (prob_range p) as [? ?].
  split; [eapply cle_trans; [exact H1|] | eapply cle_trans; [|exact H2]]; cbn [expect bernoulli Nat.eqb].
  - intros q (Hq & a & b & [Ha|(_ & ? & [] & _)] & Hb & Hab). split; [assumption|].
    destruct Hb as [|(_ & x & [? ?]%K1 & ?)]; [lra | nra].
  - eapply cle_trans; [|apply cadd_comm]. intros q Hq.
    assert (Hp0 : 0 <= 1 - p) by lra.
    assert (Hq' : cbelow ((1 - p) * (1 # Pos.of_succ_nat n)) q) by (destruct Hq; split; lra).
    destruct (cut_open _ _ (cbelow_scal Hp0 K2 Hq')) as (a & ? & Ha).
    split; [apply Hq|]. exists a, 0. repeat split; [right; exact Ha | left; reflexivity | lra].
Qed.
