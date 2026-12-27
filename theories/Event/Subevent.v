(** * Extensible effects *)

(** Adapted from DeepSpec/InteractionTrees, [theories/Core/Subevent.v] and the
    [ReSum] instances of [theories/Basics/CategoryOps.v], revision
    90a19f6eedf1899fe04e13c679ba65722fda5bd4 (MIT license, see [LICENSE]).
    The generic categorical [ReSum] class is specialized here to indexed
    functions. *)

(** Notations to handle large sums and classes for extensible effects. *)

(* begin hide *)
From CTree.Event Require Import
     Sum
     Function.
(* end hide *)

(** Automatic application of commutativity and associativity for
    sums types constructed with [sum1].

    N.B. This is prone to infinite instance resolution loops.
    Put the following option at the top of your [.v] files to
    bound the instance search depth:

[[
  Typeclasses eauto := 5.
]]

    Higher numbers allow bigger instances but grow the search
    space exponentially.
 *)

Class Subevent (E F : Type -> Type) := subevent : E ~> F.

Notation "E -< F" := (Subevent E F)
  (at level 92, left associativity) : type_scope.

#[global] Hint Mode Subevent ! ! : typeclass_instances.

(** The instance weights on [Subevent_inl] (8) and [Subevent_inr] (9) are so
    that, if you have a list [E +' E +' F] (associated to the right:
    [E +' (E +' F)]), then the first one will be picked for the inclusion
    [E -< E +' E +' F]. *)

#[global] Instance Subevent_id {E : Type -> Type} : E -< E :=
  fun _ e => e.

#[global] Instance Subevent_sum {E1 E2 F : Type -> Type}
         `{E1 -< F} `{E2 -< F} : E1 +' E2 -< F :=
  case_sum1 subevent subevent.

#[global] Instance Subevent_inl {E F G : Type -> Type}
         `{E -< F} : E -< F +' G | 8 :=
  fun _ e => inl1 (subevent _ e).

#[global] Instance Subevent_inr {E F G : Type -> Type}
         `{E -< F} : E -< G +' F | 9 :=
  fun _ e => inr1 (subevent _ e).

(** Notations to construct and pattern-match on nested sums. *)
Module Import SumNotations.

Declare Scope sum_scope.
Delimit Scope sum_scope with sum.
Bind Scope sum_scope with sum1.

Notation "(| x )" := (inr1 x) : sum_scope.
Notation "( x |)" := (inl1 x) : sum_scope.
Notation "(| x |)" := (inr1 (inl1 x)) : sum_scope.
Notation "(|| x )" := (inr1 (inr1 x)) : sum_scope.
Notation "(|| x |)" := (inr1 (inr1 (inl1 x))) : sum_scope.
Notation "(||| x )" := (inr1 (inr1 (inr1 x))) : sum_scope.
Notation "(||| x |)" := (inr1 (inr1 (inr1 (inl1 x)))) : sum_scope.
Notation "(|||| x )" := (inr1 (inr1 (inr1 (inr1 x)))) : sum_scope.
Notation "(|||| x |)" :=
  (inr1 (inr1 (inr1 (inr1 (inl1 x))))) : sum_scope.
Notation "(||||| x )" :=
  (inr1 (inr1 (inr1 (inr1 (inr1 x))))) : sum_scope.
Notation "(||||| x |)" :=
  (inr1 (inr1 (inr1 (inr1 (inr1 (inl1 x)))))) : sum_scope.
Notation "(|||||| x )" :=
  (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 x)))))) : sum_scope.
Notation "(|||||| x |)" :=
  (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inl1 x))))))) : sum_scope.
Notation "(||||||| x )" :=
  (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 (inr1 x))))))) : sum_scope.

End SumNotations.

Local Open Scope sum_scope.

Lemma subevent_subevent' : forall {E F} `{E -< F} {X} (e : E X),
    @subevent F F _ X (@subevent E F _ X e) = subevent X e.
Proof.
  reflexivity.
Qed.

Lemma subevent_subevent : forall {E F G :Type -> Type} (SEF: E -< F) (SFG: F -< G) T (e : E T),
    @subevent F G SFG T (@subevent E F SEF T e) =
    @subevent E G (fun x f => SFG _ (SEF _ f)) T e.
Proof.
  reflexivity.
Qed.

#[global] Instance subevent_void1 {E}: void1 -< E := fun T e => match e with end.

Lemma subevent_left {E F R} (e: E R):
  @subevent E (E +' F) (@Subevent_inl E E F Subevent_id) R e = inl1 e.
Proof.
  reflexivity.
Qed.

Lemma subevent_right {E F R} (e: F R):
  @subevent F (E +' F) (@Subevent_inr F F E Subevent_id) R e = inr1 e.
Proof.
  reflexivity.
Qed.
