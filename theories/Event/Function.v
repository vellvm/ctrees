(** * Indexed functions *)

(** Copied from DeepSpec/InteractionTrees, [theories/Indexed/Function.v]
    (and the [~>] notation from [theories/Basics/Basics.v]), revision
    90a19f6eedf1899fe04e13c679ba65722fda5bd4 (MIT license, see [LICENSE]).
    The category typeclass instances are omitted. *)

(** Indexed functions have type [E ~> F], i.e., [forall T, E T -> F T],
    for some [E] and [F]. *)

(* begin hide *)
From CTree.Event Require Import
     Sum.

Set Universe Polymorphism.
(* end hide *)

(** A notation for a certain class of parametric functions.
    Some common names of things that can be represented by such a type:

    - Natural transformations (functor morphisms)
    - Monad morphisms
    - Event morphisms (if [E] and [F] are simply
      indexed types with no particular structure)
    - Event handlers (if [F] is a monad)
 *)
Notation "E ~> F" := (forall T, E T -> F T)
  (at level 99, right associativity, only parsing) : type_scope.
(* The same level as [->]. *)

(** The name of the category. *)
Definition IFun (E F : Type -> Type) : Type := E ~> F.

(** Unwrap [IFun], potentially useful for type inference. *)
Definition apply_IFun {E F T} (f : IFun E F) : E T -> F T := f T.

(** Unwrap [IFun] as [~>]. *)
Definition apply_IFun' {E F} (f : IFun E F) : E ~> F := f.

(** Wrap [~>] as [IFun]. *)
Definition as_IFun {E F} (f : E ~> F) : IFun E F := f.

(** The coproduct is case analysis on sums. *)
Definition case_sum1 {A B C : Type -> Type} (f : A ~> C) (g : B ~> C)
  : A +' B ~> C
  := fun _ ab =>
       match ab with
       | inl1 a => f _ a
       | inr1 b => g _ b
       end.
