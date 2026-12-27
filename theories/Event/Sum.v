(** * Sums of indexed types *)

(** Copied from DeepSpec/InteractionTrees, [theories/Indexed/Sum.v], revision
    90a19f6eedf1899fe04e13c679ba65722fda5bd4 (MIT license, see [LICENSE]). *)

(** In the context of interaction trees, events can be combined
    using this sum type. *)

(* begin hide *)
Set Implicit Arguments.
Set Contextual Implicit.
(* end hide *)

(** Sum of type constructors [Type -> Type].

    [sum1 : (Type -> Type) -> (Type -> Type) -> (Type -> Type)]. *)
Variant sum1 (E1 E2 : Type -> Type) (X : Type) : Type :=
| inl1 (_ : E1 X)
| inr1 (_ : E2 X).
Arguments inr1 {E1 E2} [X].
Arguments inl1 {E1 E2} [X].

(** An infix notation for convenience. *)
Notation "E1 +' E2" := (sum1 E1 E2)
  (at level 59, right associativity) : type_scope.

(** The empty indexed type. *)
Variant void1 : Type -> Prop := .

(** This sum type equips the space of indexed functions [_ ~> _] with
    the structure of a cocartesian category, see [Event.Function].
 *)

(* Eliminate [void1]. *)
Polymorphic Definition elim_void1@{u v} {E : Type@{u} -> Type@{v}}
  : forall T : Type@{u}, void1 T -> E T :=
  fun T (v : void1 T) => match v with end.
