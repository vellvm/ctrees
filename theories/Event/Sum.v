(** * Sums of indexed types *)

(** [sum1] combines two event families. *)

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

(** ** Relations between events *)

Abbreviation rel1 E F := (forall X Y, E X -> F Y -> Prop).

(** ** Monads with effects

    The effects of a [ctree] as operations of an arbitrary monad [M]:
    external events, branching, observable steps and stuck computations. *)

Polymorphic Class MonadTrigger (E : Type -> Type) (M : Type -> Type) : Type :=
  mtrigger : forall {X}, E X -> M X.

Polymorphic Class MonadBr (B : Type -> Type) (M : Type -> Type) : Type :=
  mbr : forall {X}, B X -> M X.

Polymorphic Class MonadStep (M : Type -> Type) : Type :=
  mstep : M unit.

Polymorphic Class MonadStuck (M : Type -> Type) : Type :=
  mstuck : forall X, M X.
Arguments mstuck {M MonadStuck} X.
