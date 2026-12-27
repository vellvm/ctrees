(** * Theorems for [CTree.Event.Function] *)

(** Copied from DeepSpec/InteractionTrees, [theories/Indexed/FunctionFacts.v],
    revision 90a19f6eedf1899fe04e13c679ba65722fda5bd4
    (MIT license, see [LICENSE]). *)

(* begin hide *)
From Stdlib Require Import
     Setoid
     Morphisms.

From CTree.Event Require Import
     Function
     Relation.

Set Universe Polymorphism.
(* end hide *)

#[global]
Instance Proper_apply_IFun {E F : Type -> Type} {T : Type}
         (RE : forall T, E T -> E T -> Prop)
         (RF : forall T, F T -> F T -> Prop)
  : Proper (i_respectful RE RF ==> RE T ==> RF T) apply_IFun.
Proof.
  repeat red; eauto.
Qed.

Lemma fold_apply_IFun {E F : Type -> Type} {T : Type}
  : forall (f : E ~> F) (t : E T),
    f _ t = apply_IFun f t.
Proof.
  reflexivity.
Qed.
