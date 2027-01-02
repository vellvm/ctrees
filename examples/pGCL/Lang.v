(*|
===========================================
pGCL: a language of probabilistic programs
===========================================

The probabilistic guarded command language of McIver and Morgan (Abstraction,
Refinement and Proof for Probabilistic Systems, 2005), denoted as trees that
draw from a carrier [M] of subdistributions (see [Event.Prob]).

[Choice d c1 c2] draws from any coin [d] of the carrier. The choice of pGCL that
runs [c1] with probability [p], written [{ c1 } [p] { c2 }], is
[Choice (bernoulli p) c1 c2] at [M := spmf]. Demonic choice is left out: it needs
a carrier that mixes both kinds of choice.

Expressions and guards are functions of the store, and a variable that was never
assigned reads as [0].

.. coq:: none
|*)

From Stdlib Require Import Strings.String.

From CTree Require Import
     CTree
     Event.Prob
     Utils.StringEnv.

Import CTreeNotations.
Local Open Scope ctree_scope.

Set Implicit Arguments.

(*|
.. coq::
|*)
Definition store := list (string * nat).

Inductive com (M : Type -> Type) : Type :=
| Skip
| Abort
| Assign (x : string) (e : store -> nat)
| Seq (c1 c2 : com M)
| If (b : store -> bool) (c1 c2 : com M)
| Choice (d : M bool) (c1 c2 : com M)
| While (b : store -> bool) (c : com M).
Arguments Skip {M}.
Arguments Abort {M}.
Arguments Assign {M} x e.

Fixpoint denote {M : Type -> Type} (c : com M) (s : store) : ctree void1 (draw M) store :=
  match c with
  | Skip => Ret s
  | Abort => Stuck
  | Assign x e => Ret (update x (e s) s)
  | Seq c1 c2 => s' <- denote c1 s ;; denote c2 s'
  | If b c1 c2 => if b s then denote c1 s else denote c2 s
  | Choice d c1 c2 => Br d (fun b : bool => if b then denote c1 s else denote c2 s)
  | While b c =>
      CTree.iter (fun s => if b s then (s' <- denote c s ;; Ret (inl s')) else Ret (inr s)) s
  end.
Notation "⟦ c ⟧" := (denote c).
