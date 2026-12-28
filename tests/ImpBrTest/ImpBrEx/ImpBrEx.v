
From Stdlib Require Import
     Strings.String.
From CTreeExampleUtils Require StringEnv.
From CTree Require Import
     CTree.
From CTreeImp Require Import
     ImpBr.

Import CTreeNotations.
Local Open Scope ctree_scope.
Local Open Scope string_scope.

Definition ex_prog :=
  Branch
    (Branch
      (Assign "x" (Lit 1))
      (Assign "x" (Lit 2)))
    Block.

Definition ex_prog' : ctree void1 B2 nat :=
  r <- interp_imp (denote_imp ex_prog) nil;; Ret (StringEnv.lookup "x" (fst r)).
