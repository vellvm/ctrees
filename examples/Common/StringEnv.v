(** * Environments mapping string variables to [nat]

    Association lists shared by the example languages. A variable absent from
    the environment reads as [0]; [update] removes every previous binding of the
    key, so that overwriting a variable twice is an equality of environments. *)

From Stdlib Require Import Lists.List Strings.String.
Import ListNotations.

Definition lookup (x : string) (s : list (string * nat)) : nat :=
  match List.find (fun p => String.eqb x (fst p)) s with
  | Some (_, v) => v
  | None => 0%nat
  end.

Definition update (x : string) (v : nat) (s : list (string * nat)) : list (string * nat) :=
  (x, v) :: List.filter (fun p => negb (String.eqb x (fst p))) s.

Lemma update_update x v w s : update x v (update x w s) = update x v s.
Proof.
  unfold update.
  cbn [List.filter fst]. rewrite String.eqb_refl. cbn [negb].
  f_equal. apply List.forallb_filter_id, List.forallb_filter.
Qed.
