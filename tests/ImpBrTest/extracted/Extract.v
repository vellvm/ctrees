Require Extraction.
Require ExtrOcamlBasic.
From Stdlib Require ExtrOcamlIntConv.
Unset Universe Checking.
Require ImpBrEx.ImpBrEx.

Extraction Language OCaml.
Extraction Blacklist String List Char Core Z.
Set Extraction Output Directory ".".
(* Extraction must look through opaque Stdlib/ExtLib constants; this is expected. *)
Set Warnings "-extraction-opaque-accessed".

Recursive Extraction Library ExtrOcamlBasic.
Recursive Extraction Library ExtrOcamlIntConv.
Recursive Extraction Library ImpBrEx.
