From Coq Require Import NArith ZArith.
From QuickChick Require Import QuickChick.
Import QcDefaultNotation.

(* Exercise the pinned fork's default generation, shrinking, equality and show
   dictionaries. This is execution coverage, not generator correctness. *)
Definition show_binary_natural (n : N) := show n.
Definition show_binary_integer (z : Z) := show z.
Definition shrink_binary_natural (n : N) := shrink n.
Definition shrink_binary_integer (z : Z) := shrink z.
QuickChick (fun (n : N) (z : Z) => andb (N.eqb n n) (Z.eqb z z)).
