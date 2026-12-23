From QuickChick Require Import QuickChick.

(* Raw syntax types have many constructors, with the recursive ones last. The
   two fuel cases of such a data generator differ only at the end of a long
   alternative list; telling them apart must not depend on retrying the
   comparison at every alternative. *)
Inductive item :=
| I0 | I1 (n : nat) | I2 (a b : nat) | I3 (b : bool) | I4 (n : nat) (b : bool)
| I5 | I6 (n : nat) | I7 (a b : nat) | I8 (b : bool) | I9 (n : nat) (b : bool).
Inductive items :=
| L0 | L1 (n : nat) | L2 (a b : nat) | L3 (b : bool) | L4 (i : item) | L5 (i j : item)
| L6 | L7 (n : nat) | L8 (a b : nat) | L9 (b : bool) | L10 (i : item) | L11 (i j : item)
| L12 | L13 (n : nat) | L14 (a b : nat) | L15 (b : bool) | L16 (i : item) | L17 (i j : item)
| L18 | L19 (n : nat) | L20 (a b : nat) | L21 (b : bool) | L22 (i : item) | L23 (i j : item)
| L24 | L25 (n : nat) | L26 (a b : nat) | L27 (b : bool) | L28 (i : item) | L29 (i j : item)
| L30 (l : items) (i : item).
Inductive Accepted : items -> nat -> Prop :=
| accepted_any : forall l n, Accepted l n.

QuickChick Derive Generator for (fun '(l, n) => Accepted l n).
