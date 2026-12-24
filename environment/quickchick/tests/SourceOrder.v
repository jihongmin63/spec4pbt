From QuickChick Require Import QuickChick.

(* Compile with QC_SOURCE_ORDER_TRACE=1. Only operation=premise-* records
   count toward each expected sequence; input/refinement operations may occur
   at the current ordinal. These fixed declarations distinguish source order
   from a one-candidate search and exercise the public command path. *)

Module Width.
Inductive Wide : nat -> nat -> Prop := wide : Wide 0 0.
Inductive Narrow : nat -> Prop := narrow : Narrow 0.
Inductive Ordered : nat -> nat -> Prop :=
| width_ordered : forall x y, Wide x y -> Narrow x -> Ordered x y.
(* EXPECT Width.width_ordered Gen: 0 premise-produce Wide; 1 premise-check Narrow. *)
QuickChick Derive Generator for (fun '(x, y) => Ordered x y).
(* EXPECT Width.width_ordered Check: 0 premise-check Wide; 1 premise-check Narrow. *)
QuickChick Derive Checker for (Ordered x y).
End Width.

Module Interleave.
Inductive A : nat -> Prop := a : A 0.
Inductive B : nat -> Prop := b : B 0.
Inductive C : nat -> Prop := c : C 0.
Inductive Ordered : nat -> nat -> Prop :=
| interleave_ordered : forall x y, A x -> B y -> C x -> Ordered x y.
(* EXPECT Interleave.interleave_ordered Gen:
   0 premise-produce A; 1 premise-produce B; 2 premise-check C.
   Group concatenation would move C ahead of B. *)
QuickChick Derive Generator for (fun '(x, y) => Ordered x y).
(* EXPECT Interleave.interleave_ordered Check:
   0 premise-check A; 1 premise-check B; 2 premise-check C. *)
QuickChick Derive Checker for (Ordered x y).
End Interleave.

Module Eager.
Inductive A : nat -> Prop := a : A 0.
Inductive Ready : Prop := ready : Ready.
Inductive C : nat -> Prop := c : C 0.
Inductive Ordered : nat -> Prop :=
| eager_ordered : forall x, A x -> Ready -> C x -> Ordered x.
(* EXPECT Eager.eager_ordered Gen:
   0 premise-produce A; 1 premise-check Ready; 2 premise-check C.
   Ready has no variable dependencies and must stay between A and C. *)
QuickChick Derive Generator for (fun x => Ordered x).
End Eager.

Module Duplicate.
Inductive A : nat -> Prop := a : A 0.
Inductive Ordered : nat -> Prop :=
| duplicate_ordered : forall x, A x -> A x -> Ordered x.
(* EXPECT Duplicate.duplicate_ordered Gen:
   0 premise-produce A; 1 premise-check A. Both occurrences must survive. *)
QuickChick Derive Generator for (fun x => Ordered x).
End Duplicate.

Module Child.
Inductive Wide : nat -> nat -> Prop := wide : Wide 0 0.
Inductive Narrow : nat -> Prop := narrow : Narrow 0.
Inductive Inner : nat -> nat -> Prop :=
| child_inner : forall x y, Wide x y -> Narrow x -> Inner x y.
Inductive Outer : nat -> nat -> Prop :=
| child_outer : forall x y, Inner x y -> Outer x y.
(* No Inner instance is supplied: deriving Outer must derive Inner with the
   same planner. EXPECT Child.child_inner Gen:
   0 premise-produce Wide; 1 premise-check Narrow. *)
QuickChick Derive Generator for (fun '(x, y) => Outer x y).
(* EXPECT Child.child_inner Check:
   0 premise-check Wide; 1 premise-check Narrow. *)
QuickChick Derive Checker for (Outer x y).
End Child.

Module Recursive.
Inductive Even : nat -> Prop :=
| even_zero : Even 0
| even_step : forall n, Even n -> Even (S (S n)).
QuickChick Derive Generator for (fun n => Even n).
QuickChick Derive Checker for (Even n).

Inductive Left : nat -> Prop :=
| left_zero : Left 0
| left_step : forall n, Right n -> Left (S n)
with Right : nat -> Prop :=
| right_step : forall n, Left n -> Right (S n).
QuickChick Derive Generator for (fun n => Left n).
QuickChick Derive Checker for (Left n).
End Recursive.
