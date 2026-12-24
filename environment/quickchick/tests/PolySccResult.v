From QuickChick Require Import QuickChick.
From Coq Require Import List NArith.
Import ListNotations.
Inductive Ref : Type -> Type -> Type :=
| Id : forall A, Ref A A
| Mapping : forall X Y, Ref X Y -> Ref (list X) (list Y)
| Concrete : Ref N nat.
Inductive Apply : forall A B, Ref A B -> A -> B -> nat -> Prop :=
| apply_concrete : forall x ys t, Scan N N (Id N) [x] ys t -> Apply N nat Concrete x (length ys) t
| apply_id : forall A x, Apply A A (Id A) x x 0
| apply_map : forall X Y r xs ys t, Scan X Y r xs ys t -> Apply (list X) (list Y) (Mapping X Y r) xs ys t
with Scan : forall X Y, Ref X Y -> list X -> list Y -> nat -> Prop :=
| scan_nil : forall X Y r, Scan X Y r [] [] 0
| scan_cons : forall X Y r x xs y ys t u, Apply X Y r x y t -> Scan X Y r xs ys u -> Scan X Y r (x::xs) (y::ys) (S u).
Section Derive.
Variables (A B : Type) (r : Ref A B) (x : A).
QuickChick Derive Generator for (fun '(y,t) => Apply A B r x y t).
End Derive.
