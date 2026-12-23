From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Inductive Leaf (A : Type) : A -> A -> Prop := leaf : forall x, Leaf A x x.
Inductive Mid (A : Type) : A -> A -> Prop := mid : forall x y, Leaf A x y -> Mid A x y.
Inductive Root (A : Type) : A -> A -> A -> Prop := root : forall x y z, Mid A x y -> z = y -> Root A x z y.
Section Derive.
Variables (A : Type) (x z : A).
Context `{Dec_Eq A}.
QuickChick Derive Generator for (fun y => Root A x z y).
QuickChick Derive Generator for (fun y => Root A x z y).
End Derive.
Definition after_section (A : Type) (x z : A) `{Dec_Eq A} : G (option A) :=
 @arbitrarySizeST A (fun y => Root A x z y) _ 4.
