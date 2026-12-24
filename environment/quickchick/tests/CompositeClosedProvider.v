From QuickChick Require Import QuickChick.
Inductive Pair (A B : Set) : Set := pair : A -> B -> Pair A B.
Inductive Bag (A : Set) : Set := bag : list A -> Bag A.
Inductive Label : Set := label : nat -> Label.
Inductive Node : Set := leaf : Label -> Node | branch : Bag (Pair nat Node) -> Node.
Inductive Any (A : Set) : A -> Prop := any : forall x, Any A x.
Inductive Root : Node -> Prop := root : forall x, Any Node x -> Root x.
QuickChick Derive Generator for (fun x => Root x).
Print Assumptions GenSizedSuchThatRoot.
