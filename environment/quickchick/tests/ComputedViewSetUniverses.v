From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Set Implicit Arguments.
(* A genuinely indexed result and a higher-kinded parameter make a view
   necessary. Its actual argument universe can be Set. *)
Inductive Effect (Request : Type -> Type) : Type -> Type :=
| Done : forall A, A -> Effect Request A
| Send : forall A, Request A -> Effect Request A
| Miss : forall A, Effect Request A.
Arguments Done {Request A} _.
Arguments Miss {Request A}.
Record Printer (A : Type) := { render : A -> option nat }.
Arguments render {A} _ _.
Definition prepare {Request A} (ops : Printer A) (value : A) : Effect Request nat :=
 match render ops value with Some n => Done n | None => Miss end.
Inductive Requests : Set -> Set := ping : Requests unit.
Unset Universe Polymorphism.
Monomorphic Inductive Executes (A : Set) (ops : Printer A) (value : A) : nat -> Prop :=
| returned : forall n, @prepare Requests A ops value = Done n ->
    @Executes A ops value n.
(* Match the default monomorphic derivation mode of ordinary requests. *)
Section Derive.
Variables (A : Set) (ops : Printer A) (value : A).
QuickChick Derive Generator for (fun output => @Executes A ops value output).
End Derive.
Print Assumptions GenSizedSuchThatExecutes.

(* The same indexed view must also remain valid in polymorphic derivations. *)
Set Universe Polymorphism.
Inductive PolyExecutes (A : Set) (ops : Printer A) (value : A) : nat -> Prop :=
| poly_returned : forall n, @prepare Requests A ops value = Done n ->
    @PolyExecutes A ops value n.
Section PolyDerive.
Variables (A : Set) (ops : Printer A) (value : A).
QuickChick Derive Generator for (fun output => @PolyExecutes A ops value output).
End PolyDerive.
Print Assumptions GenSizedSuchThatPolyExecutes.
