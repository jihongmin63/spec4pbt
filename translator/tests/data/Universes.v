From Coq Require Import NArith String List.
From ALCoq Require Import Values.
From DataFixture Require Import Types_0000.
Import ListNotations.
Open Scope string_scope.
Set Universe Polymorphism.

(* Type itself cannot inhabit a Set parameter. Exercise both data and its
   ValueOps support at this higher universe, without comparing types. *)
Definition universe_values : type_box Type :=
  @type_box_make Type N (@cons Type Z (@nil Type)) (@Some Type bool).
Definition universe_ops : ValueOps Type :=
  {| equal_value := fun _ _ => true; compare_value := fun _ _ => Eq;
     print_value := fun _ _ => "type"; unparse_value := fun _ => Some "type" |}.
Example higher_universe_record :
  type_box_equal Type universe_ops universe_values universe_values = true.
Proof. reflexivity. Qed.
Print Assumptions higher_universe_record.

(* A closed nullary source datatype must not gain a spurious universe parameter.
   Such parameters multiply through nested concrete contexts. *)
Fail Check type_universeToken@{Set}.
Definition ground_context : Set := type_universeContext.
Definition high_mapping : type_mapping Type Type :=
  type_bag_BAG [].
Example higher_universe_alias :
  type_mapping_equal Type Type universe_ops universe_ops
    high_mapping high_mapping = true.
Proof. reflexivity. Qed.
Print Assumptions higher_universe_alias.

Section CumulativeData.
Universes low high.
Constraint low < high.
Definition lift_box {A : Type@{low}} (x : type_box@{low} A) :
  type_box@{high} A := x.
End CumulativeData.
