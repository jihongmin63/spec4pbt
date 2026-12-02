From Coq Require Import NArith String List.
From ALCoq Require Import Values.
From DataFixture Require Import Types_0000.
Import ListNotations.
Open Scope string_scope.
Set Universe Polymorphism.

(* Type itself cannot inhabit a Set parameter. Exercise both data and its
   ValueOps support at this higher universe, without comparing types. *)
Definition universe_values : g_fixture_type_box Type :=
  @g_fixture_record_box Type N (@cons Type Z (@nil Type)) (@Some Type bool).
Definition universe_ops : ValueOps Type :=
  {| equal_value := fun _ _ => true; compare_value := fun _ _ => Eq;
     print_value := fun _ _ => "type"; unparse_value := fun _ => Some "type" |}.
Example higher_universe_record :
  g_fixture_type_box_equal Type universe_ops universe_values universe_values = true.
Proof. reflexivity. Qed.
Print Assumptions higher_universe_record.

(* A closed nullary source datatype must not gain a spurious universe parameter.
   Such parameters multiply through nested concrete contexts. *)
Fail Check g_fixture_type_universeToken@{Set}.
Definition ground_context : Set := g_fixture_type_universeContext.
Definition high_mapping : g_fixture_type_mapping Type Type :=
  g_fixture_case_bag_x3a_0 [].
Example higher_universe_alias :
  g_fixture_type_mapping_equal Type Type universe_ops universe_ops
    high_mapping high_mapping = true.
Proof. reflexivity. Qed.
Print Assumptions higher_universe_alias.

Section CumulativeData.
Universes low high.
Constraint low < high.
Definition lift_box {A : Type@{low}} (x : g_fixture_type_box@{low} A) :
  g_fixture_type_box@{high} A := x.
End CumulativeData.
