From Coq Require Import NArith.
From Coq Require Import String List Bool ZArith.
From ALCoq Require Import Values.
From DataFixture Require Import Types_0000.
Import ListNotations.
Open Scope N_scope.
Open Scope string_scope.

Definition first_tree := type_tree_make "root" type_forest_EMPTY.
Definition nested_tree := type_tree_make "root"
  (type_forest_NODE first_tree type_forest_EMPTY).
Example recursive_record_equality : type_tree_equal nested_tree nested_tree = true.
Proof. reflexivity. Qed.
Example recursive_record_difference : type_tree_equal first_tree nested_tree = false.
Proof. reflexivity. Qed.
Example nested_container_equality :
  type_nested_equal
    (type_nested_PACK ([nested_tree], Some first_tree))
    (type_nested_PACK ([nested_tree], Some first_tree)) = true.
Proof. reflexivity. Qed.

(* Source lexical atom order differs from constructor declaration order. *)
Example source_atom_order :
  type_ordered_compare type_ordered_ZED type_ordered_ALPHA = Gt.
Proof. reflexivity. Qed.
(* Arguments in the common mixfix prefix are compared before A/B suffixes,
   even though their source static types differ. *)
Example heterogeneous_prefix_order :
  type_mixed_compare
    (type_mixed_variant_0 (type_narrow__ID "z"))
    (type_mixed_variant_1 (type_broad__ID "a")) = Gt.
Proof. reflexivity. Qed.

Definition independent_capabilities : ValueOps N :=
  {| equal_value := fun _ _ => false; compare_value := fun _ _ => Eq;
     print_value := fun _ _ => "debug"; unparse_value := fun _ => Some "source" |}.
Example polymorphic_equality_uses_equality :
  type_tagged_equal N independent_capabilities
    (type_tagged_FIRST 0) (type_tagged_FIRST 0) = false.
Proof. reflexivity. Qed.
Example polymorphic_order_uses_order :
  type_tagged_compare N independent_capabilities
    (type_tagged_FIRST 0) (type_tagged_FIRST 7) = Eq.
Proof. reflexivity. Qed.
Example polymorphic_record_containers :
  type_box_equal N nat_ops
    (type_box_make 1 [2; 3] (Some 4))
    (type_box_make 1 [2; 3] (Some 4)) = true.
Proof. reflexivity. Qed.
Example debug_printer_ignores_unparse_hint :
  type_hinted_print 0 (type_hinted_MARK "x") = "MARK x".
Proof. reflexivity. Qed.
Example source_unparser_uses_hint :
  type_hinted_unparse (type_hinted_MARK "x") = Some "!x".
Proof. reflexivity. Qed.
Example unreferenced_hint_argument_is_not_unparsed :
  type_ignoredHint_unparse (type_ignoredHint_SKIP first_tree) = Some "ok".
Proof. reflexivity. Qed.
Example unparse_unsupported_record : type_tree_unparse first_tree = None.
Proof. reflexivity. Qed.
Example extern_is_singleton : forall x : type_opaque, x = type_opaque_external.
Proof. destruct x; reflexivity. Qed.
Example ordinary_empty_is_empty : forall T (x : type_empty T), False.
Proof. intros T x; destruct x. Qed.
Definition recursive_alias_is_list : type_recursiveChildren := [type_recursive_make []].
Example recursive_alias_equality :
  type_recursiveChildren_equal recursive_alias_is_list recursive_alias_is_list = true.
Proof. reflexivity. Qed.
Example flat_tuple_print : type_triple_print 0 (1, true, "x") = "(1, true, x)".
Proof. reflexivity. Qed.
Example flat_tuple_unparse : type_triple_unparse (1, true, "x") = Some "(1, true, x)".
Proof. reflexivity. Qed.
(* Num.compare orders numeric representation tags before magnitudes. *)
Example numeric_representation_order :
  type_mixedNumeric_compare
    (type_mixedNumeric_variant_0 100)
    (type_mixedNumeric_variant_1 (-1)%Z) = Lt.
Proof. reflexivity. Qed.
Definition nested_poly := type_nestedPoly_STEP
  (type_bag_BAG [type_duo_DUO 1 type_nestedPoly_DONE]).
Example recursive_generic_container_equality :
  type_nestedPoly_equal nested_poly nested_poly = true.
Proof. reflexivity. Qed.
Definition nested_poly_tree := type_nestedPoly_TREE
  (type_polyTree_PTNODE [type_polyTree_PTLEAF nested_poly]).
Example recursive_generic_tree_equality :
  type_nestedPoly_equal nested_poly_tree nested_poly_tree = true.
Proof. reflexivity. Qed.

Example record_load_label : type_tree_load_LABEL (type_tree_make "root" type_forest_EMPTY) = "root".
Proof. reflexivity. Qed.
Example record_load_children : type_tree_load_CHILDREN (type_tree_make "root" type_forest_EMPTY) = type_forest_EMPTY.
Proof. reflexivity. Qed.
Example variant_load_match : type_forest_NODE_load (type_forest_NODE first_tree type_forest_EMPTY) = Some (first_tree, type_forest_EMPTY).
Proof. reflexivity. Qed.
Example variant_load_mismatch : type_forest_NODE_load type_forest_EMPTY = None.
Proof. reflexivity. Qed.
Example alias_is_definitionally_N : type_leaf = N.
Proof. reflexivity. Qed.
Print Assumptions record_load_label.
Print Assumptions record_load_children.
Print Assumptions variant_load_match.
Print Assumptions variant_load_mismatch.
Print Assumptions alias_is_definitionally_N.

Example lowercase_parameter_load :
 type_lowerBox_load_ITEM N (@type_lowerBox_make N 7 [8]) = 7.
Proof. reflexivity. Qed.
Example lowercase_parameter_ops :
 type_lowerBox_equal N nat_ops (@type_lowerBox_make N 7 [8])
   (@type_lowerBox_make N 7 [8]) = true.
Proof. reflexivity. Qed.
Example parameter_capability_scope :
 type_lowerPair_equal N bool nat_ops bool_ops
   (@type_lowerPair_LOWER N bool 7 true) (@type_lowerPair_LOWER N bool 7 true) = true.
Proof. reflexivity. Qed.
Print Assumptions lowercase_parameter_load.
Print Assumptions lowercase_parameter_ops.
Print Assumptions parameter_capability_scope.
