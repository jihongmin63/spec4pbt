From Coq Require Import NArith.
From Coq Require Import List ZArith.
Require Import Types Casts.
Import ListNotations.
Open Scope N_scope.

Example cast_nat_int : cast_from_N_to_Z 7%N = Some 7%Z.
Proof. reflexivity. Qed.
Example cast_negative : cast_from_Z_to_N (-1)%Z = None.
Proof. reflexivity. Qed.
Example cast_zero : cast_from_Z_to_N 0%Z = Some 0%N.
Proof. reflexivity. Qed.
Example cast_list_success : cast_from_list_Z_end_to_list_N_end [2%Z;0%Z] = Some [2%N;0%N].
Proof. reflexivity. Qed.
Example cast_list_failure : cast_from_list_Z_end_to_list_N_end [2%Z;(-1)%Z] = None.
Proof. reflexivity. Qed.
Example cast_option_empty : cast_from_option_Z_end_to_option_N_end None = Some None.
Proof. reflexivity. Qed.
Example cast_option_failure : cast_from_option_Z_end_to_option_N_end (Some (-1)%Z) = None.
Proof. reflexivity. Qed.
Example cast_tuple : cast_from_product_N_and_option_Z_end_and_list_Z_end_end_to_product_Z_and_option_N_end_and_list_N_end_end (2%N, Some 3%Z, [4%Z]) =
  Some (2%Z, Some 3%N, [4%N]).
Proof. reflexivity. Qed.
Example cast_variant : cast_from_type_narrow_to_type_broad (type_narrow_VALUE 3%N) =
  Some (type_broad_VALUE 3%Z).
Proof. reflexivity. Qed.
Example cast_variant_missing : cast_from_type_broad_to_type_narrow type_broad_OTHER = None.
Proof. reflexivity. Qed.
Example cast_variant_field_failure : cast_from_type_broad_to_type_narrow (type_broad_VALUE (-1)%Z) = None.
Proof. reflexivity. Qed.
Example cast_alias : cast_from_type_aliasNarrow_to_type_aliasBroad (type_narrow_VALUE 1%N) =
  Some (type_broad_VALUE 1%Z).
Proof. reflexivity. Qed.
Example cast_recursive : cast_from_type_narrowTree_to_type_broadTree
  (type_narrowTree_BRANCH [type_narrowTree_OPTIONAL
    (Some (type_narrowTree_LEAF 3%N))]) =
  Some (type_broadTree_BRANCH [type_broadTree_OPTIONAL
    (Some (type_broadTree_LEAF 3%Z))]).
Proof. reflexivity. Qed.
Example cast_recursive_failure : cast_from_type_broadTree_to_type_narrowTree
  (type_broadTree_BRANCH [type_broadTree_EXTRA]) = None.
Proof. reflexivity. Qed.
Example cast_generic : cast_from_type_tagged_of_N_end_to_type_tagged_of_Z_end (@type_tagged_TAG N 4%N) =
  Some (@type_tagged_TAG Z 4%Z).
Proof. reflexivity. Qed.
Example cast_record_invariant : cast_from_type_invariant_of_N_end_to_type_invariant_of_Z_end (@type_invariant_make N 1%N) = None.
Proof. reflexivity. Qed.
Example cast_nested_generic : cast_from_type_nestedNarrow_to_type_nestedBroad
  (type_nestedNarrow_WRAP (type_bag_BAG
    [type_nestedNarrow_STOP])) =
  Some (type_nestedBroad_WRAP (type_bag_BAG
    [type_nestedBroad_STOP])).
Proof. reflexivity. Qed.
Example cast_nested_generic_failure : cast_from_type_nestedBroad_to_type_nestedNarrow
  (type_nestedBroad_WRAP (type_bag_BAG
    [type_nestedBroad_EXTRA])) = None.
Proof. reflexivity. Qed.
Example cast_mutual : cast_from_type_mutualNarrowA_to_type_mutualBroadA
  (type_mutualNarrowA_A (type_mutualNarrowB_B None)) =
  Some (type_mutualBroadA_A (type_mutualBroadB_B None)).
Proof. reflexivity. Qed.
Example cast_mutual_failure : cast_from_type_mutualBroadA_to_type_mutualNarrowA
  (type_mutualBroadA_A type_mutualBroadB_EXTRA) = None.
Proof. reflexivity. Qed.
Example cast_parametric_identity (T : Type) (x : type_tagged T) :
  cast_from_type_tagged_of_T_end_to_type_tagged_of_T_end T x = Some x.
Proof. reflexivity. Qed.
