From Coq Require Import NArith List.
From ALCoq Require Import Execution.
From FixtureSpec Require Import Spec DirectAutomation.
Import ListNotations.
Open Scope N_scope.

Example list_pattern_continuation : from_list [3;9] 6.
Proof. unfold from_list. eexists. direct_construct. Qed.
Example option_pattern_continuation : from_option (Some 4) 8.
Proof. unfold from_option. eexists. direct_construct. Qed.
Example tuple_pattern_continuation : from_tuple (2,7) 9.
Proof. unfold from_tuple. eexists. direct_construct. Qed.
Example variant_pattern_continuation : from_variant (type_choice_VALUE 5) 10.
Proof. unfold from_variant. eexists. direct_construct. Qed.
Example primitive_lambda_scope : lambda_scope true false false.
Proof. unfold lambda_scope. eexists. direct_construct. Qed.
Print Assumptions list_pattern_continuation.
Print Assumptions option_pattern_continuation.
Print Assumptions tuple_pattern_continuation.
Print Assumptions variant_pattern_continuation.
Print Assumptions primitive_lambda_scope.
