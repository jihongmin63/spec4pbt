From Coq Require Import NArith List.
From ALCoq Require Import Execution Values.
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

Example lowercase_type_parameter : typed_identity N nat_ops 7 7.
Proof. unfold typed_identity. eexists. direct_construct. Qed.
Example reserved_callable : coq_SProp 7 7.
Proof. unfold coq_SProp. eexists. direct_construct. Qed.
Example data_callable_modules :
 type_choice (type_choice_VALUE 7) (type_choice_VALUE 7).
Proof. unfold type_choice. eexists. direct_construct. Qed.
Print Assumptions lowercase_type_parameter.
Print Assumptions reserved_callable.
Print Assumptions data_callable_modules.
