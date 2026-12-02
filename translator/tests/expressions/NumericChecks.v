From Coq Require Import NArith ZArith String List.
From ALCoq Require Import Execution Values.
From FixtureSpec Require Import Spec.
From FixtureSpec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope N_scope.
#[local] Hint Extern 0 (_ = _) => reflexivity : numeric.
#[local] Hint Constructors
g_fixture_dec_large_branch g_fixture_dec_large_scan g_fixture_dec_large_execute g_fixture_dec_add_branch g_fixture_dec_add_scan g_fixture_dec_add_execute g_fixture_dec_multiply_branch g_fixture_dec_multiply_scan g_fixture_dec_multiply_execute g_fixture_dec_difference_branch g_fixture_dec_difference_scan g_fixture_dec_difference_execute g_fixture_dec_negative_branch g_fixture_dec_negative_scan g_fixture_dec_negative_execute g_fixture_dec_quotient_branch g_fixture_dec_quotient_scan g_fixture_dec_quotient_execute g_fixture_dec_remainder_branch g_fixture_dec_remainder_scan g_fixture_dec_remainder_execute g_fixture_dec_less_branch g_fixture_dec_less_scan g_fixture_dec_less_execute g_fixture_dec_length_branch g_fixture_dec_length_scan g_fixture_dec_length_execute g_fixture_dec_text_x5f_length_branch g_fixture_dec_text_x5f_length_scan g_fixture_dec_text_x5f_length_execute : numeric.
Ltac run := unfold g_fixture_dec_large, g_fixture_dec_add, g_fixture_dec_multiply, g_fixture_dec_difference, g_fixture_dec_negative, g_fixture_dec_quotient, g_fixture_dec_remainder, g_fixture_dec_less, g_fixture_dec_length, g_fixture_dec_text_x5f_length; eexists; solve [eauto 8 with numeric nocore].
Example large_literal : g_fixture_dec_large 18446744073709551616.
Proof. run. Qed.
Print Assumptions large_literal.
Example large_sum : g_fixture_dec_add 18446744073709551616 3 18446744073709551619.
Proof. run. Qed.
Print Assumptions large_sum.
Example binary_product : g_fixture_dec_multiply 4294967296 4294967296 18446744073709551616.
Proof. run. Qed.
Print Assumptions binary_product.
Example negative_difference : g_fixture_dec_difference 2 5 (-3)%Z.
Proof. run. Qed.
Print Assumptions negative_difference.
Example negative_natural : g_fixture_dec_negative 7 (-7)%Z.
Proof. run. Qed.
Print Assumptions negative_natural.
Example signed_quotient : g_fixture_dec_quotient (-7)%Z 3%Z (-2)%Z.
Proof. run. Qed.
Print Assumptions signed_quotient.
Example signed_remainder : g_fixture_dec_remainder (-7)%Z 3%Z (-1)%Z.
Proof. run. Qed.
Print Assumptions signed_remainder.
Example binary_comparison : g_fixture_dec_less 18446744073709551615 18446744073709551616 true.
Proof. run. Qed.
Print Assumptions binary_comparison.
Example list_length : g_fixture_dec_length [2;3;4] 3.
Proof. run. Qed.
Print Assumptions list_length.
Example byte_length : g_fixture_dec_text_x5f_length "abc"%string 3.
Proof. run. Qed.
Print Assumptions byte_length.
