From Coq Require Import NArith ZArith String List.
From ALCoq Require Import Execution Values.
From FixtureSpec Require Import Spec.
From FixtureSpec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope N_scope.
#[local] Hint Extern 0 (_ = _) => reflexivity : numeric.
#[local] Hint Constructors
large_eval_path large_eval add_eval_path add_eval
multiply_eval_path multiply_eval difference_eval_path difference_eval
negative_eval_path negative_eval quotient_eval_path quotient_eval
remainder_eval_path remainder_eval less_eval_path less_eval
length_eval_path length_eval text_length_eval_path text_length_eval : numeric.
#[local] Hint Extern 1 => progress (unfold add_paths, difference_paths, large_paths, length_paths, less_paths, multiply_paths, negative_paths, quotient_paths, remainder_paths, text_length_paths in *) : numeric.
Ltac run := unfold large, add, multiply, difference, negative, quotient, remainder, less, length, text_length; eexists; solve [eauto 8 with numeric nocore].
Example large_literal : large 18446744073709551616.
Proof. run. Qed.
Print Assumptions large_literal.
Example large_sum : add 18446744073709551616 3 18446744073709551619.
Proof. run. Qed.
Print Assumptions large_sum.
Example binary_product : multiply 4294967296 4294967296 18446744073709551616.
Proof. run. Qed.
Print Assumptions binary_product.
Example negative_difference : difference 2 5 (-3)%Z.
Proof. run. Qed.
Print Assumptions negative_difference.
Example negative_natural : negative 7 (-7)%Z.
Proof. run. Qed.
Print Assumptions negative_natural.
Example signed_quotient : quotient (-7)%Z 3%Z (-2)%Z.
Proof. run. Qed.
Print Assumptions signed_quotient.
Example signed_remainder : remainder (-7)%Z 3%Z (-1)%Z.
Proof. run. Qed.
Print Assumptions signed_remainder.
Example binary_comparison : less 18446744073709551615 18446744073709551616 true.
Proof. run. Qed.
Print Assumptions binary_comparison.
Example list_length : length [2;3;4] 3.
Proof. run. Qed.
Print Assumptions list_length.
Example byte_length : text_length "abc"%string 3.
Proof. run. Qed.
Print Assumptions byte_length.
