From Coq Require Import NArith ZArith String List Lia.
From ALCoq Require Import Values.
Import ListNotations.
Open Scope N_scope.

Example binary_natural_subtraction : subtract_nat 2%N 5%N = (-3)%Z.
Proof. reflexivity. Qed.
Example binary_natural_division : divide_nat 18446744073709551616%N 2%N = Some 9223372036854775808%N.
Proof. reflexivity. Qed.
Example binary_zero_division : divide_nat 5%N 0%N = None /\ remainder_nat 5%N 0%N = None.
Proof. split; reflexivity. Qed.
Example signed_truncation : divide_int (-7)%Z 3%Z = Some (-2)%Z /\ remainder_int (-7)%Z 3%Z = Some (-1)%Z.
Proof. split; reflexivity. Qed.
Example binary_printing : print_value nat_ops 0%nat 18446744073709551616%N = "18446744073709551616"%string.
Proof. reflexivity. Qed.
Example binary_large_index : index_list [true] 18446744073709551616%N = None.
Proof. reflexivity. Qed.
Example binary_large_slice : slice_list [true] 4611686018427387903%N 1%N = Some [].
Proof. reflexivity. Qed.
Theorem subtraction_preserves_integer_difference x y :
 subtract_nat (N.of_nat x) (N.of_nat y) = (Z.of_nat x - Z.of_nat y)%Z.
Proof. unfold subtract_nat. rewrite !nat_N_Z. reflexivity. Qed.
Print Assumptions subtraction_preserves_integer_difference.

Universe high.
Constraint Set < high.
Definition lifted_nat_ops : ValueOps@{high} N := nat_ops.
Example lifted_numeric_equality : equal_value lifted_nat_ops 7%N 7%N = true.
Proof. reflexivity. Qed.
Print Assumptions lifted_numeric_equality.
