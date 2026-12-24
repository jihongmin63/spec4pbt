(* Regression for repair-m2-01: defined value fields are constraints. *)
From QuickChick Require Import QuickChick.
From Coq Require Import List.
Definition fixed : nat := List.length (@nil nat).
Inductive ConstantField : nat -> nat -> Prop :=
| constant_field : forall input,
    Some input = Some fixed -> ConstantField input 0.
QuickChick Derive Generator for (fun out => ConstantField input out).
Lemma impossible : ~ ConstantField 1 0.
Proof. intro H; inversion H; subst. unfold fixed in *. discriminate. Qed.
Lemma raw_rejects : forall f init_s s ambient seed,
  Generators.run (GenSizedSuchThat_ConstantField_IO_raw f init_s s 1)
    ambient seed = None.
Proof. intros f init_s s ambient seed. destruct f; reflexivity. Qed.
Lemma raw_accepts : forall f init_s s ambient seed,
  Generators.run (GenSizedSuchThat_ConstantField_IO_raw f init_s s 0)
    ambient seed = Some 0.
Proof. intros f init_s s ambient seed. destruct f; reflexivity. Qed.
Theorem raw_safe : forall f init_s s input,
  Safe (fun out => ConstantField input out)
    (GenSizedSuchThat_ConstantField_IO_raw f init_s s input).
Proof.
  intros f init_s s input ambient out [seed H].
  destruct f; destruct input; cbn in H; inversion H; subst;
    constructor; reflexivity.
Qed.
Theorem public_safe : forall size input,
  Safe (fun out => ConstantField input out)
    (@arbitrarySizeST nat (fun out => ConstantField input out)
      (GenSizedSuchThatConstantField input) size).
Proof. intros. apply raw_safe. Qed.
Lemma public_rejects : forall size ambient seed,
  Generators.run (@arbitrarySizeST nat (fun out => ConstantField 1 out)
    (GenSizedSuchThatConstantField 1) size) ambient seed = None.
Proof. intros. apply raw_rejects. Qed.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions raw_rejects.
Print Assumptions raw_accepts.
Print Assumptions public_rejects.

(* Preserve constraints below multiple constructors and through applications. *)
Inductive NestedField : nat -> nat -> Prop :=
| nested_field : forall input,
    Some (Some fixed) = Some (Some input) -> NestedField input 0.
QuickChick Derive Generator for (fun out => NestedField input out).
Lemma nested_rejects : forall f i s a seed,
  run (GenSizedSuchThat_NestedField_IO_raw f i s 1) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Definition offset (input : nat) := S input.
Inductive AppliedField : nat -> nat -> nat -> Prop :=
| applied_field : forall left_input right_input,
    Some right_input = Some (offset left_input) -> AppliedField left_input right_input 0.
QuickChick Derive Generator for (fun out => AppliedField left_input right_input out).
Lemma applied_rejects : forall f i s a seed,
  run (GenSizedSuchThat_AppliedField_IIO_raw f i s 0 0) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma applied_accepts : forall f i s a seed,
  run (GenSizedSuchThat_AppliedField_IIO_raw f i s 0 1) a seed = Some 0.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.

(* A repeated output field is bound once and compared at later occurrences. *)
Inductive RepeatedField : nat -> nat -> nat -> Prop :=
| repeated_field : forall left_input right_input result,
    Some (left_input, right_input) = Some (result, result) -> RepeatedField left_input right_input result.
QuickChick Derive Generator for (fun out => RepeatedField left_input right_input out).
Lemma repeated_rejects : forall f i s a seed,
  run (GenSizedSuchThat_RepeatedField_IIO_raw f i s 0 1) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma repeated_accepts : forall f i s a seed,
  run (GenSizedSuchThat_RepeatedField_IIO_raw f i s 1 1) a seed = Some 1.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.

(* A function-valued defined field needs an unavailable field Dec_Eq;
   the derivation must reject it instead of silently accepting every input. *)
Definition fixed_function : nat -> nat := fun n => n.
Inductive FunctionField : (nat -> nat) -> nat -> Prop :=
| function_field : forall input,
    Some input = Some fixed_function -> FunctionField input 0.
Fail QuickChick Derive Generator for (fun out => FunctionField input out).
Print Assumptions nested_rejects.
Print Assumptions applied_rejects.
Print Assumptions applied_accepts.
Print Assumptions repeated_rejects.
Print Assumptions repeated_accepts.

(* An existential type absent from the result indices cannot be erased. *)
Inductive HiddenType : Type := hidden_type : forall A : Type, HiddenType.
Definition hidden_bool := hidden_type bool.
Inductive HiddenTypeField : nat -> Prop :=
| hidden_type_field : hidden_bool = hidden_type nat -> HiddenTypeField 0.
Fail QuickChick Derive Generator for HiddenTypeField.
