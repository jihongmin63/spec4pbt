From QuickChick Require Import QuickChick.
From Coq Require Import Arith.

(* Keep this the first derivation: this is the exact blocked-pre-04 source,
   whose constructor-local v_input2_ previously captured the generated formal. *)
Inductive Copy : forall (input : nat), nat -> Prop :=
| copy : forall v_input2_, Copy v_input2_ v_input2_.
QuickChick Derive Explain Generator for (fun out => Copy input out).
Print GenSizedSuchThat_Copy_IO_raw.

Lemma copy_requires_equality : forall input output,
  Copy input output -> input = output.
Proof. intros input output H; destruct H; reflexivity. Qed.
Lemma no_copy_one_zero : ~ Copy 1 0.
Proof. intro H; apply copy_requires_equality in H; discriminate. Qed.

Lemma raw_execution : forall fuel init_s size input ambient seed,
  run (GenSizedSuchThat_Copy_IO_raw fuel init_s size input) ambient seed = Some input.
Proof. intros fuel init_s size input ambient seed; destruct fuel; reflexivity. Qed.
Theorem raw_safe : forall fuel init_s size input,
  Safe (Copy input) (GenSizedSuchThat_Copy_IO_raw fuel init_s size input).
Proof.
  intros fuel init_s size input ambient output [seed H].
  rewrite raw_execution in H. inversion H; subst. constructor.
Qed.
Theorem public_safe : forall size input,
  Safe (Copy input) (@arbitrarySizeST nat (Copy input) (GenSizedSuchThatCopy input) size).
Proof. intros. apply raw_safe. Qed.
Lemma public_execution : forall size input ambient seed,
  run (@arbitrarySizeST nat (Copy input) (GenSizedSuchThatCopy input) size)
    ambient seed = Some input.
Proof. intros. apply raw_execution. Qed.
Lemma raw_supports_input : forall fuel init_s size input ambient,
  Support (GenSizedSuchThat_Copy_IO_raw fuel init_s size input) ambient (Some input).
Proof.
  intros. unfold Support. exists newRandomSeed. apply raw_execution.
Qed.
Theorem no_raw_supports_wrong : forall fuel init_s size input output ambient,
  input <> output ->
  ~ Support (GenSizedSuchThat_Copy_IO_raw fuel init_s size input) ambient (Some output).
Proof.
  intros fuel init_s size input output ambient Hneq [seed H].
  rewrite raw_execution in H. inversion H; subst. contradiction.
Qed.
Corollary no_raw_supports_zero : forall fuel init_s size ambient,
  ~ Support (GenSizedSuchThat_Copy_IO_raw fuel init_s size 1) ambient (Some 0).
Proof. intros. apply no_raw_supports_wrong. discriminate. Qed.
Corollary no_public_supports_zero : forall size ambient,
  ~ Support (@arbitrarySizeST nat (Copy 1) (GenSizedSuchThatCopy 1) size)
      ambient (Some 0).
Proof. intros. apply no_raw_supports_zero. Qed.

Inductive CopyAlpha : forall (input : nat), nat -> Prop :=
| copy_alpha : forall renamed, CopyAlpha renamed renamed.
QuickChick Derive Generator for (fun out => CopyAlpha input out).
Lemma alpha_raw_execution : forall fuel init_s size input ambient seed,
  run (GenSizedSuchThat_CopyAlpha_IO_raw fuel init_s size input) ambient seed = Some input.
Proof. intros fuel init_s size input ambient seed; destruct fuel; reflexivity. Qed.
Theorem alpha_equivalent_relations : forall input output,
  Copy input output <-> CopyAlpha input output.
Proof. intros input output. split; intro H; destruct H; constructor. Qed.
Theorem alpha_equivalent_execution : forall fuel init_s size input ambient seed,
  run (GenSizedSuchThat_Copy_IO_raw fuel init_s size input) ambient seed =
  run (GenSizedSuchThat_CopyAlpha_IO_raw fuel init_s size input) ambient seed.
Proof. intros. rewrite raw_execution, alpha_raw_execution. reflexivity. Qed.
Theorem alpha_raw_safe : forall fuel init_s size input,
  Safe (CopyAlpha input) (GenSizedSuchThat_CopyAlpha_IO_raw fuel init_s size input).
Proof.
  intros fuel init_s size input ambient output [seed H].
  rewrite alpha_raw_execution in H. inversion H; subst. constructor.
Qed.
Theorem alpha_public_safe : forall size input,
  Safe (CopyAlpha input)
    (@arbitrarySizeST nat (CopyAlpha input) (GenSizedSuchThatCopyAlpha input) size).
Proof. intros. apply alpha_raw_safe. Qed.

(* A uniform parameter remains intentionally shared; the formal value is fresh
   and its dependent type is preserved. *)
Inductive PolyCopy (A : Type) : A -> A -> Prop :=
| poly_copy : forall v_input2_, PolyCopy A v_input2_ v_input2_.
QuickChick Derive Generator for (fun out => PolyCopy A input out).
Theorem poly_raw_execution : forall A fuel init_s size (input : A) ambient seed,
  run (GenSizedSuchThat_PolyCopy_IIO_raw fuel init_s size A input)
    ambient seed = Some input.
Proof. intros A fuel init_s size input ambient seed; destruct fuel; reflexivity. Qed.
Theorem poly_raw_safe : forall A fuel init_s size (input : A),
  Safe (PolyCopy A input) (GenSizedSuchThat_PolyCopy_IIO_raw fuel init_s size A input).
Proof.
  intros A fuel init_s size input ambient output [seed H].
  rewrite poly_raw_execution in H. inversion H; subst. constructor.
Qed.

Print Assumptions copy_requires_equality.
Print Assumptions no_copy_one_zero.
Print Assumptions raw_execution.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions public_execution.
Print Assumptions raw_supports_input.
Print Assumptions no_raw_supports_wrong.
Print Assumptions no_raw_supports_zero.
Print Assumptions no_public_supports_zero.
Print Assumptions alpha_raw_execution.
Print Assumptions alpha_equivalent_relations.
Print Assumptions alpha_equivalent_execution.
Print Assumptions alpha_raw_safe.
Print Assumptions alpha_public_safe.
Print Assumptions poly_raw_execution.
Print Assumptions poly_raw_safe.

(* Internal match-field unknowns use the same map domain. This source name
   previously made the second Some pattern shadow the first rigid value. *)
Inductive SameUnknown : option nat -> option nat -> nat -> Prop :=
| same_unknown : forall unkn_0_, SameUnknown (Some unkn_0_) (Some unkn_0_) 0.
QuickChick Derive Explain Generator for
  (fun out => SameUnknown left_input right_input out).
Print GenSizedSuchThat_SameUnknown_IIO_raw.
Lemma unknown_rejects_unequal : forall f i s a seed,
  run (GenSizedSuchThat_SameUnknown_IIO_raw f i s (Some 0) (Some 1)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma unknown_accepts_equal : forall f i s a seed,
  run (GenSizedSuchThat_SameUnknown_IIO_raw f i s (Some 1) (Some 1)) a seed = Some 0.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem unknown_raw_safe : forall f i s l r,
  Safe (fun out => SameUnknown l r out)
    (GenSizedSuchThat_SameUnknown_IIO_raw f i s l r).
Proof.
  intros f i s l r a out [seed H].
  destruct f; destruct l as [n|]; destruct r as [m|]; try (cbn in H; discriminate).
  all: cbn in H.
  all: match type of H with
       | context [if ?decision then _ else _] => destruct decision as [E|E]
       end; try discriminate.
  all: inversion H; subst; constructor.
Qed.
Theorem unknown_public_safe : forall l r s,
  Safe (fun out => SameUnknown l r out)
    (@arbitrarySizeST nat (fun out => SameUnknown l r out)
      (GenSizedSuchThatSameUnknown l r) s).
Proof. intros. apply unknown_raw_safe. Qed.
Print Assumptions unknown_rejects_unequal.
Print Assumptions unknown_accepts_equal.
Print Assumptions unknown_raw_safe.
Print Assumptions unknown_public_safe.
