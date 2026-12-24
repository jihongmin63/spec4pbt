(* Repeated constructor fields are independent rigid values until checked. *)
From QuickChick Require Import QuickChick.

Inductive SameSome : option nat -> option nat -> nat -> Prop :=
| same_some : forall n, SameSome (Some n) (Some n) 0.
QuickChick Derive Explain Generator for
  (fun out => SameSome input_left input_right out).
Print GenSizedSuchThat_SameSome_IIO_raw.

Lemma no_witness : forall out, ~ SameSome (Some 0) (Some 1) out.
Proof. intros out H; inversion H. Qed.
Lemma raw_rejects_unequal : forall f i s a seed,
  run (GenSizedSuchThat_SameSome_IIO_raw f i s (Some 0) (Some 1)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma raw_rejects_none : forall f i s a seed,
  run (GenSizedSuchThat_SameSome_IIO_raw f i s None (Some 1)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma raw_accepts_equal : forall f i s a seed,
  run (GenSizedSuchThat_SameSome_IIO_raw f i s (Some 1) (Some 1)) a seed = Some 0.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem raw_safe : forall f i s l r,
  Safe (fun out => SameSome l r out)
    (GenSizedSuchThat_SameSome_IIO_raw f i s l r).
Proof.
  intros f i s l r a out [seed H].
  destruct f; destruct l as [n|]; destruct r as [m|]; try (cbn in H; discriminate).
  all: cbn in H.
  all: match type of H with
       | context [if ?decision then _ else _] => destruct decision as [E|E]
       end; try discriminate.
  all: inversion H; subst; constructor.
Qed.
Theorem public_safe : forall l r s,
  Safe (fun out => SameSome l r out)
    (@arbitrarySizeST nat (fun out => SameSome l r out)
      (GenSizedSuchThatSameSome l r) s).
Proof. intros. apply raw_safe. Qed.
Lemma public_rejects_unequal : forall s a seed,
  run (@arbitrarySizeST nat (fun out => SameSome (Some 0) (Some 1) out)
    (GenSizedSuchThatSameSome (Some 0) (Some 1)) s) a seed = None.
Proof. intros. apply raw_rejects_unequal. Qed.

Inductive CheckedSome : option nat -> option nat -> nat -> Prop :=
| checked_some : forall n m, n = m -> CheckedSome (Some n) (Some m) 0.
QuickChick Derive Generator for
  (fun out => CheckedSome input_left input_right out).
Lemma equivalent_control : forall l r out,
  SameSome l r out <-> CheckedSome l r out.
Proof.
  intros l r out. split.
  - intro H; destruct H. constructor. reflexivity.
  - intro H; destruct H; subst. constructor.
Qed.
Lemma explicit_equality_execution : forall f i s l r a seed,
  run (GenSizedSuchThat_SameSome_IIO_raw f i s l r) a seed =
  run (GenSizedSuchThat_CheckedSome_IIO_raw f i s l r) a seed.
Proof. intros f i s l r a seed; destruct f; reflexivity. Qed.

(* One match with repeated fields and nested constructors uses the same rule. *)
Inductive NestedPair : option (nat * nat) -> nat -> Prop :=
| nested_pair : forall n, NestedPair (Some (n, n)) n.
QuickChick Derive Generator for (fun out => NestedPair input out).
Lemma nested_rejects : forall f i s a seed,
  run (GenSizedSuchThat_NestedPair_IO_raw f i s (Some (0, 1))) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma nested_accepts : forall f i s a seed,
  run (GenSizedSuchThat_NestedPair_IO_raw f i s (Some (2, 2))) a seed = Some 2.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.

(* A later match must not shadow the payload used as an output or in a premise. *)
Inductive ThreeSome : option nat -> option nat -> option nat -> nat -> Prop :=
| three_some : forall n, ThreeSome (Some n) (Some n) (Some n) n.
QuickChick Derive Generator for
  (fun out => ThreeSome input_first input_second input_third out).
Lemma three_rejects_second : forall f i s a seed,
  run (GenSizedSuchThat_ThreeSome_IIIO_raw f i s (Some 0) (Some 1) (Some 1)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma three_rejects_third : forall f i s a seed,
  run (GenSizedSuchThat_ThreeSome_IIIO_raw f i s (Some 0) (Some 0) (Some 1)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma three_accepts : forall f i s a seed,
  run (GenSizedSuchThat_ThreeSome_IIIO_raw f i s (Some 2) (Some 2) (Some 2)) a seed = Some 2.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.

Inductive GuardedSome : option nat -> option nat -> nat -> Prop :=
| guarded_some : forall n, n = 0 -> GuardedSome (Some n) (Some n) n.
QuickChick Derive Generator for
  (fun out => GuardedSome input_left input_right out).
Lemma guarded_rejects : forall f i s a seed,
  run (GenSizedSuchThat_GuardedSome_IIO_raw f i s (Some 1) (Some 0)) a seed = None.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Lemma guarded_accepts : forall f i s a seed,
  run (GenSizedSuchThat_GuardedSome_IIO_raw f i s (Some 0) (Some 0)) a seed = Some 0.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.

Print Assumptions no_witness.
Print Assumptions raw_rejects_unequal.
Print Assumptions raw_rejects_none.
Print Assumptions raw_accepts_equal.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions public_rejects_unequal.
Print Assumptions equivalent_control.
Print Assumptions explicit_equality_execution.
Print Assumptions nested_rejects.
Print Assumptions nested_accepts.
Print Assumptions three_rejects_second.
Print Assumptions three_rejects_third.
Print Assumptions three_accepts.
Print Assumptions guarded_rejects.
Print Assumptions guarded_accepts.
