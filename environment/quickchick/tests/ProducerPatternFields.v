(* repair-m2-02: producer post-matches preserve defined value constraints. *)
From QuickChick Require Import QuickChick.
Definition fixed_payload_field : nat := 0.
Inductive Supply : option (nat * nat) -> Prop :=
| supply : Supply (Some (0, 1)).
Inductive Consumer : nat -> Prop :=
| consume : forall out,
    Supply (Some (out, fixed_payload_field)) -> Consumer out.
QuickChick Derive Explain Generator for (fun out => Consumer out).
Print GenSizedSuchThat_Consumer_O_raw.
Lemma no_consumer : forall out, ~ Consumer out.
Proof. intros out H. inversion H; subst. inversion H0. Qed.
Lemma raw_rejects : forall fuel init_s s ambient seed,
  run (GenSizedSuchThat_Consumer_O_raw fuel init_s s) ambient seed = None.
Proof.
  intros fuel init_s s ambient seed. destruct fuel; cbn;
    destruct (randomSplit seed); reflexivity.
Qed.
Theorem raw_safe : forall fuel init_s s,
  Safe Consumer (GenSizedSuchThat_Consumer_O_raw fuel init_s s).
Proof.
  intros fuel init_s s ambient out [seed H]. rewrite raw_rejects in H. discriminate.
Qed.
Theorem public_safe : forall s,
  Safe Consumer (@arbitrarySizeST nat Consumer GenSizedSuchThatConsumer s).
Proof. intros. apply raw_safe. Qed.
Lemma public_rejects : forall s ambient seed,
  run (@arbitrarySizeST nat Consumer GenSizedSuchThatConsumer s) ambient seed = None.
Proof. intros. apply raw_rejects. Qed.

(* Literal control agrees with the defined value on every execution. *)
Inductive ConsumerLiteral : nat -> Prop :=
| consume_literal : forall out, Supply (Some (out, 0)) -> ConsumerLiteral out.
QuickChick Derive Generator for (fun out => ConsumerLiteral out).
Lemma literal_raw_rejects : forall fuel init_s s ambient seed,
  run (GenSizedSuchThat_ConsumerLiteral_O_raw fuel init_s s) ambient seed = None.
Proof.
  intros fuel init_s s ambient seed. destruct fuel; cbn;
    destruct (randomSplit seed); reflexivity.
Qed.

(* A matching defined field still succeeds, independently of all size axes. *)
Inductive GoodSupply : option (nat * nat) -> Prop :=
| good_supply : GoodSupply (Some (2, 0)).
Inductive GoodConsumer : nat -> Prop :=
| good_consume : forall out,
    GoodSupply (Some (out, fixed_payload_field)) -> GoodConsumer out.
QuickChick Derive Generator for (fun out => GoodConsumer out).
Lemma good_raw_accepts : forall fuel init_s s ambient seed,
  run (GenSizedSuchThat_GoodConsumer_O_raw fuel init_s s) ambient seed = Some 2.
Proof.
  intros fuel init_s s ambient seed. destruct fuel; cbn;
    destruct (randomSplit seed); reflexivity.
Qed.
Theorem good_raw_safe : forall fuel init_s s,
  Safe GoodConsumer (GenSizedSuchThat_GoodConsumer_O_raw fuel init_s s).
Proof.
  intros fuel init_s s ambient out [seed H]. rewrite good_raw_accepts in H.
  inversion H; subst. constructor. constructor.
Qed.
Theorem good_public_safe : forall s,
  Safe GoodConsumer (@arbitrarySizeST nat GoodConsumer GenSizedSuchThatGoodConsumer s).
Proof. intros. apply good_raw_safe. Qed.
Lemma good_public_accepts : forall s ambient seed,
  run (@arbitrarySizeST nat GoodConsumer GenSizedSuchThatGoodConsumer s) ambient seed = Some 2.
Proof. intros. apply good_raw_accepts. Qed.

(* Multiple constructor layers and two residual fields are both retained. *)
Definition other_field : bool := false.
Inductive NestedSupply : option (nat * (nat * bool)) -> Prop :=
| nested_supply : NestedSupply (Some (3, (0, true))).
Inductive NestedConsumer : nat -> Prop :=
| nested_consume : forall out,
    NestedSupply (Some (out, (fixed_payload_field, other_field))) -> NestedConsumer out.
QuickChick Derive Generator for (fun out => NestedConsumer out).
Lemma nested_raw_rejects : forall f i s a seed,
  run (GenSizedSuchThat_NestedConsumer_O_raw f i s) a seed = None.
Proof. intros f i s a seed. destruct f; cbn; destruct (randomSplit seed); reflexivity. Qed.
Theorem nested_raw_safe : forall f i s,
  Safe NestedConsumer (GenSizedSuchThat_NestedConsumer_O_raw f i s).
Proof. intros f i s a out [seed H]. rewrite nested_raw_rejects in H. discriminate. Qed.

(* An undetermined existential type must be rejected rather than erased. *)
Inductive HiddenPayload : Type := hidden_payload : forall A : Type, nat -> HiddenPayload.
Inductive HiddenSupply : HiddenPayload -> Prop :=
| hidden_supply : HiddenSupply (hidden_payload bool 0).
Inductive HiddenConsumer : nat -> Prop :=
| hidden_consume : forall out, HiddenSupply (hidden_payload nat out) -> HiddenConsumer out.
Fail QuickChick Derive Generator for (fun out => HiddenConsumer out).
Fail Check GenSizedSuchThatHiddenConsumer.

(* An undecidable value field requests its own equality contract and rolls back. *)
Definition fixed_function : nat -> nat := fun n => n.
Definition other_function : nat -> nat := fun n => S n.
Inductive FunctionPayload : Type :=
| function_payload : nat -> (nat -> nat) -> FunctionPayload.
Inductive FunctionSupply : FunctionPayload -> Prop :=
| function_supply : FunctionSupply (function_payload 0 other_function).
Inductive FunctionConsumer : nat -> Prop :=
| function_consume : forall out,
    FunctionSupply (function_payload out fixed_function) -> FunctionConsumer out.
Fail QuickChick Derive Generator for (fun out => FunctionConsumer out).
Fail Check GenSizedSuchThatFunctionConsumer.

Print Assumptions no_consumer.
Print Assumptions raw_rejects.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions public_rejects.
Print Assumptions literal_raw_rejects.
Print Assumptions good_raw_accepts.
Print Assumptions good_raw_safe.
Print Assumptions good_public_safe.
Print Assumptions good_public_accepts.
Print Assumptions nested_raw_rejects.
Print Assumptions nested_raw_safe.
