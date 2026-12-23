From QuickChick Require Import QuickChick.

(* Keep this exact source and first derivation: blocked-a01 captured the local
   payload while lowering the ground Some equality into a temporary match. *)
Inductive Wrapped : option (option nat) -> Prop :=
| wrapped : forall eq_scrutinee7_ : option nat,
    eq_scrutinee7_ = None -> Some 0 = Some 0 -> Wrapped (Some eq_scrutinee7_).
QuickChick Derive Generator for (fun out => Wrapped out).
Print GenSizedSuchThat_Wrapped_O_raw.
Lemma relation_requires_none : forall payload,
  Wrapped (Some payload) -> payload = None.
Proof. intros payload H. inversion H; subst. reflexivity. Qed.
Lemma impossible_output : ~ Wrapped (Some (Some 0)).
Proof. intro H. apply relation_requires_none in H. discriminate. Qed.
Lemma raw_always_right : forall f i s ambient seed,
  run (GenSizedSuchThat_Wrapped_O_raw f i s) ambient seed = Some (Some None).
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Lemma raw_supports_right : forall f i s ambient,
  Support (GenSizedSuchThat_Wrapped_O_raw f i s) ambient (Some (Some None)).
Proof. intros. exists newRandomSeed. apply raw_always_right. Qed.
Theorem raw_safe : forall f i s,
  Safe Wrapped (GenSizedSuchThat_Wrapped_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite raw_always_right in H.
  inversion H; subst. constructor; reflexivity.
Qed.
Theorem wrong_output_unsupported : forall f i s ambient,
  ~ Support (GenSizedSuchThat_Wrapped_O_raw f i s) ambient (Some (Some (Some 0))).
Proof. intros f i s ambient [seed H]. rewrite raw_always_right in H. discriminate. Qed.
Lemma public_always_right : forall size ambient seed,
  run (@arbitrarySizeST (option (option nat)) Wrapped
    GenSizedSuchThatWrapped size) ambient seed = Some (Some None).
Proof. intros. apply raw_always_right. Qed.
Theorem public_safe : forall size,
  Safe Wrapped (@arbitrarySizeST (option (option nat)) Wrapped
      GenSizedSuchThatWrapped size).
Proof. intros. apply raw_safe. Qed.
Theorem public_wrong_output_unsupported : forall size ambient,
  ~ Support (@arbitrarySizeST (option (option nat)) Wrapped
      GenSizedSuchThatWrapped size) ambient (Some (Some (Some 0))).
Proof. intros. apply wrong_output_unsupported. Qed.

Inductive Renamed : option (option nat) -> Prop :=
| renamed : forall payload : option nat,
    payload = None -> Some 0 = Some 0 -> Renamed (Some payload).
QuickChick Derive Generator for (fun out => Renamed out).
Lemma alpha_equivalent_relations : forall out, Wrapped out <-> Renamed out.
Proof.
  intro out. split; intro H; inversion H; subst; constructor;
    assumption || reflexivity.
Qed.
Lemma renamed_always_right : forall f i s ambient seed,
  run (GenSizedSuchThat_Renamed_O_raw f i s) ambient seed = Some (Some None).
Proof. intros f i s ambient seed; destruct f; reflexivity. Qed.
Theorem alpha_equivalent_execution : forall f i s ambient seed,
  run (GenSizedSuchThat_Wrapped_O_raw f i s) ambient seed =
  run (GenSizedSuchThat_Renamed_O_raw f i s) ambient seed.
Proof. intros. rewrite raw_always_right, renamed_always_right. reflexivity. Qed.
Theorem renamed_raw_safe : forall f i s,
  Safe Renamed (GenSizedSuchThat_Renamed_O_raw f i s).
Proof.
  intros f i s ambient out [seed H]. rewrite renamed_always_right in H.
  inversion H; subst. constructor; reflexivity.
Qed.
Theorem renamed_public_safe : forall size,
  Safe Renamed (@arbitrarySizeST (option (option nat)) Renamed
    GenSizedSuchThatRenamed size).
Proof. intros. apply renamed_raw_safe. Qed.

(* Multiple equality temporaries surround a rigid/repeated constructor field.
   Both matching and residual checks must retain the original input value. *)
Inductive Residual : nat -> option nat -> Prop :=
| residual : forall eq_field0_ eq_scrutinee0_,
    eq_scrutinee0_ = eq_field0_ ->
    Some eq_scrutinee0_ = Some eq_field0_ ->
    Some 0 = Some 0 -> Residual eq_field0_ (Some eq_scrutinee0_).
QuickChick Derive Generator for (fun out => Residual input out).
Print GenSizedSuchThat_Residual_IO_raw.
Lemma residual_execution : forall f i s input ambient seed,
  run (GenSizedSuchThat_Residual_IO_raw f i s input) ambient seed = Some (Some input).
Proof.
  intros f i s input ambient seed; destruct f; cbn.
  all: match goal with
  | |- context [if ?decision then _ else _] => destruct decision as [E|E]
  end; try reflexivity; congruence.
Qed.
Theorem residual_raw_safe : forall f i s input,
  Safe (Residual input) (GenSizedSuchThat_Residual_IO_raw f i s input).
Proof.
  intros f i s input ambient out [seed H]. rewrite residual_execution in H.
  inversion H; subst. constructor; reflexivity.
Qed.
Theorem residual_public_safe : forall size input,
  Safe (Residual input) (@arbitrarySizeST (option nat) (Residual input)
    (GenSizedSuchThatResidual input) size).
Proof. intros. apply residual_raw_safe. Qed.

Print Assumptions relation_requires_none.
Print Assumptions impossible_output.
Print Assumptions raw_always_right.
Print Assumptions raw_supports_right.
Print Assumptions raw_safe.
Print Assumptions wrong_output_unsupported.
Print Assumptions public_always_right.
Print Assumptions public_safe.
Print Assumptions public_wrong_output_unsupported.
Print Assumptions alpha_equivalent_relations.
Print Assumptions renamed_always_right.
Print Assumptions alpha_equivalent_execution.
Print Assumptions renamed_raw_safe.
Print Assumptions renamed_public_safe.
Print Assumptions residual_execution.
Print Assumptions residual_raw_safe.
Print Assumptions residual_public_safe.

(* An indexed computed scrutinee exercises the continuation view and convoy
   compiler with source names from their own temporary-name families. *)
Inductive Call : Type -> Type := Ask : Call nat.
Inductive Action (C : Type -> Type) : Type -> Type :=
| Return : forall A, A -> Action C A
| Unmatched : forall A, Action C A.
Definition computed (A : Type) (x : A) : Action Call A := @Return Call A x.
Opaque computed.
Inductive View : forall A : Type, A -> A -> Prop :=
| view : forall (qc_view_arg0_ : Type)
    (qc_view_handler0_ qc_scrutinee0_ : qc_view_arg0_),
    computed qc_view_arg0_ qc_view_handler0_ = @Return Call qc_view_arg0_ qc_scrutinee0_ ->
    View qc_view_arg0_ qc_view_handler0_ qc_scrutinee0_.
QuickChick Derive Generator for (fun out => View A input out).
Print GenSizedSuchThat_View_IIO_raw.
Transparent computed.
Lemma view_execution : forall A f i s (input : A) ambient seed,
  run (GenSizedSuchThat_View_IIO_raw f i s A input) ambient seed = Some input.
Proof. intros A f i s input ambient seed; destruct f; unfold computed; reflexivity. Qed.
Theorem view_raw_safe : forall A f i s (input : A),
  Safe (View A input) (GenSizedSuchThat_View_IIO_raw f i s A input).
Proof.
  intros A f i s input ambient out [seed H]. rewrite view_execution in H.
  inversion H; subst. constructor. unfold computed; reflexivity.
Qed.
Theorem view_public_safe : forall A size (input : A),
  Safe (View A input) (@arbitrarySizeST A (View A input)
    (@GenSizedSuchThatView A input) size).
Proof. intros. apply view_raw_safe. Qed.
Print Assumptions view_execution.
Print Assumptions view_raw_safe.
Print Assumptions view_public_safe.
