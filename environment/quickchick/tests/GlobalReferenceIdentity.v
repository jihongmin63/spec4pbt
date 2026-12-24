From QuickChick Require Import QuickChick.

Module Here.
Inductive Token := Zero | One.
(* Exact blocked relation: preserve the explicit global under local Zero. *)
Inductive OnlyZero : Token -> Prop :=
| only : forall Zero : Token, Zero = One -> OnlyZero Here.Zero.
QuickChick Derive Explain Generator for (fun out => OnlyZero out).
Set Printing All.
Print GenSizedSuchThat_OnlyZero_O_raw.
Print GenSizedSuchThatOnlyZero.
Unset Printing All.
Lemma relation_output : forall out, OnlyZero out -> out = Here.Zero.
Proof. intros out H; inversion H; reflexivity. Qed.
Lemma wrong_output_absent : ~ OnlyZero One.
Proof. intro H; pose proof (relation_output _ H); discriminate. Qed.
Lemma intended_output_present : OnlyZero Here.Zero.
Proof. apply (only One). reflexivity. Qed.
Lemma raw_execution : forall fuel init_size size ambient seed,
  run (GenSizedSuchThat_OnlyZero_O_raw fuel init_size size) ambient seed = Some Here.Zero.
Proof. intros fuel init_size size ambient seed; destruct fuel; reflexivity. Qed.
Theorem raw_safe : forall fuel init_size size,
  Safe OnlyZero (GenSizedSuchThat_OnlyZero_O_raw fuel init_size size).
Proof.
  intros fuel init_size size ambient out [seed H]; rewrite raw_execution in H;
    inversion H; subst; apply intended_output_present.
Qed.
Lemma public_execution : forall size ambient seed,
  run (@arbitrarySizeST Token OnlyZero GenSizedSuchThatOnlyZero size) ambient seed = Some Here.Zero.
Proof. intros; apply raw_execution. Qed.
Theorem public_safe : forall size,
  Safe OnlyZero (@arbitrarySizeST Token OnlyZero GenSizedSuchThatOnlyZero size).
Proof. intros; apply raw_safe. Qed.
Lemma wrong_result_never_returned : forall fuel init_size size ambient seed,
  run (GenSizedSuchThat_OnlyZero_O_raw fuel init_size size) ambient seed <> Some One.
Proof. intros; rewrite raw_execution; discriminate. Qed.

Inductive Alpha : Token -> Prop :=
| alpha : forall payload : Token, payload = One -> Alpha Here.Zero.
QuickChick Derive Generator for (fun out => Alpha out).
Lemma alpha_equivalent : forall out, OnlyZero out <-> Alpha out.
Proof.
  intro out; split; intro H; inversion H; subst;
    [apply (alpha One)|apply (only One)]; reflexivity.
Qed.
Lemma alpha_execution : forall fuel init_size size ambient seed,
  run (GenSizedSuchThat_Alpha_O_raw fuel init_size size) ambient seed = Some Here.Zero.
Proof. intros fuel init_size size ambient seed; destruct fuel; reflexivity. Qed.
Theorem alpha_raw_safe : forall fuel init_size size,
  Safe Alpha (GenSizedSuchThat_Alpha_O_raw fuel init_size size).
Proof.
  intros fuel init_size size ambient out [seed H]; rewrite alpha_execution in H;
    inversion H; subst; apply (alpha One); reflexivity.
Qed.
Theorem alpha_public_safe : forall size,
  Safe Alpha (@arbitrarySizeST Token Alpha GenSizedSuchThatAlpha size).
Proof. intros; apply alpha_raw_safe. Qed.
Lemma alpha_public_execution : forall size ambient seed,
  run (@arbitrarySizeST Token Alpha GenSizedSuchThatAlpha size) ambient seed = Some Here.Zero.
Proof. intros; apply alpha_execution. Qed.
Lemma alpha_same_execution : forall f i s a seed,
  run (GenSizedSuchThat_OnlyZero_O_raw f i s) a seed =
  run (GenSizedSuchThat_Alpha_O_raw f i s) a seed.
Proof. intros; rewrite raw_execution, alpha_execution; reflexivity. Qed.

Inductive Empty : Token -> Prop :=
| empty : forall Zero : Token, Zero = One -> Here.Zero = One -> Empty Here.Zero.
QuickChick Derive Explain Generator for (fun out => Empty out).
Print GenSizedSuchThat_Empty_O_raw.
Lemma empty_has_no_inhabitants : forall out, ~ Empty out.
Proof. intros out H; inversion H; discriminate. Qed.
Lemma empty_execution : forall fuel init_size size ambient seed,
  run (GenSizedSuchThat_Empty_O_raw fuel init_size size) ambient seed = None.
Proof. intros fuel init_size size ambient seed; destruct fuel; reflexivity. Qed.
Theorem empty_raw_safe : forall fuel init_size size,
  Safe Empty (GenSizedSuchThat_Empty_O_raw fuel init_size size).
Proof. intros f i s ambient out [seed H]; rewrite empty_execution in H; discriminate. Qed.
Theorem empty_public_safe : forall size,
  Safe Empty (@arbitrarySizeST Token Empty GenSizedSuchThatEmpty size).
Proof. intros; apply empty_raw_safe. Qed.

(* Inductive and constant heads must remain global beneath the same spelling. *)
Inductive TypeName : Token -> Prop :=
| type_name : forall Token : bool, Token = true ->
    forall payload : Here.Token, payload = Here.Zero -> TypeName payload.
QuickChick Derive Explain Generator for (fun out => TypeName out).
Print GenSizedSuchThat_TypeName_O_raw.
Lemma type_name_execution : forall f i s a seed,
  run (GenSizedSuchThat_TypeName_O_raw f i s) a seed = Some Here.Zero.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem type_name_raw_safe : forall f i s, Safe TypeName (GenSizedSuchThat_TypeName_O_raw f i s).
Proof.
  intros f i s a out [seed H]; rewrite type_name_execution in H; inversion H; subst.
  apply (type_name true); reflexivity.
Qed.
Theorem type_name_public_safe : forall s,
  Safe TypeName (@arbitrarySizeST Token TypeName GenSizedSuchThatTypeName s).
Proof. intros; apply type_name_raw_safe. Qed.

Definition chosen : Token := Here.Zero.
Inductive ConstName : Token -> Prop :=
| const_name : forall chosen : Token, chosen = One -> ConstName Here.chosen.
QuickChick Derive Explain Generator for (fun out => ConstName out).
Print GenSizedSuchThat_ConstName_O_raw.
Lemma const_name_execution : forall f i s a seed,
  run (GenSizedSuchThat_ConstName_O_raw f i s) a seed = Some Here.Zero.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem const_name_raw_safe : forall f i s, Safe ConstName (GenSizedSuchThat_ConstName_O_raw f i s).
Proof.
  intros f i s a out [seed H]; rewrite const_name_execution in H; inversion H; subst.
  apply (const_name One); reflexivity.
Qed.
Theorem const_name_public_safe : forall s,
  Safe ConstName (@arbitrarySizeST Token ConstName GenSizedSuchThatConstName s).
Proof. intros; apply const_name_raw_safe. Qed.
End Here.

Module View := Here.
Module Other.
Inductive Token := Zero | One.
End Other.
Import Other.
(* Alias paths must resolve to the same identity, distinct from imported Zero. *)
Inductive ViaAlias : Here.Token -> Prop :=
| via_alias : forall Zero : Here.Token, Zero = Here.One -> ViaAlias View.Zero.
QuickChick Derive Explain Generator for (fun out => ViaAlias out).
Print GenSizedSuchThat_ViaAlias_O_raw.
Lemma alias_execution : forall f i s a seed,
  run (GenSizedSuchThat_ViaAlias_O_raw f i s) a seed = Some Here.Zero.
Proof. intros f i s a seed; destruct f; reflexivity. Qed.
Theorem alias_raw_safe : forall f i s, Safe ViaAlias (GenSizedSuchThat_ViaAlias_O_raw f i s).
Proof.
  intros f i s a out [seed H]; rewrite alias_execution in H; inversion H; subst.
  apply (via_alias Here.One); reflexivity.
Qed.
Theorem alias_public_safe : forall s,
  Safe ViaAlias (@arbitrarySizeST Here.Token ViaAlias GenSizedSuchThatViaAlias s).
Proof. intros; apply alias_raw_safe. Qed.

Print Assumptions Here.relation_output.
Print Assumptions Here.wrong_output_absent.
Print Assumptions Here.intended_output_present.
Print Assumptions Here.raw_execution.
Print Assumptions Here.raw_safe.
Print Assumptions Here.public_execution.
Print Assumptions Here.public_safe.
Print Assumptions Here.wrong_result_never_returned.
Print Assumptions Here.alpha_equivalent.
Print Assumptions Here.alpha_execution.
Print Assumptions Here.alpha_raw_safe.
Print Assumptions Here.alpha_public_safe.
Print Assumptions Here.alpha_public_execution.
Print Assumptions Here.alpha_same_execution.
Print Assumptions Here.empty_has_no_inhabitants.
Print Assumptions Here.empty_execution.
Print Assumptions Here.empty_raw_safe.
Print Assumptions Here.empty_public_safe.
Print Assumptions Here.type_name_execution.
Print Assumptions Here.type_name_raw_safe.
Print Assumptions Here.type_name_public_safe.
Print Assumptions Here.const_name_execution.
Print Assumptions Here.const_name_raw_safe.
Print Assumptions Here.const_name_public_safe.
Print Assumptions alias_execution.
Print Assumptions alias_raw_safe.
Print Assumptions alias_public_safe.
