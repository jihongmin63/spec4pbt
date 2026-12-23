From QuickChick Require Import QuickChick.
From Coq Require Import Arith.
Inductive BoxProp : Type := pack : Prop -> BoxProp.
Definition zzzz : nat := 0.
Inductive Root : nat -> BoxProp -> Prop :=
| root : forall zzzz payload, payload = pack (~ (zzzz = 0)) -> Root zzzz payload.
QuickChick Derive Explain Generator for (fun '(number, payload) => Root number payload).

Definition actual : GenSizedSuchThat (nat * BoxProp)
  (fun '(number, payload) => Root number payload) := GenSizedSuchThatRoot.
Definition unpack (p : BoxProp) : Prop := match p with pack P => P end.
Lemma intended_witness : Root 1 (pack (~ (1 = 0))).
Proof. constructor. reflexivity. Qed.
Lemma captured_payload_invalid : forall number,
  number <> 0 -> ~ Root number (pack (~ (zzzz = 0))).
Proof.
  intros number Hneq Hrel. inversion Hrel as [n p E]; subst.
  pose proof (f_equal unpack E) as Eprops.
  cbn [unpack zzzz] in Eprops.
  rewrite <- Eprops in Hneq. apply Hneq. reflexivity.
Qed.
Lemma exact_raw : forall fuel init_s size,
  GenSizedSuchThat_Root_OO_raw fuel init_s size =
  bindGen (@arbitrarySized nat genNatSized size)
    (fun number => bindGenOpt (returnGen (Some (pack (~ (number = 0)))))
      (fun payload => returnGen (Some (number, payload)))).
Proof. intros [|fuel] init_s size; reflexivity. Qed.
Lemma exact_public : forall size,
  @arbitrarySizeST _ _ actual size =
  bindGen (@arbitrarySized nat genNatSized size)
    (fun number => bindGenOpt (returnGen (Some (pack (~ (number = 0)))))
      (fun payload => returnGen (Some (number, payload)))).
Proof. intros. apply exact_raw. Qed.
Theorem raw_safe : forall fuel init_s size,
  Safe (fun '(number, payload) => Root number payload)
    (GenSizedSuchThat_Root_OO_raw fuel init_s size).
Proof.
  intros. rewrite exact_raw. apply safe_bindGen. intro number.
  apply safe_bindGenOpt with (Q := fun payload => payload = pack (~ (number = 0))).
  - apply safe_ret. reflexivity.
  - intros payload E; subst. apply safe_ret. constructor. reflexivity.
Qed.
Theorem public_safe : forall size,
  Safe (fun '(number, payload) => Root number payload)
    (@arbitrarySizeST _ _ actual size).
Proof. intros. apply raw_safe. Qed.
Lemma nat_support : forall size number ambient,
  number <= size -> Support (@arbitrarySized nat genNatSized size) ambient number.
Proof.
  intros size number ambient Hle.
  destruct (proj1 (randomRNatCorrect number 0 size (Nat.le_0_l size))
    (conj (Nat.le_0_l number) Hle)) as [seed Hseed].
  exists seed. exact Hseed.
Qed.
Theorem raw_support : forall fuel init_s size number ambient,
  number <= size ->
  Support (GenSizedSuchThat_Root_OO_raw fuel init_s size) ambient
    (Some (number, pack (~ (number = 0)))).
Proof.
  intros. rewrite exact_raw. eapply support_bindGen with (x := number).
  - apply nat_support. assumption.
  - eapply support_bindGenOpt with (x := pack (~ (number = 0))).
    + apply support_ret.
    + apply support_ret.
Qed.
Theorem public_support : forall size number ambient,
  number <= size ->
  Support (@arbitrarySizeST _ _ actual size) ambient
    (Some (number, pack (~ (number = 0)))).
Proof. intros. apply raw_support. assumption. Qed.
Theorem excludes_captured_raw : forall fuel init_s size number ambient,
  number <> 0 ->
  ~ Support (GenSizedSuchThat_Root_OO_raw fuel init_s size) ambient
    (Some (number, pack (~ (zzzz = 0)))).
Proof.
  intros fuel init_s size number ambient Hneq Hsupport.
  apply (captured_payload_invalid number Hneq).
  exact (raw_safe fuel init_s size ambient _ Hsupport).
Qed.
Theorem excludes_captured_public : forall size number ambient,
  number <> 0 ->
  ~ Support (@arbitrarySizeST _ _ actual size) ambient
    (Some (number, pack (~ (zzzz = 0)))).
Proof. intros. apply excludes_captured_raw. assumption. Qed.

(* Same original predicate, supported fixed-number mode. *)
QuickChick Derive Explain Generator for (fun payload => Root number payload).
Print GenSizedSuchThat_Root_IO_raw.
Definition fixed_actual (number : nat) : GenSizedSuchThat BoxProp (Root number) :=
  GenSizedSuchThatRoot0 number.
Lemma fixed_raw_execution : forall fuel init_s size number ambient seed,
  run (GenSizedSuchThat_Root_IO_raw fuel init_s size number) ambient seed =
    Some (pack (~ (number = 0))).
Proof. intros [|fuel] init_s size number ambient seed; reflexivity. Qed.
Theorem fixed_raw_safe : forall fuel init_s size number,
  Safe (Root number) (GenSizedSuchThat_Root_IO_raw fuel init_s size number).
Proof.
  intros fuel init_s size number ambient p [seed H].
  rewrite fixed_raw_execution in H. inversion H; subst. constructor. reflexivity.
Qed.
Theorem fixed_public_safe : forall size number,
  Safe (Root number) (@arbitrarySizeST _ _ (fixed_actual number) size).
Proof. intros; apply fixed_raw_safe. Qed.

(* A global wrapper preserves the exact proposition while exposing its free nat. *)
Definition negative_zero (number : nat) : Prop := ~ (number = 0).
Inductive Wrapped : nat -> BoxProp -> Prop :=
| wrapped : forall zzzz payload, payload = pack (negative_zero zzzz) -> Wrapped zzzz payload.
QuickChick Derive Explain Generator for (fun '(number, payload) => Wrapped number payload).
Print GenSizedSuchThat_Wrapped_OO_raw.
Definition wrapped_actual : GenSizedSuchThat (nat * BoxProp)
  (fun '(number, payload) => Wrapped number payload) := GenSizedSuchThatWrapped.
Theorem equivalent_wrapping : forall number payload,
  Root number payload <-> Wrapped number payload.
Proof. intros number payload; split; intro H; inversion H; subst; constructor; reflexivity. Qed.
Lemma wrapped_exact_raw : forall fuel init_s size,
  GenSizedSuchThat_Wrapped_OO_raw fuel init_s size =
  bindGen (@arbitrarySized nat genNatSized size)
    (fun number => bindGenOpt (returnGen (Some (pack (negative_zero number))))
      (fun payload => returnGen (Some (number, payload)))).
Proof. intros [|fuel] init_s size; reflexivity. Qed.
Theorem wrapped_raw_safe : forall fuel init_s size,
  Safe (fun '(number, payload) => Wrapped number payload)
    (GenSizedSuchThat_Wrapped_OO_raw fuel init_s size).
Proof.
  intros. rewrite wrapped_exact_raw. apply safe_bindGen. intro number.
  apply safe_bindGenOpt with (Q := fun payload => payload = pack (negative_zero number)).
  - apply safe_ret. reflexivity.
  - intros payload E; subst. apply safe_ret. constructor. reflexivity.
Qed.
Theorem wrapped_public_safe : forall size,
  Safe (fun '(number, payload) => Wrapped number payload)
    (@arbitrarySizeST _ _ wrapped_actual size).
Proof. intros; apply wrapped_raw_safe. Qed.

Theorem original_wrapped_execution : forall fuel init_s size ambient seed,
  run (GenSizedSuchThat_Root_OO_raw fuel init_s size) ambient seed =
  run (GenSizedSuchThat_Wrapped_OO_raw fuel init_s size) ambient seed.
Proof. intros. rewrite exact_raw, wrapped_exact_raw. reflexivity. Qed.

Print Assumptions intended_witness.
Print Assumptions captured_payload_invalid.
Print Assumptions exact_raw.
Print Assumptions exact_public.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions nat_support.
Print Assumptions raw_support.
Print Assumptions public_support.
Print Assumptions excludes_captured_raw.
Print Assumptions excludes_captured_public.
Print Assumptions fixed_raw_execution.
Print Assumptions fixed_raw_safe.
Print Assumptions fixed_public_safe.
Print Assumptions equivalent_wrapping.
Print Assumptions wrapped_exact_raw.
Print Assumptions wrapped_raw_safe.
Print Assumptions wrapped_public_safe.
Print Assumptions original_wrapped_execution.
