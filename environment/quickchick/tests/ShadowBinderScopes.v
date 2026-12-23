(* Binder identity must survive zeta, lexical shadowing and unification. *)
From QuickChick Require Import QuickChick.
From Coq Require Import List.
Import ListNotations.

Inductive Shadowed : nat -> nat -> Prop :=
| shadowed : forall n,
    (let saved := n in List.map (fun n : nat => saved) [1]) = [1] ->
    Shadowed n 0.
QuickChick Derive Explain Generator for (fun out => Shadowed input out).
Print GenSizedSuchThat_Shadowed_IO_raw.
Lemma no_shadowed_zero : forall out, ~ Shadowed 0 out.
Proof. intros out H. inversion H; subst. cbn in H0. discriminate. Qed.
Lemma raw_rejects_zero : forall f i s a seed,
  run (GenSizedSuchThat_Shadowed_IO_raw f i s 0) a seed = None.
Proof. intros f i s a seed. destruct f; reflexivity. Qed.
Lemma raw_accepts_one : forall f i s a seed,
  run (GenSizedSuchThat_Shadowed_IO_raw f i s 1) a seed = Some 0.
Proof. intros f i s a seed. destruct f; reflexivity. Qed.
Theorem shadowed_raw_safe : forall f i s input,
  Safe (Shadowed input) (GenSizedSuchThat_Shadowed_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.
Theorem shadowed_public_safe : forall input s,
  Safe (Shadowed input)
    (@arbitrarySizeST nat (Shadowed input) (GenSizedSuchThatShadowed input) s).
Proof. intros. apply shadowed_raw_safe. Qed.
Lemma public_rejects_zero : forall s a seed,
  run (@arbitrarySizeST nat (Shadowed 0) (GenSizedSuchThatShadowed 0) s) a seed = None.
Proof. reflexivity. Qed.

Inductive Renamed : nat -> nat -> Prop :=
| renamed : forall n,
    (let saved := n in List.map (fun inner : nat => saved) [1]) = [1] ->
    Renamed n 0.
QuickChick Derive Generator for (fun out => Renamed input out).
Theorem alpha_equivalent_relations : forall input out,
  Shadowed input out <-> Renamed input out.
Proof. intros input out. split; intro H; inversion H; subst; constructor; assumption. Qed.
Theorem alpha_equivalent_raw : forall f i s input a seed,
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Renamed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem renamed_raw_safe : forall f i s input,
  Safe (Renamed input) (GenSizedSuchThat_Renamed_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.
Theorem renamed_public_safe : forall input s,
  Safe (Renamed input)
    (@arbitrarySizeST nat (Renamed input) (GenSizedSuchThatRenamed input) s).
Proof. intros. apply renamed_raw_safe. Qed.

(* A binder matching the scheduler's eventual input name also cannot capture. *)
Inductive InputName : nat -> nat -> Prop :=
| input_name : forall n,
    (let saved := n in List.map (fun input0 : nat => saved) [1]) = [1] ->
    InputName n 0.
QuickChick Derive Generator for (fun out => InputName input out).
Theorem input_name_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_InputName_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem input_name_raw_safe : forall f i s input,
  Safe (InputName input) (GenSizedSuchThat_InputName_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.

(* Case fields and a lambda in that field's scope shadow the captured input. *)
Inductive CaseShadowed : nat -> nat -> Prop :=
| case_shadowed : forall n,
    (let saved := n in
     match Some 1 with
     | Some n => List.map (fun n : nat => saved) [n]
     | None => []
     end) = [1] -> CaseShadowed n 0.
QuickChick Derive Explain Generator for (fun out => CaseShadowed input out).
Print GenSizedSuchThat_CaseShadowed_IO_raw.
Theorem case_shadowed_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_CaseShadowed_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem case_shadowed_raw_safe : forall f i s input,
  Safe (CaseShadowed input) (GenSizedSuchThat_CaseShadowed_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.
Theorem case_shadowed_public_safe : forall input s,
  Safe (CaseShadowed input)
    (@arbitrarySizeST nat (CaseShadowed input) (GenSizedSuchThatCaseShadowed input) s).
Proof. intros. apply case_shadowed_raw_safe. Qed.

(* Zeta exposes two equally named constructor telescope products. *)
Inductive ProductShadowed : nat -> nat -> Prop :=
| product_shadowed : forall n, let saved := n in
    forall n : nat, n = 0 -> saved = 1 -> ProductShadowed saved n.
QuickChick Derive Explain Generator for (fun out => ProductShadowed input out).
Print GenSizedSuchThat_ProductShadowed_IO_raw.
Theorem product_shadowed_raw_safe : forall f i s input,
  Safe (ProductShadowed input) (GenSizedSuchThat_ProductShadowed_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; econstructor; reflexivity.
Qed.
Theorem product_shadowed_public_safe : forall input s,
  Safe (ProductShadowed input)
    (@arbitrarySizeST nat (ProductShadowed input) (GenSizedSuchThatProductShadowed input) s).
Proof. intros. apply product_shadowed_raw_safe. Qed.

(* Products inside lambda domains have their own lexical scope, including
   proof-valued dependent domains. Anonymous lambdas still capture the input. *)
Inductive NestedProduct : nat -> nat -> Prop :=
| nested_product : forall n,
    (let saved := n in
     List.map (fun h : forall n : nat, n = n => saved)
              [fun n : nat => eq_refl n]) = [1] -> NestedProduct n 0.
QuickChick Derive Generator for (fun out => NestedProduct input out).
Theorem nested_product_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_NestedProduct_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem nested_product_raw_safe : forall f i s input,
  Safe (NestedProduct input) (GenSizedSuchThat_NestedProduct_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.
Inductive AnonymousLambda : nat -> nat -> Prop :=
| anonymous_lambda : forall n,
    (let saved := n in List.map (fun _ : nat => saved) [1]) = [1] ->
    AnonymousLambda n 0.
QuickChick Derive Generator for (fun out => AnonymousLambda input out).
Theorem anonymous_lambda_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_AnonymousLambda_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem anonymous_lambda_raw_safe : forall f i s input,
  Safe (AnonymousLambda input) (GenSizedSuchThat_AnonymousLambda_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.

(* Expanding a case branch must retain the field's real type for projections. *)
Set Primitive Projections.
Record ScopeBox (A : Type) := { scope_value : A }.
Arguments scope_value {A} _.
Inductive CaseProjection : nat -> nat -> Prop :=
| case_projection : forall n,
    (let saved := n in
     match Some {| scope_value := 1 |} with
     | Some n => List.map (fun n : nat => saved) [scope_value n]
     | None => []
     end) = [1] -> CaseProjection n 0.
QuickChick Derive Generator for (fun out => CaseProjection input out).
Theorem case_projection_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_CaseProjection_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem case_projection_raw_safe : forall f i s input,
  Safe (CaseProjection input) (GenSizedSuchThat_CaseProjection_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.
Print Assumptions nested_product_raw_agrees.
Print Assumptions nested_product_raw_safe.
Print Assumptions anonymous_lambda_raw_agrees.
Print Assumptions anonymous_lambda_raw_safe.
Print Assumptions case_projection_raw_agrees.
Print Assumptions case_projection_raw_safe.

(* A case may itself return a lambda. Only constructor fields belong in its
   pattern; the returned lambda retains a separate lexical binding. *)
Inductive CaseFunction : nat -> nat -> Prop :=
| case_function : forall n,
    (let saved := n in
     List.map (match Some 1 with
               | Some n => fun n : nat => saved
               | None => fun _ : nat => 0
               end) [1]) = [1] -> CaseFunction n 0.
QuickChick Derive Generator for (fun out => CaseFunction input out).
Theorem case_function_raw_agrees : forall f i s input a seed,
  run (GenSizedSuchThat_CaseFunction_IO_raw f i s input) a seed =
  run (GenSizedSuchThat_Shadowed_IO_raw f i s input) a seed.
Proof. intros f i s input a seed. destruct f; reflexivity. Qed.
Theorem case_function_raw_safe : forall f i s input,
  Safe (CaseFunction input) (GenSizedSuchThat_CaseFunction_IO_raw f i s input).
Proof.
  intros f i s input a out [seed H].
  destruct f; destruct input as [|[|input]]; cbn in H; try discriminate;
    inversion H; subst; constructor; reflexivity.
Qed.

(* A rigid free Var is not a flexible constructor Rel. This remains an
   unsupported parser boundary and must leave no public instance behind. *)
Section NamedContextBoundary.
Variable captured : nat.
Inductive NamedContext : nat -> Prop :=
| named_context : List.map (fun captured : nat => captured) [captured] = [1] ->
    NamedContext 0.
Fail QuickChick Derive Generator for (fun out => NamedContext out).
Fail Check GenSizedSuchThatNamedContext.
End NamedContextBoundary.
Print Assumptions case_function_raw_agrees.
Print Assumptions case_function_raw_safe.

Print Assumptions no_shadowed_zero.
Print Assumptions raw_rejects_zero.
Print Assumptions raw_accepts_one.
Print Assumptions shadowed_raw_safe.
Print Assumptions shadowed_public_safe.
Print Assumptions public_rejects_zero.
Print Assumptions alpha_equivalent_relations.
Print Assumptions alpha_equivalent_raw.
Print Assumptions renamed_raw_safe.
Print Assumptions renamed_public_safe.
Print Assumptions input_name_raw_agrees.
Print Assumptions input_name_raw_safe.
Print Assumptions case_shadowed_raw_agrees.
Print Assumptions case_shadowed_raw_safe.
Print Assumptions case_shadowed_public_safe.
Print Assumptions product_shadowed_raw_safe.
Print Assumptions product_shadowed_public_safe.
