From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.

Inductive Transport (A : Type) (x : A) (P : A -> Type) (v : P x) (h : x = x) : P x -> Prop :=
| transport_intro : Transport A x P v h
    (match h return P x with eq_refl => v end).
QuickChick Derive Explain Generator for (fun out => Transport A b c d e out).

Definition actual (A : Type) (x : A) (P : A -> Type) (v : P x) (h : x = x) :
  GenSizedSuchThat (P x) (Transport A x P v h) :=
  @GenSizedSuchThatTransport A x P v h.

Lemma constant_case : forall (A : Type) (x : A) (P : A -> Type) (v : P x)
  (y : A) (h : x = y), (match h return P x with eq_refl => v end) = v.
Proof. intros A x P v y h. destruct h. reflexivity. Qed.
Lemma relation_iff : forall (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) out, Transport A x P v h out <-> out = v.
Proof.
  intros A x P v h out; split; intro H.
  - destruct H. apply constant_case.
  - subst out. pose proof (transport_intro A x P v h) as K.
    rewrite constant_case in K. exact K.
Qed.

Lemma raw_preserves_source_by_conversion : forall f i s (A : Type) (x : A)
  (P : A -> Type) (v : P x) (h : x = x) a seed,
  run (GenSizedSuchThat_Transport_IIIIIO_raw f i s A x P v h) a seed =
    Some (match h return P x with eq_refl => v end).
Proof. intros [|f] i s A x P v h a seed; reflexivity. Qed.
Lemma exact_raw : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a seed,
  run (GenSizedSuchThat_Transport_IIIIIO_raw f i s A x P v h) a seed = Some v.
Proof. intros. rewrite raw_preserves_source_by_conversion, constant_case. reflexivity. Qed.
Lemma exact_public : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a seed,
  run (@arbitrarySizeST _ _ (actual A x P v h) s) a seed = Some v.
Proof. intros. apply exact_raw. Qed.
Lemma raw_support : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a,
  Support (GenSizedSuchThat_Transport_IIIIIO_raw f i s A x P v h) a (Some v).
Proof. intros. exists newRandomSeed. apply exact_raw. Qed.
Lemma public_support : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a,
  Support (@arbitrarySizeST _ _ (actual A x P v h) s) a (Some v).
Proof. intros. apply raw_support. Qed.
Theorem raw_safe : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (Transport A x P v h) (GenSizedSuchThat_Transport_IIIIIO_raw f i s A x P v h).
Proof.
  intros f i s A x P v h a out [seed H]. rewrite exact_raw in H.
  injection H as E. subst out. apply (proj2 (relation_iff A x P v h v)). reflexivity.
Qed.
Theorem public_safe : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (Transport A x P v h) (@arbitrarySizeST _ _ (actual A x P v h) s).
Proof. intros. apply raw_safe. Qed.
(* The old endpoint-dependent computation is still distinct by conversion;
   repairing the executable term has not assumed proof uniqueness. *)
Fail Definition old_transport_by_conversion (A : Type) (x : A)
  (P : A -> Type) (v : P x) (h : x = x) a seed :
  run (GenSizedSuchThat_Transport_IIIIIO_raw 0 0 0 A x P v h) a seed =
    Some (eq_rect x P v x h) := eq_refl.

Definition constant_payload (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) : P x :=
  match h return P x with eq_refl => v end.
Inductive Wrapped (A : Type) (x : A) (P : A -> Type) (v : P x) (h : x = x) : P x -> Prop :=
| wrapped : Wrapped A x P v h (constant_payload A x P v h).
QuickChick Derive Explain Generator for (fun out => Wrapped A b c d e out).
Definition wrapped_actual (A : Type) (x : A) (P : A -> Type) (v : P x) (h : x = x) :
  GenSizedSuchThat (P x) (Wrapped A x P v h) :=
  @GenSizedSuchThatWrapped A x P v h.
Theorem equivalent_wrapper : forall (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) out,
  Transport A x P v h out <-> Wrapped A x P v h out.
Proof.
  intros A x P v h out. split; intro H; destruct H; constructor.
Qed.
Lemma wrapped_raw_execution : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a seed,
  run (GenSizedSuchThat_Wrapped_IIIIIO_raw f i s A x P v h) a seed = Some v.
Proof. intros [|f] i s A x P v h a seed; cbn. all: unfold constant_payload; rewrite constant_case; reflexivity. Qed.
Theorem wrapped_raw_safe : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (Wrapped A x P v h) (GenSizedSuchThat_Wrapped_IIIIIO_raw f i s A x P v h).
Proof.
  intros f i s A x P v h a out [seed H]. rewrite wrapped_raw_execution in H.
  injection H as E. subst out. pose proof (wrapped A x P v h) as K.
  unfold constant_payload in K. rewrite constant_case in K. exact K.
Qed.
Theorem wrapped_public_safe : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (Wrapped A x P v h) (@arbitrarySizeST _ _ (wrapped_actual A x P v h) s).
Proof. intros. apply wrapped_raw_safe. Qed.
Theorem wrapped_generator_safe_for_original : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (Transport A x P v h) (@arbitrarySizeST _ _ (wrapped_actual A x P v h) s).
Proof.
  intros s A x P v h a out H.
  apply (proj2 (equivalent_wrapper A x P v h out)).
  exact (wrapped_public_safe s A x P v h a out H).
Qed.

Print Assumptions constant_case.
Print Assumptions relation_iff.
Print Assumptions raw_preserves_source_by_conversion.
Print Assumptions exact_raw.
Print Assumptions exact_public.
Print Assumptions raw_support.
Print Assumptions public_support.
Print Assumptions raw_safe.
Print Assumptions public_safe.
Print Assumptions equivalent_wrapper.
Print Assumptions wrapped_raw_execution.
Print Assumptions wrapped_raw_safe.
Print Assumptions wrapped_public_safe.
Print Assumptions wrapped_generator_safe_for_original.
Set Printing All.
Print GenSizedSuchThat_Transport_IIIIIO_raw.
Print actual.

From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.
Inductive PremiseTransport (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) : P x -> Prop :=
| premise_transport : forall out,
    out = (match h return P x with eq_refl => v end) ->
    PremiseTransport A x P v h out.
QuickChick Derive Explain Generator for (fun out => PremiseTransport A b c d e out).
Definition actual_premise (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) : GenSizedSuchThat (P x) (PremiseTransport A x P v h) :=
  @GenSizedSuchThatPremiseTransport A x P v h.
Lemma premise_relation_iff : forall (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) out, PremiseTransport A x P v h out <-> out = v.
Proof.
  intros A x P v h out. split; intro H.
  - destruct H as [out H]. rewrite constant_case in H. exact H.
  - constructor. rewrite constant_case. exact H.
Qed.
Lemma premise_preserves_source_by_conversion : forall f i s (A : Type) (x : A)
  (P : A -> Type) (v : P x) (h : x = x) a seed,
  run (GenSizedSuchThat_PremiseTransport_IIIIIO_raw f i s A x P v h) a seed =
    Some (match h return P x with eq_refl => v end).
Proof. intros [|f] i s A x P v h a seed; reflexivity. Qed.
Lemma premise_exact_raw : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a seed,
  run (GenSizedSuchThat_PremiseTransport_IIIIIO_raw f i s A x P v h) a seed = Some v.
Proof. intros. rewrite premise_preserves_source_by_conversion, constant_case. reflexivity. Qed.
Theorem premise_raw_safe : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (PremiseTransport A x P v h)
    (GenSizedSuchThat_PremiseTransport_IIIIIO_raw f i s A x P v h).
Proof.
  intros f i s A x P v h a out [seed H]. rewrite premise_exact_raw in H.
  injection H as E. subst out. constructor. rewrite constant_case. reflexivity.
Qed.
Theorem premise_public_safe : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x),
  Safe (PremiseTransport A x P v h)
    (@arbitrarySizeST _ _ (actual_premise A x P v h) s).
Proof. intros. apply premise_raw_safe. Qed.
Theorem premise_public_support : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) a,
  Support (@arbitrarySizeST _ _ (actual_premise A x P v h) s) a (Some v).
Proof. intros. exists newRandomSeed. apply premise_exact_raw. Qed.
Theorem premise_equivalent_to_original : forall (A : Type) (x : A)
  (P : A -> Type) (v : P x) (h : x = x) out,
  PremiseTransport A x P v h out <-> Transport A x P v h out.
Proof. intros. rewrite premise_relation_iff, relation_iff. reflexivity. Qed.
Print Assumptions premise_relation_iff.
Print Assumptions premise_preserves_source_by_conversion.
Print Assumptions premise_exact_raw.
Print Assumptions premise_raw_safe.
Print Assumptions premise_public_safe.
Print Assumptions premise_public_support.
Print Assumptions premise_equivalent_to_original.
Set Printing All.
Print GenSizedSuchThat_PremiseTransport_IIIIIO_raw.
Print actual_premise.
