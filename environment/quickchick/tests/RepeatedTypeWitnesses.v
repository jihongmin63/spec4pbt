From QuickChick Require Import QuickChick.

(* Both witnesses are inhabited at every type; matching them does not prove
   that two different rigid input types are equal. *)
Inductive TypeWitness : Type -> Type :=
| type_witness : forall T, TypeWitness T.
Inductive SameWitnessType : forall A B : Type,
    TypeWitness A -> TypeWitness B -> nat -> Prop :=
| same_witness_type : forall T,
    SameWitnessType T T (type_witness T) (type_witness T) 0.
Fail QuickChick Derive Generator for
  (fun out => SameWitnessType A B input_first input_second out).

Lemma required_type_equality : forall A B x y out,
  SameWitnessType A B x y out -> A = B.
Proof. intros A B x y out H; destruct H; reflexivity. Qed.
Lemma no_witness : forall out,
  ~ SameWitnessType unit Empty_set
      (type_witness unit) (type_witness Empty_set) out.
Proof.
  intros out H. pose proof (required_type_equality _ _ _ _ _ H) as E.
  exact (match @eq_rect Type unit (fun T => T) tt Empty_set E with end).
Qed.

(* Permuting input roles or adding a third witness must not hide the same
   unsupported equality between rigid type indices. *)
Inductive ReversedWitnessTypes : forall A B : Type,
    TypeWitness B -> TypeWitness A -> nat -> Prop :=
| reversed_witness_types : forall T,
    ReversedWitnessTypes T T (type_witness T) (type_witness T) 0.
Fail QuickChick Derive Generator for
  (fun out => ReversedWitnessTypes A B input_second input_first out).
Inductive TripleWitnessTypes : forall A B C : Type,
    TypeWitness A -> TypeWitness B -> TypeWitness C -> nat -> Prop :=
| triple_witness_types : forall T,
    TripleWitnessTypes T T T (type_witness T) (type_witness T) (type_witness T) 0.
Fail QuickChick Derive Generator for
  (fun out => TripleWitnessTypes A B C input_first input_second input_third out).
Inductive SetWitness : Set -> Type := set_witness : forall T, SetWitness T.
Inductive SameSetWitnessTypes : forall A B : Set,
    SetWitness A -> SetWitness B -> nat -> Prop :=
| same_set_witness_types : forall T,
    SameSetWitnessTypes T T (set_witness T) (set_witness T) 0.
Fail QuickChick Derive Generator for
  (fun out => SameSetWitnessTypes A B input_first input_second out).

(* This similar relation genuinely allows independent types. *)
Inductive IndependentWitnessTypes : forall A B : Type,
    TypeWitness A -> TypeWitness B -> nat -> Prop :=
| independent_witness_types : forall A B,
    IndependentWitnessTypes A B (type_witness A) (type_witness B) 0.
QuickChick Derive Generator for
  (fun out => IndependentWitnessTypes A B input_first input_second out).
Lemma independent_always_accepts : forall f i s A B a seed,
  run (GenSizedSuchThat_IndependentWitnessTypes_IIIIO_raw f i s A B
    (type_witness A) (type_witness B)) a seed = Some 0.
Proof. intros f i s A B a seed; destruct f; reflexivity. Qed.
Theorem independent_raw_safe : forall f i s A B,
  Safe (fun out => IndependentWitnessTypes A B
      (type_witness A) (type_witness B) out)
    (GenSizedSuchThat_IndependentWitnessTypes_IIIIO_raw f i s A B
      (type_witness A) (type_witness B)).
Proof.
  intros f i s A B a out [seed H]. rewrite independent_always_accepts in H.
  inversion H; subst. constructor.
Qed.
Theorem independent_public_safe : forall s A B,
  Safe (fun out => IndependentWitnessTypes A B
      (type_witness A) (type_witness B) out)
    (@arbitrarySizeST nat
      (fun out => IndependentWitnessTypes A B
        (type_witness A) (type_witness B) out)
      (@GenSizedSuchThatIndependentWitnessTypes A B
        (type_witness A) (type_witness B)) s).
Proof. intros. apply independent_raw_safe. Qed.

(* Without witnesses the existing rigid-type boundary correctly rejects it. *)
Inductive SameTypeOnly : Type -> Type -> nat -> Prop :=
| same_type_only : forall T, SameTypeOnly T T 0.
Fail QuickChick Derive Generator for (fun out => SameTypeOnly A B out).


Inductive SameTypedWitnesses : forall T : Type,
    TypeWitness T -> TypeWitness T -> nat -> Prop :=
| same_typed_witnesses : forall T,
    SameTypedWitnesses T (type_witness T) (type_witness T) 0.
QuickChick Derive Generator for
  (fun out => SameTypedWitnesses T input_first input_second out).
Lemma same_typed_always_accepts : forall f i s T a seed,
  run (GenSizedSuchThat_SameTypedWitnesses_IIIO_raw f i s T
    (type_witness T) (type_witness T)) a seed = Some 0.
Proof. intros f i s T a seed; destruct f; reflexivity. Qed.
Theorem same_typed_raw_safe : forall f i s T,
  Safe (fun out => SameTypedWitnesses T (type_witness T) (type_witness T) out)
    (GenSizedSuchThat_SameTypedWitnesses_IIIO_raw f i s T
      (type_witness T) (type_witness T)).
Proof.
  intros f i s T a out [seed H]. rewrite same_typed_always_accepts in H.
  inversion H; subst. constructor.
Qed.
Theorem same_typed_public_safe : forall s T,
  Safe (fun out => SameTypedWitnesses T (type_witness T) (type_witness T) out)
    (@arbitrarySizeST nat
      (fun out => SameTypedWitnesses T (type_witness T) (type_witness T) out)
      (@GenSizedSuchThatSameTypedWitnesses T (type_witness T) (type_witness T)) s).
Proof. intros. apply same_typed_raw_safe. Qed.

Inductive EqualityWitness : Type -> Type -> Type :=
| equality_witness : forall T, EqualityWitness T T.
Inductive RefinedWitnessTypes : forall A B : Type,
    EqualityWitness A B -> nat -> Prop :=
| refined_witness_types : forall T,
    RefinedWitnessTypes T T (equality_witness T) 0.
QuickChick Derive Generator for
  (fun out => RefinedWitnessTypes A B input out).
Lemma refined_always_accepts : forall f i s T a seed,
  run (GenSizedSuchThat_RefinedWitnessTypes_IIIO_raw f i s T T
    (equality_witness T)) a seed = Some 0.
Proof. intros f i s T a seed; destruct f; reflexivity. Qed.
Theorem refined_raw_safe : forall f i s T,
  Safe (fun out => RefinedWitnessTypes T T (equality_witness T) out)
    (GenSizedSuchThat_RefinedWitnessTypes_IIIO_raw f i s T T (equality_witness T)).
Proof.
  intros f i s T a out [seed H]. rewrite refined_always_accepts in H.
  inversion H; subst. constructor.
Qed.
Theorem refined_public_safe : forall s T,
  Safe (fun out => RefinedWitnessTypes T T (equality_witness T) out)
    (@arbitrarySizeST nat
      (fun out => RefinedWitnessTypes T T (equality_witness T) out)
      (@GenSizedSuchThatRefinedWitnessTypes T T (equality_witness T)) s).
Proof. intros. apply refined_raw_safe. Qed.
Print Assumptions independent_always_accepts.
Print Assumptions independent_raw_safe.
Print Assumptions independent_public_safe.
Print Assumptions same_typed_always_accepts.
Print Assumptions same_typed_raw_safe.
Print Assumptions same_typed_public_safe.
Print Assumptions refined_always_accepts.
Print Assumptions refined_raw_safe.
Print Assumptions refined_public_safe.

Print Assumptions required_type_equality.
Print Assumptions no_witness.
