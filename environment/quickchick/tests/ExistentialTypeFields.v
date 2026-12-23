From QuickChick Require Import QuickChick.

(* Existential sort fields bind once. Repeating them in constructor input
   patterns requires type equality evidence, which this mode cannot supply. *)
Inductive PackedType : Type := pack_type : Type -> PackedType.
Inductive SamePackedType : PackedType -> PackedType -> nat -> Prop :=
| same_packed_type : forall T, SamePackedType (pack_type T) (pack_type T) 0.
Fail QuickChick Derive Generator for (fun out => SamePackedType first second out).
Fail QuickChick Derive Generator for (fun out => SamePackedType second first out).

Definition unpack_type (p : PackedType) : Type :=
  match p with pack_type T => T end.
Lemma required_type_equality : forall p q out,
  SamePackedType p q out -> unpack_type p = unpack_type q.
Proof. intros p q out H; destruct H; reflexivity. Qed.
Lemma no_witness : forall out,
  ~ SamePackedType (pack_type unit) (pack_type Empty_set) out.
Proof.
  intros out H. pose proof (required_type_equality _ _ _ H) as E.
  exact (match @eq_rect Type unit (fun T => T) tt Empty_set E with end).
Qed.

Inductive ThreePackedTypes : PackedType -> PackedType -> PackedType -> nat -> Prop :=
| three_packed_types : forall T,
    ThreePackedTypes (pack_type T) (pack_type T) (pack_type T) 0.
Fail QuickChick Derive Generator for
  (fun out => ThreePackedTypes first second third out).
Inductive WrappedType : Type := wrap_type : PackedType -> WrappedType.
Inductive SameNestedTypes : WrappedType -> WrappedType -> nat -> Prop :=
| same_nested_types : forall T,
    SameNestedTypes (wrap_type (pack_type T)) (wrap_type (pack_type T)) 0.
Fail QuickChick Derive Generator for (fun out => SameNestedTypes first second out).
Inductive PairTypes : Type := pair_types : Type -> Type -> PairTypes.
Inductive SamePairTypes : PairTypes -> nat -> Prop :=
| same_pair_types : forall T, SamePairTypes (pair_types T T) 0.
Fail QuickChick Derive Generator for (fun out => SamePairTypes input out).
Inductive PackedAt : Type -> PackedType -> nat -> Prop :=
| packed_at : forall T, PackedAt T (pack_type T) 0.
Fail QuickChick Derive Generator for (fun out => PackedAt T input out).

Inductive PackedSet : Type := pack_set : Set -> PackedSet.
Inductive SamePackedSets : PackedSet -> PackedSet -> nat -> Prop :=
| same_packed_sets : forall T, SamePackedSets (pack_set T) (pack_set T) 0.
Fail QuickChick Derive Generator for (fun out => SamePackedSets first second out).
Inductive PackedProp : Type := pack_prop : Prop -> PackedProp.
Inductive SamePackedProps : PackedProp -> PackedProp -> nat -> Prop :=
| same_packed_props : forall P, SamePackedProps (pack_prop P) (pack_prop P) 0.
Fail QuickChick Derive Generator for (fun out => SamePackedProps first second out).

(* Indexed fields nested below an unindexed root cannot restore the lost
   identity of two independently bound existential types. *)
Inductive Witness : Type -> Type := witness : forall T, Witness T.
Inductive HiddenWitness : Type := hidden_witness : forall T, Witness T -> HiddenWitness.
Inductive SameHiddenTypes : HiddenWitness -> HiddenWitness -> nat -> Prop :=
| same_hidden_types : forall T,
    SameHiddenTypes (hidden_witness T (witness T))
      (hidden_witness T (witness T)) 0.
Fail QuickChick Derive Generator for (fun out => SameHiddenTypes first second out).

(* Independent existential types remain executable at every size/seed. *)
Inductive IndependentPackedTypes : PackedType -> PackedType -> nat -> Prop :=
| independent_packed_types : forall T U,
    IndependentPackedTypes (pack_type T) (pack_type U) 0.
QuickChick Derive Generator for (fun out => IndependentPackedTypes first second out).
Lemma independent_raw_accepts : forall f i s p q a seed,
  run (GenSizedSuchThat_IndependentPackedTypes_IIO_raw f i s p q) a seed = Some 0.
Proof. intros f i s [T] [U] a seed; destruct f; reflexivity. Qed.
Theorem independent_raw_safe : forall f i s p q,
  Safe (fun out => IndependentPackedTypes p q out)
    (GenSizedSuchThat_IndependentPackedTypes_IIO_raw f i s p q).
Proof.
  intros f i s [T] [U] a out [seed H]. rewrite independent_raw_accepts in H.
  inversion H; subst. constructor.
Qed.
Theorem independent_public_safe : forall s p q,
  Safe (fun out => IndependentPackedTypes p q out)
    (@arbitrarySizeST nat (fun out => IndependentPackedTypes p q out)
      (@GenSizedSuchThatIndependentPackedTypes p q) s).
Proof. intros. apply independent_raw_safe. Qed.

(* One captured type can also be used to construct an ordinary output. *)
Inductive PackedEcho : PackedType -> PackedType -> Prop :=
| packed_echo : forall T, PackedEcho (pack_type T) (pack_type T).
QuickChick Derive Generator for (fun out => PackedEcho input out).
Lemma echo_raw_accepts : forall f i s p a seed,
  run (GenSizedSuchThat_PackedEcho_IO_raw f i s p) a seed = Some p.
Proof. intros f i s [T] a seed; destruct f; reflexivity. Qed.
Theorem echo_raw_safe : forall f i s p,
  Safe (PackedEcho p) (GenSizedSuchThat_PackedEcho_IO_raw f i s p).
Proof.
  intros f i s [T] a out [seed H]. rewrite echo_raw_accepts in H.
  inversion H; subst. constructor.
Qed.
Theorem echo_public_safe : forall s p,
  Safe (PackedEcho p) (@arbitrarySizeST PackedType (PackedEcho p)
    (@GenSizedSuchThatPackedEcho p) s).
Proof. intros. apply echo_raw_safe. Qed.

Print Assumptions required_type_equality.
Print Assumptions no_witness.
Print Assumptions independent_raw_accepts.
Print Assumptions independent_raw_safe.
Print Assumptions independent_public_safe.
Print Assumptions echo_raw_accepts.
Print Assumptions echo_raw_safe.
Print Assumptions echo_public_safe.
