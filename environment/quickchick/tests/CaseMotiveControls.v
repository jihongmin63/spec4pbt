From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.

(* A genuinely dependent return clause must still compute transport. *)
Inductive IndexedTransport (A : Type) (x y : A) (P : A -> Type)
  (v : P x) (h : x = y) : P y -> Prop :=
| indexed_intro : IndexedTransport A x y P v h
    (match h in _ = endpoint return P endpoint with eq_refl => v end).
QuickChick Derive Explain Generator for (fun out => IndexedTransport A b c d e f out).
Definition indexed_actual (A : Type) (x y : A) (P : A -> Type)
  (v : P x) (h : x = y) : GenSizedSuchThat (P y) (IndexedTransport A x y P v h) :=
  @GenSizedSuchThatIndexedTransport A x y P v h.
Lemma indexed_raw_conversion : forall f i s (A : Type) (x y : A) (P : A -> Type)
  (v : P x) (h : x = y) a seed,
  run (GenSizedSuchThat_IndexedTransport_IIIIIIO_raw f i s A x y P v h) a seed =
    Some (eq_rect x P v y h).
Proof. intros [|f] i s A x y P v h a seed; reflexivity. Qed.
Theorem indexed_raw_safe : forall f i s (A : Type) (x y : A) (P : A -> Type)
  (v : P x) (h : x = y),
  Safe (IndexedTransport A x y P v h)
    (GenSizedSuchThat_IndexedTransport_IIIIIIO_raw f i s A x y P v h).
Proof.
  intros f i s A x y P v h a out [seed H]. rewrite indexed_raw_conversion in H.
  injection H as E. subst out. constructor.
Qed.
Theorem indexed_public_safe : forall s (A : Type) (x y : A) (P : A -> Type)
  (v : P x) (h : x = y),
  Safe (IndexedTransport A x y P v h)
    (@arbitrarySizeST _ _ (indexed_actual A x y P v h) s).
Proof. intros. apply indexed_raw_safe. Qed.

(* Higher universe result with nested Cases. *)
Section High.
Universes low high.
Constraint low < high.
Inductive NestedMotive (A : Type@{low}) (x : A) (P : A -> Type@{high})
  (v : P x) (h : x = x) (flag : bool) : P x -> Prop :=
| nested_intro : NestedMotive A x P v h flag
    (match flag return P x with
      | true => match h return P x with eq_refl => v end
      | false => v
      end).
End High.
QuickChick Derive Explain Generator for (fun out => NestedMotive A b c d e f out).
Lemma nested_raw_conversion : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag a seed,
  run (GenSizedSuchThat_NestedMotive_IIIIIIO_raw f i s A x P v h flag) a seed =
  Some (match flag return P x with
    | true => match h return P x with eq_refl => v end
    | false => v end).
Proof. intros [|f] i s A x P v h flag a seed; reflexivity. Qed.
Lemma nested_constant_case : forall (A : Type) (x : A) (P : A -> Type) (v : P x)
  (y : A) (h : x = y), (match h return P x with eq_refl => v end) = v.
Proof. intros A x P v y h. destruct h. reflexivity. Qed.
Lemma nested_value : forall (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag,
  (match flag return P x with
    | true => match h return P x with eq_refl => v end
    | false => v end) = v.
Proof. intros A x P v h []; [apply nested_constant_case|reflexivity]. Qed.
Theorem nested_raw_safe : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag,
  Safe (NestedMotive A x P v h flag)
    (GenSizedSuchThat_NestedMotive_IIIIIIO_raw f i s A x P v h flag).
Proof.
  intros f i s A x P v h flag a out [seed H]. rewrite nested_raw_conversion in H.
  injection H as E. subst out. constructor.
Qed.
Theorem nested_public_safe : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag,
  Safe (NestedMotive A x P v h flag)
    (@arbitrarySizeST _ _ (@GenSizedSuchThatNestedMotive A x P v h flag) s).
Proof. intros. apply nested_raw_safe. Qed.
Print Assumptions indexed_raw_conversion.
Print Assumptions indexed_raw_safe.
Print Assumptions indexed_public_safe.
Print Assumptions nested_raw_conversion.
Print Assumptions nested_constant_case.
Print Assumptions nested_value.
Print Assumptions nested_raw_safe.
Print Assumptions nested_public_safe.

(* The return type can also depend on the scrutinee proof itself. *)
Inductive SelfTransport (A : Type) (x y : A)
  (Q : forall endpoint, x = endpoint -> Type)
  (v : Q x (eq_refl x)) (h : x = y) : Q y h -> Prop :=
| self_intro : SelfTransport A x y Q v h
    (match h as proof in _ = endpoint return Q endpoint proof with
     | eq_refl => v end).
QuickChick Derive Explain Generator for (fun out => SelfTransport A b c d e f out).
Lemma self_raw_conversion : forall f i s (A : Type) (x y : A)
  (Q : forall endpoint, x = endpoint -> Type)
  (v : Q x (eq_refl x)) (h : x = y) a seed,
  run (GenSizedSuchThat_SelfTransport_IIIIIIO_raw f i s A x y Q v h) a seed =
    Some (match h as proof in _ = endpoint return Q endpoint proof with
          | eq_refl => v end).
Proof. intros [|f] i s A x y Q v h a seed; reflexivity. Qed.
Theorem self_raw_safe : forall f i s (A : Type) (x y : A)
  (Q : forall endpoint, x = endpoint -> Type)
  (v : Q x (eq_refl x)) (h : x = y),
  Safe (SelfTransport A x y Q v h)
    (GenSizedSuchThat_SelfTransport_IIIIIIO_raw f i s A x y Q v h).
Proof.
  intros f i s A x y Q v h a out [seed H]. rewrite self_raw_conversion in H.
  injection H as E. subst out. constructor.
Qed.
Theorem self_public_safe : forall s (A : Type) (x y : A)
  (Q : forall endpoint, x = endpoint -> Type)
  (v : Q x (eq_refl x)) (h : x = y),
  Safe (SelfTransport A x y Q v h)
    (@arbitrarySizeST _ _ (@GenSizedSuchThatSelfTransport A x y Q v h) s).
Proof. intros. apply self_raw_safe. Qed.

(* Beta/zeta reduction in an explicit equality premise keeps nested motives. *)
Inductive BetaNested (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) (flag : bool) : P x -> Prop :=
| beta_intro : forall out,
  out = ((fun k : x = x => let payload := v in
    match flag return P x with
    | true => match k return P x with eq_refl => payload end
    | false => payload end) h) -> BetaNested A x P v h flag out.
QuickChick Derive Explain Generator for (fun out => BetaNested A b c d e f out).
Lemma beta_raw_conversion : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag a seed,
  run (GenSizedSuchThat_BetaNested_IIIIIIO_raw f i s A x P v h flag) a seed =
    Some (match flag return P x with
          | true => match h return P x with eq_refl => v end
          | false => v end).
Proof. intros [|f] i s A x P v h flag a seed; reflexivity. Qed.
Theorem beta_raw_safe : forall f i s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag,
  Safe (BetaNested A x P v h flag)
    (GenSizedSuchThat_BetaNested_IIIIIIO_raw f i s A x P v h flag).
Proof.
  intros f i s A x P v h flag a out [seed H]. rewrite beta_raw_conversion in H.
  injection H as E. subst out. constructor. reflexivity.
Qed.
Theorem beta_public_safe : forall s (A : Type) (x : A) (P : A -> Type)
  (v : P x) (h : x = x) flag,
  Safe (BetaNested A x P v h flag)
    (@arbitrarySizeST _ _ (@GenSizedSuchThatBetaNested A x P v h flag) s).
Proof. intros. apply beta_raw_safe. Qed.
Print Assumptions self_raw_conversion.
Print Assumptions self_raw_safe.
Print Assumptions self_public_safe.
Print Assumptions beta_raw_conversion.
Print Assumptions beta_raw_safe.
Print Assumptions beta_public_safe.
