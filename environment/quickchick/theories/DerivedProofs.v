(* Executable generation and propositional certificates have separate APIs. *)
From Coq Require Import Arith Lia List ZArith NArith.
Import ListNotations.
From QuickChick Require Import Generators RandomQC Sets Decidability Classes Instances DependentClasses.
From QuickChick Require Import CheckerProofs Enumerators LazyList.
Import Generators.
Set Universe Polymorphism.

Definition Support {A : Type} (g : G A) (size : nat) (x : A) : Prop :=
  exists seed, run g size seed = x.
Definition Safe {A : Type} (P : A -> Prop) (g : G (option A)) : Prop :=
  forall size x, Support g size (Some x) -> P x.
Definition Monotone {A : Type} (g : nat -> G (option A)) : Prop :=
  forall s s' a a' x, s <= s' -> a <= a' ->
    Support (g s) a (Some x) -> Support (g s') a' (Some x).
Definition Eventually {A : Type} (g : nat -> G (option A)) (x : A) : Prop :=
  exists bound, forall s a, bound <= s -> bound <= a -> Support (g s) a (Some x).

Definition chooseNat (lo hi : nat) : G nat :=
  MkGen (fun _ r => fst (randomRNat (lo, hi) r)).
Definition backtrack_pair {A : Type} (wL wR : nat)
    (gL gR : unit -> G (option A)) : G (option A) :=
  MkGen (fun n r =>
    match wL, wR with
    | 0, 0 => None
    | 0, S _ => run (gR tt) n r
    | S _, 0 => run (gL tt) n r
    | S l, S rr =>
        let '(r1, r2) := randomSplit r in
        let k := fst (randomRNat (0, l + S rr) r1) in
        let '(r3, r4) := randomSplit r2 in
        if Nat.leb (S k) (S l) then
          match run (gL tt) n r3 with
          | Some x => Some x | None => run (gR tt) n r4 end
        else
          match run (gR tt) n r3 with
          | Some x => Some x | None => run (gL tt) n r4 end
    end).

Lemma safe_ret {A} (P : A -> Prop) x : P x -> Safe P (returnGen (Some x)).
Proof. intros HP n y [r H]. inversion H; subst; assumption. Qed.
Lemma safe_fail {A} (P : A -> Prop) : Safe P (returnGen None).
Proof. intros n x [r H]. discriminate H. Qed.
Lemma safe_bindGen {A B} (P : B -> Prop) (g : G A) (k : A -> G (option B)) :
  (forall x, Safe P (k x)) -> Safe P (bindGen g k).
Proof.
  intros H n y [r Hr]. unfold bindGen, run in Hr.
  destruct (randomSplit r) as [r1 r2]. eapply H. exists r2. exact Hr.
Qed.
Lemma safe_bindGenOpt {A B} (P : B -> Prop) (Q : A -> Prop)
    (g : G (option A)) (k : A -> G (option B)) :
  Safe Q g -> (forall x, Q x -> Safe P (k x)) -> Safe P (bindGenOpt g k).
Proof.
  intros Hg Hk n y [r Hr]. destruct g as [sample].
  cbn [bindGenOpt bindGen run] in Hr.
  destruct (randomSplit r) as [r1 r2].
  destruct (sample n r1) as [x|] eqn:Hx; cbn in Hr; [|discriminate].
  eapply Hk; [eapply Hg; exists r1; exact Hx|exists r2; exact Hr].
Qed.
Lemma safe_thunkGen {A} (P : A -> Prop) (g : unit -> G (option A)) :
  Safe P (g tt) -> Safe P (thunkGen g).
Proof. intros H n x [r Hr]. apply (H n x). exists r. exact Hr. Qed.

Lemma backtrack_pair_support {A} (wL wR : nat) (gL gR : unit -> G (option A)) n x :
  Support (backtrack_pair wL wR gL gR) n (Some x) ->
  (wL > 0 /\ Support (gL tt) n (Some x)) \/
  (wR > 0 /\ Support (gR tt) n (Some x)).
Proof.
  intros [r H]. destruct wL as [|l], wR as [|rr]; simpl in H.
  - discriminate.
  - right. split; [lia|exists r; exact H].
  - left. split; [lia|exists r; exact H].
  - destruct (randomSplit r) as [r1 r2]. destruct (randomSplit r2) as [r3 r4].
    destruct (Nat.leb _ _).
    + destruct (run (gL tt) n r3) as [y|] eqn:Hy.
      * inversion H; subst. left. split; [lia|exists r3; exact Hy].
      * right. split; [lia|exists r4; exact H].
    + destruct (run (gR tt) n r3) as [y|] eqn:Hy.
      * inversion H; subst. right. split; [lia|exists r3; exact Hy].
      * left. split; [lia|exists r4; exact H].
Qed.
Lemma safe_backtrack_pair {A} (P : A -> Prop) wL wR (gL gR : unit -> G (option A)) :
  Safe P (gL tt) -> Safe P (gR tt) -> Safe P (backtrack_pair wL wR gL gR).
Proof.
  intros HL HR n x H. apply backtrack_pair_support in H.
  destruct H as [[_ H]|[_ H]]; [eapply HL|eapply HR]; exact H.
Qed.

Print Assumptions safe_bindGenOpt.
Print Assumptions safe_backtrack_pair.

Lemma support_ret {A} (x : A) n : Support (returnGen x) n x.
Proof. exists newRandomSeed. reflexivity. Qed.
Lemma support_bindGen {A B} (g : G A) (k : A -> G B) n x y :
  Support g n x -> Support (k x) n y -> Support (bindGen g k) n y.
Proof.
  intros [r1 H1] [r2 H2].
  destruct (randomSplitAssumption r1 r2) as [r Hr]. exists r.
  change ((let '(s1, s2) := randomSplit r in run (k (run g n s1)) n s2) = y).
  rewrite Hr, H1. exact H2.
Qed.
Lemma support_bindGenOpt {A B} (g : G (option A)) (k : A -> G (option B)) n x y :
  Support g n (Some x) -> Support (k x) n (Some y) ->
  Support (bindGenOpt g k) n (Some y).
Proof. intros H1 H2. unfold bindGenOpt. eapply support_bindGen; eassumption. Qed.
Lemma support_backtrack_pair_left {A} wL wR (gL gR : unit -> G (option A)) n x :
  wL > 0 -> Support (gL tt) n (Some x) ->
  Support (backtrack_pair wL wR gL gR) n (Some x).
Proof.
  intros Hpos [seed Hseed]. destruct wL as [|l]; [lia|]. destruct wR as [|rr].
  - exists seed. exact Hseed.
  - assert (Hbounds : 0 <= 0 <= l + S rr) by lia.
    destruct (proj1 (randomRNatCorrect 0 0 (l + S rr) (Nat.le_0_l _)) Hbounds) as [r1 H1].
    destruct (randomSplitAssumption seed newRandomSeed) as [r2 H2].
    destruct (randomSplitAssumption r1 r2) as [r H]. exists r.
    unfold backtrack_pair, run. rewrite H, H2, H1. cbn.
    change (match run (gL tt) n seed with Some y => Some y | None => run (gR tt) n newRandomSeed end = Some x).
    rewrite Hseed. reflexivity.
Qed.
Lemma support_backtrack_pair_right {A} wL wR (gL gR : unit -> G (option A)) n x :
  wR > 0 -> Support (gR tt) n (Some x) ->
  Support (backtrack_pair wL wR gL gR) n (Some x).
Proof.
  intros Hpos [seed Hseed]. destruct wR as [|rr]; [lia|]. destruct wL as [|l].
  - exists seed. exact Hseed.
  - assert (Hbounds : 0 <= S l <= l + S rr) by lia.
    destruct (proj1 (randomRNatCorrect (S l) 0 (l + S rr) (Nat.le_0_l _)) Hbounds) as [r1 H1].
    destruct (randomSplitAssumption seed newRandomSeed) as [r2 H2].
    destruct (randomSplitAssumption r1 r2) as [r H]. exists r.
    unfold backtrack_pair, run. rewrite H, H2, H1.
    assert (Hpick : Nat.leb (S (S l)) (S l) = false) by (apply Nat.leb_gt; lia).
    rewrite Hpick.
    change (match run (gR tt) n seed with Some y => Some y | None => run (gL tt) n newRandomSeed end = Some x).
    rewrite Hseed. reflexivity.
Qed.
Lemma mono_backtrack_pair {A} wL wR wL' wR'
    (gL gR gL' gR' : unit -> G (option A)) n n' :
  wL <= wL' -> wR <= wR' ->
  (forall x, Support (gL tt) n (Some x) -> Support (gL' tt) n' (Some x)) ->
  (forall x, Support (gR tt) n (Some x) -> Support (gR' tt) n' (Some x)) ->
  forall x, Support (backtrack_pair wL wR gL gR) n (Some x) ->
    Support (backtrack_pair wL' wR' gL' gR') n' (Some x).
Proof.
  intros HL HR ML MR x H. apply backtrack_pair_support in H.
  destruct H as [[Hp H]|[Hp H]].
  - apply support_backtrack_pair_left; [lia|apply ML; exact H].
  - apply support_backtrack_pair_right; [lia|apply MR; exact H].
Qed.
Print Assumptions support_ret.
Print Assumptions support_backtrack_pair_left.
Print Assumptions support_backtrack_pair_right.
Print Assumptions mono_backtrack_pair.

(* Constructor comparisons use the existing computational dictionaries.
   Re-enter the goal after each substitution so no stale field name survives. *)
Ltac qc_native_constructor_equality :=
  first [solve [right; discriminate] | idtac];
  try solve [left; reflexivity];
  let rec fields lterm rterm :=
    lazymatch lterm with
    | ?prefix_left ?field_left =>
      lazymatch rterm with
      | ?prefix_right ?field_right =>
        tryif constr_eq field_left field_right then fields prefix_left prefix_right
        else
          let decision := constr:(@QuickChick.Decidability.dec_eq _ _ field_left field_right) in
          let same := fresh "qc_same_field" in
          let different := fresh "qc_different_field" in
          destruct decision as [same | different];
          [ subst field_right; qc_native_constructor_equality
          | right; let contrary := fresh "qc_constructor_path" in
            intro contrary; apply different; now injection contrary ]
      end
    | _ => left; reflexivity
    end in
  lazymatch goal with
  | |- {?lhs = ?rhs} + {_} => fields lhs rhs
  end.


(* Level 1 contracts refer to the exact computational dictionaries. *)
Lemma safe_decOpt_pos {A} (Q : A -> Prop) (P : Prop)
    (d : DecOpt P) (H : @DecOptSoundPos P d) fuel
    (g : G (option A)) :
  (P -> Safe Q g) ->
  Safe Q (match @decOpt P d fuel with
    | Some true => g | _ => returnGen None end).
Proof.
  intro K. destruct (@decOpt P d fuel) as [[|]|] eqn:E;
    try apply safe_fail. apply K. exact (@sound P d H fuel E).
Qed.
Lemma safe_decOpt_neg {A} (Q : A -> Prop) (P : Prop)
    (d : DecOpt P) (H : @DecOptSoundNeg P d) fuel
    (g : G (option A)) :
  (~ P -> Safe Q g) ->
  Safe Q (match @decOpt P d fuel with
    | Some false => g | _ => returnGen None end).
Proof.
  intro K. destruct (@decOpt P d fuel) as [[|]|] eqn:E;
    try apply safe_fail. apply K. exact (@sound_neg P d H fuel E).
Qed.
Lemma safe_match_convoy {A B} (Q : B -> Prop) (expr : A)
    (k : A -> G (option B)) :
  (forall observed, expr = observed -> Safe Q (k observed)) -> Safe Q (k expr).
Proof. intro K. exact (K expr eq_refl). Qed.
Lemma safe_option_map {A B} (P : A -> Prop) (Q : B -> Prop)
    (g : G (option A)) (f : A -> B) :
  Safe P g -> (forall x, P x -> Q (f x)) ->
  Safe Q (bindGen g (fun o => returnGen (option_map f o))).
Proof.
  intros H F n y [seed E]. destruct g as [sample]. cbn [bindGen run] in E.
  destruct (randomSplit seed) as [first second].
  destruct (sample n first) as [x|] eqn:X; cbn in E; try discriminate.
  injection E as E. subst y. apply F. eapply H. exists first. exact X.
Qed.

(* Enumerators need both positive support and coverage of complete searches.
   An explicit None covers an unfinished search without claiming a witness. *)
Definition EnumSafe {A} (P : A -> Prop) (e : E (option A)) : Prop :=
  forall size x, LazyList.In_ll (Some x) (Enumerators.run e size) -> P x.
Definition EnumCover {A} (P : A -> Prop) (e : E (option A)) : Prop :=
  forall size x, P x ->
    LazyList.In_ll (Some x) (Enumerators.run e size) \/
    LazyList.In_ll None (Enumerators.run e size).
Lemma enum_safe_ret {A} (P : A -> Prop) x :
  P x -> EnumSafe P (returnEnum (Some x)).
Proof. intros H n y [E|F]; [injection E as E; now subst|contradiction]. Qed.
Lemma enum_safe_none {A} (P : A -> Prop) : EnumSafe P (returnEnum None).
Proof. intros n x [E|F]; [discriminate|contradiction]. Qed.
Lemma enum_cover_none {A} (P : A -> Prop) : EnumCover P (returnEnum None).
Proof. intros n x H. right. left. reflexivity. Qed.
Lemma enum_incomplete_cover {A} (P : A -> Prop) (e : E A) :
  EnumCover P (Enumerators.enumIncomplete e).
Proof.
  intros n x H. right. unfold Enumerators.enumIncomplete, Enumerators.enumerate; cbn.
  apply LazyList.lazy_in_or_app; right; cbn; auto.
Qed.
Lemma checker_enum_false {A} (l : LazyList.LazyList (option A)) k :
  forall seen, Enumerators.lazylist_backtrack_opt l k seen = Some false ->
    seen = false /\ ~ LazyList.In_ll None l /\
    forall x, LazyList.In_ll (Some x) l -> k x = Some false.
Proof.
  induction l as [|[x|] tail IH]; intros seen E; cbn in E.
  - destruct seen; try discriminate. repeat split; auto; intros y F; contradiction.
  - destruct (k x) as [[|]|] eqn:K; try discriminate.
    + destruct (IH tt seen E) as [S [N H]]. split; [exact S|]. split.
      * intros [F|F]; [discriminate|exact (N F)].
      * intros y [F|F]; [injection F as F; subst; exact K|exact (H y F)].
    + destruct (IH tt true E) as [F _]. discriminate.
  - destruct (IH tt true E) as [F _]. discriminate.
Qed.
Lemma checker_enum_pos {A} (l : LazyList.LazyList (option A)) k :
  forall seen, Enumerators.lazylist_backtrack_opt l k seen = Some true ->
    exists x, LazyList.In_ll (Some x) l /\ k x = Some true.
Proof.
  induction l as [|[x|] tail IH]; intros seen E; cbn in E.
  - destruct seen; discriminate.
  - destruct (k x) as [[|]|] eqn:K.
    + exists x. split; [left; reflexivity|exact K].
    + destruct (IH tt seen E) as [y [I H]]. exists y; split; [right; exact I|exact H].
    + destruct (IH tt true E) as [y [I H]]. exists y; split; [right; exact I|exact H].
  - destruct (IH tt true E) as [y [I H]]. exists y; split; [right; exact I|exact H].
Qed.
Lemma enum_check_sound_pos {A} (P : A -> Prop) (Q : Prop) (e : E (option A)) k n :
  EnumSafe P e -> (forall x, P x -> k x = Some true -> Q) ->
  Enumerators.enumeratingOpt e k n = Some true -> Q.
Proof.
  intros S K E. destruct (checker_enum_pos _ _ false E) as [x [I H]].
  exact (K x (S n x I) H).
Qed.
Lemma enum_check_sound_neg {A} (P : A -> Prop) (Q : Prop) (e : E (option A)) k n :
  EnumCover P e -> (Q -> exists x, P x /\ k x <> Some false) ->
  Enumerators.enumeratingOpt e k n = Some false -> ~ Q.
Proof.
  intros C K E H. destruct (checker_enum_false _ _ false E) as [_ [N F]].
  destruct (K H) as [x [P_x K_x]]. destruct (C n x P_x) as [I|I].
  - exact (K_x (F x I)).
  - exact (N I).
Qed.
Print Assumptions safe_decOpt_pos.
Print Assumptions safe_decOpt_neg.
Print Assumptions safe_match_convoy.
Print Assumptions safe_option_map.
Print Assumptions enum_safe_ret.
Print Assumptions enum_safe_none.
Print Assumptions enum_cover_none.
Print Assumptions enum_incomplete_cover.
Print Assumptions checker_enum_false.
Print Assumptions checker_enum_pos.
Print Assumptions enum_check_sound_pos.
Print Assumptions enum_check_sound_neg.

(* Positive checker certificates do not conflate an unfinished search with a
   negative answer. Their enumerator premise is about successful support only. *)
Definition CheckSafe (P : Prop) (check : option bool) : Prop :=
  check = Some true -> P.
Lemma check_safe_true (P : Prop) : P -> CheckSafe P (Some true).
Proof. intros H _. exact H. Qed.
Lemma check_safe_false (P : Prop) : CheckSafe P (Some false).
Proof. intro E; discriminate. Qed.
Lemma check_safe_none (P : Prop) : CheckSafe P None.
Proof. intro E; discriminate. Qed.
Lemma check_safe_backtrack_nil (P : Prop) : CheckSafe P (checker_backtrack nil).
Proof. apply check_safe_false. Qed.
Lemma check_safe_backtrack_cons (P : Prop) f fs :
  CheckSafe P (f tt) -> CheckSafe P (checker_backtrack fs) ->
  CheckSafe P (checker_backtrack (cons f fs)).
Proof.
  intros H T E. apply checker_backtrack_spec in E.
  destruct E as [g [[E|I] K]].
  - subst g; exact (H K).
  - apply T. apply checker_backtrack_spec. exists g; auto.
Qed.
Lemma check_safe_enum {A} (P : Prop) (e : E A) k n :
  (forall x, CheckSafe P (k x)) -> CheckSafe P (enumerating e k n).
Proof.
  intros H E. destruct (enumerating_sound A e k n E) as [x K]. exact (H x K).
Qed.
Lemma check_safe_enum_opt {A} (P : Prop) (Q : A -> Prop) (e : E (option A)) k n :
  EnumSafe Q e -> (forall x, Q x -> CheckSafe P (k x)) ->
  CheckSafe P (enumeratingOpt e k n).
Proof. intros S K H. eapply enum_check_sound_pos; eassumption. Qed.

Lemma enum_safe_bind {A B} (P : B -> Prop) (e : E A) (k : A -> E (option B)) :
  (forall x, EnumSafe P (k x)) -> EnumSafe P (bindEnum e k).
Proof.
  intros H n y I. change (LazyList.In_ll (Some y)
    (LazyList.bindLazyList (Enumerators.run e n) (fun x => Enumerators.run (k x) n))) in I.
  unfold LazyList.bindLazyList in I.
  destruct (LazyList.lazy_concat_in' _ _ I) as [l [Y L]].
  apply LazyList.lazy_in_map_iff in L. destruct L as [x [E X]].
  subst l. exact (H x n y Y).
Qed.
Lemma enum_safe_bind_opt {A B} (P : B -> Prop) (Q : A -> Prop)
    (e : E (option A)) (k : A -> E (option B)) :
  EnumSafe Q e -> (forall x, Q x -> EnumSafe P (k x)) ->
  EnumSafe P (@Producer.bindOpt E ProducerEnum A B e k).
Proof.
  intros S K n y I.
  change (LazyList.In_ll (Some y)
    (LazyList.bindLazyList (Enumerators.run e n)
      (fun x => Enumerators.run (match x with Some x => k x | None => returnEnum None end) n))) in I.
  unfold LazyList.bindLazyList in I.
  destruct (LazyList.lazy_concat_in' _ _ I) as [l [Y L]].
  apply LazyList.lazy_in_map_iff in L. destruct L as [[x|] [E X]]; subst l.
  - exact (K x (S n x X) n y Y).
  - destruct Y as [Y|Y]; [discriminate|contradiction].
Qed.
Lemma enum_safe_incomplete {A} (e : E A) :
  EnumSafe (fun _ => True) (enumIncomplete e).
Proof. intros n x H; exact I. Qed.
Lemma enum_safe_enumerate_nil {A} (P : A -> Prop) :
  EnumSafe P (enumerate nil).
Proof. intros n x H; contradiction. Qed.
Lemma enum_safe_enumerate_cons {A} (P : A -> Prop) e es :
  EnumSafe P e -> EnumSafe P (enumerate es) ->
  EnumSafe P (enumerate (cons e es)).
Proof.
  intros H T n x I. apply LazyList.lazy_in_app_or in I.
  destruct I as [I|I]; [exact (H n x I)|exact (T n x I)].
Qed.
Print Assumptions check_safe_backtrack_cons.
Print Assumptions check_safe_enum.
Print Assumptions check_safe_enum_opt.
Print Assumptions enum_safe_bind.
Print Assumptions enum_safe_bind_opt.
Print Assumptions enum_safe_enumerate_cons.
Lemma check_safe_andBind (P Q : Prop) c k :
  CheckSafe Q c -> (Q -> CheckSafe P k) -> CheckSafe P (andBind c k).
Proof.
  intros S K E. destruct c as [[|]|] eqn:C; cbn in E; try discriminate.
  apply K; [apply S; reflexivity|exact E].
Qed.
Lemma negbOpt_some (c : option bool) b :
  negbOpt c = Some b -> c = Some (negb b).
Proof. destruct c as [[|]|]; destruct b; cbn; intro H; try discriminate; reflexivity. Qed.
Print Assumptions check_safe_andBind.
Print Assumptions negbOpt_some.

Definition CheckNoFalse (check : option bool) : Prop := check <> Some false.
Lemma check_nofalse_none : CheckNoFalse None.
Proof. intro E; discriminate. Qed.
Lemma check_nofalse_true : CheckNoFalse (Some true).
Proof. intro E; discriminate. Qed.
Lemma check_nofalse_backtrack_left f fs :
  CheckNoFalse (f tt) -> CheckNoFalse (checker_backtrack (cons f fs)).
Proof. intros H E. pose proof (proj1 (checker_backtrack_spec_false (cons f fs)) E) as F. apply H, F. now left. Qed.
Lemma check_nofalse_backtrack_right f fs :
  CheckNoFalse (checker_backtrack fs) -> CheckNoFalse (checker_backtrack (cons f fs)).
Proof.
  intros H E. pose proof (proj1 (checker_backtrack_spec_false (cons f fs)) E) as F. apply H.
  apply (proj2 (checker_backtrack_spec_false fs)). intros g I. apply F. now right.
Qed.
Lemma check_nofalse_incomplete {A} (e : E A) k n :
  CheckNoFalse (enumeratingOpt (enumIncomplete e) k n).
Proof.
  intro E. destruct (checker_enum_false _ _ false E) as [_ [N _]]. apply N.
  unfold enumIncomplete, enumerate; cbn.
  apply LazyList.lazy_in_or_app; right; cbn; auto.
Qed.
Lemma check_nofalse_sound_neg (P : Prop) c :
  CheckNoFalse c -> c = Some false -> ~ P.
Proof. intros H E _. exact (H E). Qed.
Lemma check_safe_negb_nofalse (P : Prop) c :
  CheckNoFalse c -> CheckSafe (~ P) (negbOpt c).
Proof. intros H E _. apply H. now apply negbOpt_some in E. Qed.
Print Assumptions check_safe_negb_nofalse.
Lemma check_safe_negb_dec (P : Prop) (d : DecOpt P) (H : @DecOptSoundNeg P d) n :
  CheckSafe (~ P) (negbOpt (@decOpt P d n)).
Proof. intro E. apply negbOpt_some in E. exact (@sound_neg P d H n E). Qed.
Print Assumptions check_nofalse_backtrack_left.
Print Assumptions check_nofalse_incomplete.
Print Assumptions check_nofalse_sound_neg.

Lemma constructor_tags_distinct : true = false -> False.
Proof. discriminate. Qed.
Print Assumptions constructor_tags_distinct.
Print Assumptions check_safe_negb_dec.

Lemma safe_run_eta {A} (P : A -> Prop) (g : G (option A)) :
  Safe P g -> Safe P (MkGen (fun n r => Generators.run g n r)).
Proof. intros H n x [r E]. apply (H n x). exists r; exact E. Qed.
Lemma enum_safe_run_eta {A} (P : A -> Prop) (e : E (option A)) :
  EnumSafe P e -> EnumSafe P (MkEnum (fun n => Enumerators.run e n)).
Proof. intros H n x E; exact (H n x E). Qed.
Print Assumptions safe_run_eta.
Print Assumptions enum_safe_run_eta.

(* Level 2 certificates are separate from computational dictionaries. *)
Definition RawMonotone {A} (g : nat -> nat -> nat -> G (option A)) : Prop :=
  forall f f' i i' s s' a a' x,
    f <= f' -> i <= i' -> s <= s' -> a <= a' ->
    Support (g f i s) a (Some x) -> Support (g f' i' s') a' (Some x).
Definition RawEventually {A} (g : nat -> nat -> nat -> G (option A)) x : Prop :=
  exists bound, forall f i s a,
    bound <= f -> bound <= i -> bound <= s -> bound <= a ->
    Support (g f i s) a (Some x).
Record FamilyCert {A} (P : A -> Prop) (g : nat -> G (option A)) : Prop := {
  family_sound : forall s, Safe P (g s);
  family_monotone : Monotone g;
  family_complete : forall x, P x -> Eventually g x
}.
Class GenSizedSupport {A} (d : GenSized A) : Prop := {
  genSized_support_monotone : forall s s' a a' x,
    s <= s' -> a <= a' -> Support (@arbitrarySized A d s) a x ->
    Support (@arbitrarySized A d s') a' x;
  genSized_support_complete : forall x, exists bound, forall s a,
    bound <= s -> bound <= a -> Support (@arbitrarySized A d s) a x
}.
Definition Includes {A} (g g' : G A) a a' : Prop :=
  forall x, Support g a x -> Support g' a' x.
Definition IncludesSome {A} (g g' : G (option A)) a a' : Prop :=
  forall x, Support g a (Some x) -> Support g' a' (Some x).
Lemma support_thunkGen {A} (g : unit -> G A) a x :
  Support (g tt) a x -> Support (thunkGen g) a x.
Proof. intros [r E]. exists r; exact E. Qed.
Lemma support_run_eta {A} (g : G A) a x :
  Support g a x -> Support (MkGen (fun n r => Generators.run g n r)) a x.
Proof. intros [r E]. exists r; exact E. Qed.
Lemma includes_refl {A} (g : G A) a : Includes g g a a.
Proof. intros x H; exact H. Qed.
Lemma includes_some_fail {A} (g : G (option A)) a a' :
  IncludesSome (returnGen None) g a a'.
Proof. intros x [r E]; discriminate. Qed.
Lemma includes_ret {A} (x : A) a a' :
  Includes (returnGen x) (returnGen x) a a'.
Proof. intros y [r E]. exists r; exact E. Qed.
Lemma includes_bindGen {A B} (g g' : G A) (k k' : A -> G B) a a' :
  Includes g g' a a' -> (forall x, Includes (k x) (k' x) a a') ->
  Includes (bindGen g k) (bindGen g' k') a a'.
Proof.
  intros G K y [r E]. destruct g as [sample]. cbn [bindGen run] in E.
  destruct (randomSplit r) as [r1 r2].
  eapply support_bindGen; [apply G; exists r1; reflexivity|apply K; exists r2; exact E].
Qed.
Lemma includes_bindGen_some {A B} (g g' : G A) (k k' : A -> G (option B)) a a' :
  Includes g g' a a' -> (forall x, IncludesSome (k x) (k' x) a a') ->
  IncludesSome (bindGen g k) (bindGen g' k') a a'.
Proof.
  intros G K y [r E]. destruct g as [sample]. cbn [bindGen run] in E.
  destruct (randomSplit r) as [r1 r2].
  eapply support_bindGen; [apply G; exists r1; reflexivity|apply K; exists r2; exact E].
Qed.
Lemma includes_bindGenOpt {A B} (g g' : G (option A)) (k k' : A -> G (option B)) a a' :
  IncludesSome g g' a a' -> (forall x, IncludesSome (k x) (k' x) a a') ->
  IncludesSome (bindGenOpt g k) (bindGenOpt g' k') a a'.
Proof.
  intros G K y [r E]. destruct g as [sample]. cbn [bindGenOpt bindGen run] in E.
  destruct (randomSplit r) as [r1 r2]. destruct (sample a r1) as [x|] eqn:X;
    cbn in E; [|discriminate].
  eapply support_bindGenOpt; [apply G; exists r1; exact X|apply K; exists r2; exact E].
Qed.
Lemma includes_thunkGen {A} (g g' : unit -> G (option A)) a a' :
  IncludesSome (g tt) (g' tt) a a' -> IncludesSome (thunkGen g) (thunkGen g') a a'.
Proof. intros H x [r E]. apply support_thunkGen, H. exists r; exact E. Qed.
Lemma includes_genSized {A} (d : GenSized A) (H : GenSizedSupport d) s s' a a' :
  s <= s' -> a <= a' -> Includes (@arbitrarySized A d s) (@arbitrarySized A d s') a a'.
Proof. intros S A' x X; exact (@genSized_support_monotone A d H s s' a a' x S A' X). Qed.
Lemma includes_decOpt {A} (P : Prop) (d : DecOpt P) (H : @DecOptSizeMonotonic P d)
    s s' b (g g' : G (option A)) a a' :
  s <= s' -> IncludesSome g g' a a' ->
  IncludesSome (match @decOpt P d s with Some v => if Bool.eqb v b then g else returnGen None | _ => returnGen None end)
    (match @decOpt P d s' with Some v => if Bool.eqb v b then g' else returnGen None | _ => returnGen None end) a a'.
Proof.
  intros S G x X. destruct (@decOpt P d s) as [[|]|] eqn:E; cbn in X;
    destruct b; cbn in X; try (destruct X as [r X]; discriminate).
  - rewrite (@mon P d H s s' true S E); cbn. apply G; exact X.
  - rewrite (@mon P d H s s' false S E); cbn. apply G; exact X.
Qed.
Lemma eventually_ret {A} (x : A) : Eventually (fun _ => returnGen (Some x)) x.
Proof. exists 0. intros; apply support_ret. Qed.
Lemma eventually_bindGen {A B} (g : nat -> G A) (k : nat -> A -> G (option B)) x y :
  (exists b, forall s a, b <= s -> b <= a -> Support (g s) a x) ->
  Eventually (fun s => k s x) y -> Eventually (fun s => bindGen (g s) (k s)) y.
Proof.
  intros [b G] [c K]. exists (Nat.max b c). intros s a S A'.
  eapply support_bindGen; [apply G|apply K]; lia.
Qed.
Lemma eventually_bindGenOpt {A B} (g : nat -> G (option A))
    (k : nat -> A -> G (option B)) x y :
  Eventually g x -> Eventually (fun s => k s x) y ->
  Eventually (fun s => bindGenOpt (g s) (k s)) y.
Proof.
  intros [b G] [c K]. exists (Nat.max b c). intros s a S A'.
  eapply support_bindGenOpt; [apply G|apply K]; lia.
Qed.
Lemma eventually_backtrack_left {A} (wl wr : nat -> nat) (gl gr : nat -> unit -> G (option A)) x :
  (exists b, forall s, b <= s -> 0 < wl s) ->
  Eventually (fun s => gl s tt) x ->
  Eventually (fun s => backtrack_pair (wl s) (wr s) (gl s) (gr s)) x.
Proof.
  intros [b W] [c G]. exists (Nat.max b c). intros s a S A'.
  apply support_backtrack_pair_left; [apply W|apply G]; lia.
Qed.
Lemma eventually_backtrack_right {A} (wl wr : nat -> nat) (gl gr : nat -> unit -> G (option A)) x :
  (exists b, forall s, b <= s -> 0 < wr s) ->
  Eventually (fun s => gr s tt) x ->
  Eventually (fun s => backtrack_pair (wl s) (wr s) (gl s) (gr s)) x.
Proof.
  intros [b W] [c G]. exists (Nat.max b c). intros s a S A'.
  apply support_backtrack_pair_right; [apply W|apply G]; lia.
Qed.
Lemma eventually_step {A} (g : nat -> G (option A)) x :
  Eventually g x -> Eventually (fun s => g (Nat.pred s)) x.
Proof. intros [b G]. exists (S b). intros s a S' A'. apply G; lia. Qed.
Lemma eventually_genSized {A} (d : GenSized A) (H : GenSizedSupport d) x :
  exists b, forall s a, b <= s -> b <= a -> Support (@arbitrarySized A d s) a x.
Proof. exact (@genSized_support_complete A d H x). Qed.
Lemma eventually_decOpt_pos {A} (P : Prop) (d : DecOpt P)
    (M : @DecOptSizeMonotonic P d) (C : @DecOptCompletePos P d)
    (g : nat -> G (option A)) x :
  P -> Eventually g x -> Eventually (fun s =>
    match @decOpt P d (S s) with Some true => g s | _ => returnGen None end) x.
Proof.
  intros HP [b G]. destruct (@complete P d C HP) as [c E].
  exists (Nat.max b c). intros s a S' A'.
  rewrite (@mon P d M c (S s) true ltac:(lia) E). apply G; lia.
Qed.
Lemma eventually_decOpt_neg {A} (P : Prop) (d : DecOpt P)
    (M : @DecOptSizeMonotonic P d) (C : @DecOptCompleteNeg P d)
    (g : nat -> G (option A)) x :
  ~ P -> Eventually g x -> Eventually (fun s =>
    match @decOpt P d (S s) with Some false => g s | _ => returnGen None end) x.
Proof.
  intros HP [b G]. destruct (@complete_neg P d C HP) as [c E].
  exists (Nat.max b c). intros s a S' A'.
  rewrite (@mon P d M c (S s) false ltac:(lia) E). apply G; lia.
Qed.
Lemma eq_transport_poly {A : Type} (P : A -> Type) {x y} (e : x = y) : P x -> P y.
Proof. destruct e; exact (fun value => value). Qed.
Lemma eq_sym_poly {A : Type} {x y : A} : x = y -> y = x.
Proof. intro e; destruct e; reflexivity. Qed.
(* Hedberg's theorem at the index's own universe. No Eqdep axiom. *)
Lemma hedberg_uip {A : Type} (d : forall x y : A, {x = y} + {x <> y})
    (x y : A) (p q : x = y) : p = q.
Proof.
  assert (constant : forall u v (e1 e2 : u = v),
    (match d u v with left e => e | right no => False_rect _ (no e1) end) =
    (match d u v with left e => e | right no => False_rect _ (no e2) end)).
  { intros u v e1 e2. destruct (d u v); [reflexivity|contradiction]. }
  set (f := fun u v (e : u = v) => match d u v with
    | left path => path | right no => False_rect _ (no e) end).
  assert (recover : forall u v (e : u = v), eq_trans (eq_sym (f u u eq_refl)) (f u v e) = e).
  { intros u v e. destruct e. unfold f. destruct (d u u) as [e|no]; [destruct e; reflexivity|contradiction]. }
  rewrite <- (recover x y p), <- (recover x y q).
  f_equal. apply constant.
Qed.
Lemma dec_eq_uip {A} (d : Dec_Eq A) (x y : A) (p q : x = y) : p = q.
Proof. apply (hedberg_uip (@dec_eq A d)). Qed.
Print Assumptions hedberg_uip.
Print Assumptions eventually_bindGenOpt.
Print Assumptions eventually_decOpt_neg.
Lemma includes_backtrack_pair {A} wl wr wl' wr' (gl gr gl' gr' : unit -> G (option A)) a a' :
  wl <= wl' -> wr <= wr' ->
  IncludesSome (gl tt) (gl' tt) a a' -> IncludesSome (gr tt) (gr' tt) a a' ->
  IncludesSome (backtrack_pair wl wr gl gr) (backtrack_pair wl' wr' gl' gr') a a'.
Proof. exact (mono_backtrack_pair wl wr wl' wr' gl gr gl' gr' a a'). Qed.
Lemma includes_backtrack_left {A} (g : G (option A)) wl wr (gl gr : unit -> G (option A)) a a' :
  0 < wl -> IncludesSome g (gl tt) a a' -> IncludesSome g (backtrack_pair wl wr gl gr) a a'.
Proof. intros W H x X; apply support_backtrack_pair_left; [exact W|apply H; exact X]. Qed.
Lemma support_choose_nat lo hi a x : lo <= hi ->
  Support (@Producer.choose G ProducerGen nat _ ChooseNat (lo,hi)) a x <-> lo <= x <= hi.
Proof. intro H. change ((exists r, fst (randomRNat (lo,hi) r) = x) <-> lo <= x <= hi).
  symmetry; apply randomRNatCorrect; exact H. Qed.
#[global] Instance support_genNatSized : GenSizedSupport genNatSized.
Proof.
  constructor.
  - intros s s' a a' x S A' X. apply (support_choose_nat 0 s' a' x); [lia|].
    apply (support_choose_nat 0 s a x) in X; lia.
  - intro x. exists x. intros s a S A'. apply (support_choose_nat 0 s a x); lia.
Qed.
#[global] Instance support_genBoolSized : GenSizedSupport genBoolSized.
Proof.
  assert (all : forall b s a, Support (@arbitrarySized bool genBoolSized s) a b).
  { intros b s a. destruct b.
    - change (Support (bindGen (@Producer.choose G ProducerGen nat _ ChooseNat (0,1)) (fun n => returnGen (List.nth n (true :: false :: nil) true))) a true).
      apply (support_bindGen _ _ a 0 true); [apply (support_choose_nat 0 1 a 0); lia|apply support_ret].
    - change (Support (bindGen (@Producer.choose G ProducerGen nat _ ChooseNat (0,1)) (fun n => returnGen (List.nth n (true :: false :: nil) true))) a false).
      apply (support_bindGen _ _ a 1 false); [apply (support_choose_nat 0 1 a 1); lia|apply support_ret]. }
  constructor; [intros; apply all|intro x; exists 0; intros; apply all].
Qed.
Print Assumptions support_genNatSized.
Print Assumptions support_genBoolSized.
Lemma includes_ret_some {A} (x : option A) a a' :
  IncludesSome (returnGen x) (returnGen x) a a'.
Proof. intros y [r E]. exists r; exact E. Qed.
Lemma le_impossible n : S n <= 0 -> False.
Proof. lia. Qed.
Lemma le_pred_both x y : x <= y -> Nat.pred x <= Nat.pred y.
Proof. lia. Qed.
Lemma le_sum x y x' y' : x <= x' -> y <= y' -> x + y <= x' + y'.
Proof. lia. Qed.
Lemma support_return_iff {A} (x y : A) a : Support (returnGen x) a y <-> x = y.
Proof. split; [intros [r E]; exact E|intro E; subst; apply support_ret]. Qed.
Lemma support_bindGen_iff {A B} (g : G A) (k : A -> G B) a y :
  Support (bindGen g k) a y <-> exists x, Support g a x /\ Support (k x) a y.
Proof.
  split.
  - intros [r E]. destruct g as [sample]. cbn [bindGen run] in E.
    destruct (randomSplit r) as [r1 r2]. exists (sample a r1). split;
      [exists r1; reflexivity|exists r2; exact E].
  - intros [x [G K]]. eapply support_bindGen; eassumption.
Qed.
Lemma support_vector {A} (g : G A) k a xs :
  Support (@Producer.vectorOf G ProducerGen A k g) a xs <->
  List.length xs = k /\ List.Forall (fun x => Support g a x) xs.
Proof.
  revert xs. induction k as [|k IH]; intro xs.
  - change (Support (returnGen nil) a xs <-> List.length xs = 0 /\ List.Forall (fun x => Support g a x) xs).
    rewrite support_return_iff. split.
    + intro E; subst; split; constructor.
    + intros [L F]. destruct xs; [reflexivity|discriminate].
  - change (Support (bindGen g (fun x => bindGen (@Producer.vectorOf G ProducerGen A k g)
      (fun tail => returnGen (x :: tail)))) a xs <-> List.length xs = S k /\ List.Forall (fun x => Support g a x) xs).
    rewrite support_bindGen_iff. split.
    + intros [x [X T]]. apply support_bindGen_iff in T.
      destruct T as [tail [T E]]. apply support_return_iff in E; subst xs.
      apply IH in T. destruct T as [L F]. split; [cbn; lia|constructor; assumption].
    + destruct xs as [|x tail]; intros [L F]; [discriminate|].
      inversion F; subst. exists x. split; [assumption|]. apply support_bindGen_iff.
      exists tail. split; [apply IH; split; [cbn in L; lia|assumption]|apply support_ret].
Qed.
Lemma support_list {A} (g : G A) a xs :
  Support (@Producer.listOf G ProducerGen A g) a xs <->
  List.length xs <= a /\ List.Forall (fun x => Support g a x) xs.
Proof.
  change (Support (bindGen (@Producer.choose G ProducerGen nat _ ChooseNat (0,a))
    (fun k => @Producer.vectorOf G ProducerGen A k g)) a xs <-> List.length xs <= a /\ List.Forall (fun x => Support g a x) xs).
  rewrite support_bindGen_iff. split.
  - intros [k [K V]]. apply (support_choose_nat 0 a a k) in K; [|lia].
    apply support_vector in V. destruct V as [L F]; split; [lia|exact F].
  - intros [L F]. exists (List.length xs). split.
    + apply (support_choose_nat 0 a a (List.length xs)); lia.
    + apply support_vector; auto.
Qed.
#[global] Instance support_genListSized {A} (d : GenSized A) (H : GenSizedSupport d) :
  GenSizedSupport (@genListSized A d).
Proof.
  constructor.
  - intros s s' a a' xs S A' X. apply support_list in X. destruct X as [L F].
    apply support_list. split; [lia|]. eapply List.Forall_impl; [|exact F].
    intros x X. exact (@genSized_support_monotone A d H s s' a a' x S A' X).
  - intro xs.
    assert (bound : exists b, forall s a, b <= s -> b <= a ->
      List.Forall (fun x => Support (@arbitrarySized A d s) a x) xs).
    { induction xs as [|x xs [b B]].
      - exists 0. intros; constructor.
      - destruct (@genSized_support_complete A d H x) as [c C].
        exists (Nat.max b c). intros s a S A'. constructor; [apply C|apply B]; lia. }
    destruct bound as [b B]. exists (Nat.max b (List.length xs)). intros s a S A'.
    apply support_list. split; [lia|apply B; lia].
Qed.
#[global] Instance support_genPairSized {A B} (da : GenSized A) (db : GenSized B)
    (HA : GenSizedSupport da) (HB : GenSizedSupport db) :
  GenSizedSupport (@genPairSized A B da db).
Proof.
  assert (pair_support : forall s a xy,
    Support (@arbitrarySized (A * B) (@genPairSized A B da db) s) a xy <->
    Support (@arbitrarySized A da s) a (fst xy) /\ Support (@arbitrarySized B db s) a (snd xy)).
  { intros s a [x y]. change (Support (bindGen (@arbitrarySized A da s) (fun x =>
      bindGen (@arbitrarySized B db s) (fun y => returnGen (x,y)))) a (x,y) <-> Support (@arbitrarySized A da s) a x /\ Support (@arbitrarySized B db s) a y).
    rewrite support_bindGen_iff. split.
    - intros [u [U K]]. apply support_bindGen_iff in K. destruct K as [v [V E]].
      apply support_return_iff in E. injection E as E F; subst; auto.
    - intros [X Y]. exists x. split; [exact X|apply support_bindGen_iff].
      exists y; split; [exact Y|apply support_ret]. }
  constructor.
  - intros s s' a a' [x y] S A' X. apply pair_support in X.
    destruct X as [X Y]. apply pair_support; cbn in *. split;
      [eapply (@genSized_support_monotone A da HA)|eapply (@genSized_support_monotone B db HB)]; eassumption.
  - intros [x y]. destruct (@genSized_support_complete A da HA x) as [b X].
    destruct (@genSized_support_complete B db HB y) as [c Y].
    exists (Nat.max b c). intros s a S A'. apply pair_support; cbn.
    split; [apply X|apply Y]; lia.
Qed.
Print Assumptions support_genListSized.
Print Assumptions support_genPairSized.
Definition DataEventually {A} (g : nat -> G A) x : Prop :=
  exists b, forall s a, b <= s -> b <= a -> Support (g s) a x.
Definition WeightPositive (w : nat -> nat) : Prop := exists b, forall s, b <= s -> 0 < w s.
Lemma weight_positive_constant n : 0 < n -> WeightPositive (fun _ => n).
Proof. intro H; exists 0; auto. Qed.
Lemma weight_positive_size : WeightPositive (fun s => s).
Proof. exists 1; intros; lia. Qed.
Lemma weight_positive_successor w : WeightPositive (fun s => S (w s)).
Proof. exists 0; intros; lia. Qed.
Lemma weight_positive_sum_left w v : WeightPositive w -> WeightPositive (fun s => w s + v s).
Proof. intros [b H]. exists b; intros s S; specialize (H s S); lia. Qed.
Lemma weight_positive_sum_right w v : WeightPositive v -> WeightPositive (fun s => w s + v s).
Proof. intros [b H]. exists b; intros s S; specialize (H s S); lia. Qed.
Lemma eventually_bind_data {A B} (g : nat -> G A) (k : nat -> A -> G (option B)) x y :
  DataEventually g x -> Eventually (fun s => k s x) y ->
  Eventually (fun s => bindGen (g s) (k s)) y.
Proof. apply eventually_bindGen. Qed.
Lemma eventually_data_genSized {A} (d : GenSized A) (H : GenSizedSupport d) x :
  DataEventually (fun s => @arbitrarySized A d s) x.
Proof. apply (@genSized_support_complete A d H). Qed.
Lemma eventually_thunk {A} (g : nat -> unit -> G (option A)) x :
  Eventually (fun s => g s tt) x -> Eventually (fun s => thunkGen (g s)) x.
Proof. intros [b H]. exists b; intros s a S A'; apply support_thunkGen, H; assumption. Qed.
Lemma raw_eventually_from_diagonal {A} (g : nat -> nat -> nat -> G (option A)) x :
  RawMonotone g -> Eventually (fun s => g (S s) s s) x -> RawEventually g x.
Proof.
  intros M [b H]. exists (S b). intros f i s a F I S' A'.
  eapply M with (f:=S b) (i:=b) (s:=b) (a:=b); try lia.
  apply H; lia.
Qed.
Lemma eventually_raw_diagonal {A} (g : nat -> nat -> nat -> G (option A)) x :
  RawEventually g x -> Eventually (fun s => g (S s) s s) x.
Proof. intros [b H]. exists b; intros; apply H; lia. Qed.
Lemma eventually_raw_child {A} (g : nat -> nat -> nat -> G (option A)) x :
  RawEventually g x -> Eventually (fun s => g s s (s - 1)) x.
Proof. intros [b H]. exists (S b); intros; apply H; lia. Qed.
Lemma raw_monotone_diagonal {A} (g : nat -> nat -> nat -> G (option A)) :
  RawMonotone g -> Monotone (fun s => g (S s) s s).
Proof. intros H s s' a a' x S A'; apply H; lia. Qed.
Lemma correctSizedST_of_family_cert_same_universe {A} (P : A -> Prop) (g : nat -> G (option A)) :
  FamilyCert P g -> @CorrectSizedST A P G ProducerGen g.
Proof.
  intros [HS HM HC]. constructor. intro x; split.
  - intros [s [a [_ H]]]. exact (HS s a x H).
  - intro H. destruct (HC x H) as [b B]. exists b, b. split; [exact I|apply B; lia].
Qed.
Print Assumptions raw_eventually_from_diagonal.
Print Assumptions correctSizedST_of_family_cert_same_universe.
Lemma raw_monotone_of_includes {A} (g : nat -> nat -> nat -> G (option A)) :
  (forall f f' i i' s s' a a', f <= f' -> i <= i' -> s <= s' -> a <= a' ->
    IncludesSome (g f i s) (g f' i' s') a a') -> RawMonotone g.
Proof. intros H f f' i i' s s' a a' x F I S' A' X; exact (H f f' i i' s s' a a' F I S' A' x X). Qed.
Lemma support_choose_N lo hi a x : (lo <= hi)%N ->
  Support (@Producer.choose G ProducerGen N _ ChooseN (lo,hi)) a x <-> (lo <= x <= hi)%N.
Proof. intro H. change ((exists r, fst (randomRN (lo,hi) r) = x) <-> (lo <= x <= hi)%N).
  symmetry; apply randomRNCorrect; exact H. Qed.
#[global] Instance support_genNSized : GenSizedSupport genNSized.
Proof.
  constructor.
  - intros s s' a a' x S A' X. apply (support_choose_N 0 (N.of_nat s') a' x); [lia|].
    apply (support_choose_N 0 (N.of_nat s) a x) in X; [|lia].
    destruct X as [L U]. split; [exact L|]. eapply N.le_trans; [exact U|].
    change ((N.of_nat s ?= N.of_nat s')%N <> Gt). rewrite <- Nat2N.inj_compare. apply Nat.compare_le_iff; exact S.
  - intro x. exists (N.to_nat x). intros s a S A'.
    apply (support_choose_N 0 (N.of_nat s) a x); [lia|]. split; [lia|].
    change ((x ?= N.of_nat s)%N <> Gt). rewrite N2Nat.inj_compare, Nat2N.id. apply Nat.compare_le_iff; exact S.
Qed.
Lemma support_choose_Z lo hi a x : (lo <= hi)%Z ->
  Support (@Producer.choose G ProducerGen Z _ ChooseZ (lo,hi)) a x <-> (lo <= x <= hi)%Z.
Proof. intro H. change ((exists r, fst (randomRInt (lo,hi) r) = x) <-> (lo <= x <= hi)%Z).
  symmetry; apply randomRIntCorrect; exact H. Qed.
#[global] Instance support_genZSized : GenSizedSupport genZSized.
Proof.
  constructor.
  - intros s s' a a' x S A' X. apply (support_choose_Z (-Z.of_nat s') (Z.of_nat s') a' x); [lia|].
    apply (support_choose_Z (-Z.of_nat s) (Z.of_nat s) a x) in X; [|lia].
    apply Nat2Z.inj_le in S. lia.
  - intro x. exists (Z.to_nat (Z.abs x)). intros s a S A'.
    apply (support_choose_Z (-Z.of_nat s) (Z.of_nat s) a x); [lia|].
    apply Nat2Z.inj_le in S. rewrite Z2Nat.id in S by (apply Z.abs_nonneg).
    apply Z.abs_le. exact S.
Qed.
Print Assumptions support_genNSized.
Print Assumptions support_genZSized.
Lemma le_sub_one x y : x <= y -> x - 1 <= y - 1.
Proof. lia. Qed.
(* Checker searches preserve both decided booleans; None is unfinished. *)
Definition CheckIncludes (c c' : option bool) := forall b, c = Some b -> c' = Some b.
Definition RawCheckMonotone (c : nat -> nat -> nat -> option bool) :=
  forall f f' i i' s s', f <= f' -> i <= i' -> s <= s' -> CheckIncludes (c f i s) (c f' i' s').
Definition RawCheckEventually (c : nat -> nat -> nat -> option bool) :=
  exists bound, forall f i s, bound <= f -> bound <= i -> bound <= s -> c f i s = Some true.
Definition CheckEventually (c : nat -> option bool) :=
  exists bound, forall s, bound <= s -> c s = Some true.
Lemma check_includes_refl c : CheckIncludes c c.
Proof. intros b H; exact H. Qed.
Lemma check_includes_none c : CheckIncludes None c.
Proof. intros b H; discriminate. Qed.
Lemma check_includes_andBind c c' k k' :
  CheckIncludes c c' -> CheckIncludes k k' -> CheckIncludes (andBind c k) (andBind c' k').
Proof.
  intros C K b E. destruct c as [[|]|] eqn:H; cbn in E; try discriminate.
  - rewrite (C true eq_refl). exact (K b E).
  - rewrite (C false eq_refl). exact E.
Qed.
Lemma check_includes_negb c c' : CheckIncludes c c' -> CheckIncludes (negbOpt c) (negbOpt c').
Proof. intros C b E. apply negbOpt_some in E. rewrite (C _ E). destruct b; reflexivity. Qed.
Lemma check_includes_backtrack_cons f fs f' fs' :
  CheckIncludes (f tt) (f' tt) -> CheckIncludes (checker_backtrack fs) (checker_backtrack fs') ->
  CheckIncludes (checker_backtrack (f :: fs)) (checker_backtrack (f' :: fs')).
Proof.
  intros H T [|] E.
  - apply checker_backtrack_spec in E. destruct E as [g [[G|G] X]].
    + subst g. apply checker_backtrack_spec. exists f'; split; [now left|apply H; exact X].
    + apply checker_backtrack_spec.
      assert (Y : checker_backtrack fs = Some true) by (apply checker_backtrack_spec; exists g; auto).
      destruct (proj1 (checker_backtrack_spec fs') (T true Y)) as [h [I X']].
      exists h; split; [now right|exact X'].
  - pose proof (proj1 (checker_backtrack_spec_false (f :: fs)) E) as F.
    apply (proj2 (checker_backtrack_spec_false (f' :: fs'))).
    intros g [G|G].
    + subst g. apply H, F; now left.
    + assert (Y : checker_backtrack fs = Some false).
      { apply checker_backtrack_spec_false. intros h I; apply F; now right. }
      apply (proj1 (checker_backtrack_spec_false fs') (T false Y)); exact G.
Qed.
Lemma check_includes_decOpt P (d : DecOpt P) (M : @DecOptSizeMonotonic P d) s s' :
  s <= s' -> CheckIncludes (@decOpt P d s) (@decOpt P d s').
Proof. intros S b E; exact (@mon P d M s s' b S E). Qed.
Lemma raw_check_from_diagonal c :
  RawCheckMonotone c -> CheckEventually (fun s => c (S s) s s) -> RawCheckEventually c.
Proof.
  intros M [b H]. exists (S b). intros f i s F I S'.
  exact (M (S b) f b i b s ltac:(lia) ltac:(lia) ltac:(lia) true (H b ltac:(lia))).
Qed.
Lemma check_eventually_raw c : RawCheckEventually c -> CheckEventually (fun s => c (S s) s s).
Proof. intros [b H]. exists b; intros; apply H; lia. Qed.
Lemma check_eventually_child c : RawCheckEventually c -> CheckEventually (fun s => c s s (s-1)).
Proof. intros [b H]. exists (S b); intros; apply H; lia. Qed.
Lemma check_eventually_true : CheckEventually (fun _ => Some true).
Proof. exists 0; reflexivity. Qed.
Lemma check_eventually_andBind c k : CheckEventually c -> CheckEventually k ->
  CheckEventually (fun s => andBind (c s) (k s)).
Proof. intros [b C] [d K]. exists (Nat.max b d); intros s S. rewrite C, K by lia; reflexivity. Qed.
Lemma check_eventually_backtrack_left f fs : CheckEventually (fun s => f s tt) ->
  CheckEventually (fun s => checker_backtrack (f s :: fs s)).
Proof. intros [b H]. exists b; intros s S. apply checker_backtrack_spec. exists (f s); split; [now left|apply H; exact S]. Qed.
Lemma check_eventually_backtrack_right f fs : CheckEventually (fun s => checker_backtrack (fs s)) ->
  CheckEventually (fun s => checker_backtrack (f s :: fs s)).
Proof. intros [b H]. exists b; intros s S. pose proof (H s S) as E. apply checker_backtrack_spec in E.
  destruct E as [g [I X]]. apply checker_backtrack_spec. exists g; split; [now right|exact X]. Qed.
Lemma check_eventually_decOpt P (d : DecOpt P) (M : @DecOptSizeMonotonic P d) (C : @DecOptCompletePos P d) :
  P -> CheckEventually (fun s => @decOpt P d (S s)).
Proof. intro H. destruct (@complete P d C H) as [b E]. exists b; intros s Hsize. exact (@mon P d M b (S s) true ltac:(lia) E). Qed.
Print Assumptions check_includes_backtrack_cons.
Print Assumptions raw_check_from_diagonal.
Lemma raw_check_mono_dictionary P c (H : RawCheckMonotone c) :
  @DecOptSizeMonotonic P {| decOpt := fun s => c (S s) s s |}.
Proof. intros s s' b S' E; exact (H (S s) (S s') s s' s s' ltac:(lia) S' S' b E). Qed.
Lemma raw_check_complete_dictionary P c (H : P -> RawCheckEventually c) :
  @DecOptCompletePos P {| decOpt := fun s => c (S s) s s |}.
Proof. intro HP. destruct (H HP) as [b B]. exists b; apply B; lia. Qed.
Lemma includes_decOpt_pos {A} P (d : DecOpt P) (M : @DecOptSizeMonotonic P d) s s'
    (g g' : G (option A)) a a' :
  s <= s' -> IncludesSome g g' a a' ->
  IncludesSome (match @decOpt P d s with Some true => g | _ => returnGen None end)
    (match @decOpt P d s' with Some true => g' | _ => returnGen None end) a a'.
Proof.
  intros S' H x X. destruct (@decOpt P d s) as [[|]|] eqn:E; cbn in X;
    try (destruct X as [r X]; discriminate).
  rewrite (@mon P d M s s' true S' E). apply H; exact X.
Qed.
Lemma includes_decOpt_neg {A} P (d : DecOpt P) (M : @DecOptSizeMonotonic P d) s s'
    (g g' : G (option A)) a a' :
  s <= s' -> IncludesSome g g' a a' ->
  IncludesSome (match @decOpt P d s with Some false => g | _ => returnGen None end)
    (match @decOpt P d s' with Some false => g' | _ => returnGen None end) a a'.
Proof.
  intros S' H x X. destruct (@decOpt P d s) as [[|]|] eqn:E; cbn in X;
    try (destruct X as [r X]; discriminate).
  rewrite (@mon P d M s s' false S' E). apply H; exact X.
Qed.
Print Assumptions raw_check_mono_dictionary.
Print Assumptions raw_check_complete_dictionary.
Lemma includes_check_guard {A} c c' (g g' : G (option A)) a a' :
  CheckIncludes c c' -> IncludesSome g g' a a' ->
  IncludesSome (match c with Some true => g | _ => returnGen None end)
    (match c' with Some true => g' | _ => returnGen None end) a a'.
Proof.
  intros C G x X. destruct c as [[|]|]; cbn in X; try (destruct X as [r E]; discriminate).
  rewrite (C true eq_refl); apply G; exact X.
Qed.
Lemma eventually_check_guard {A} c (g : nat -> G (option A)) x :
  CheckEventually c -> Eventually g x -> Eventually (fun s =>
    match c s with Some true => g s | _ => returnGen None end) x.
Proof.
  intros [b C] [d G]. exists (Nat.max b d). intros s a S' A'. rewrite C by lia; apply G; lia.
Qed.
Lemma check_eventually_raw_succ c : RawCheckEventually c ->
  CheckEventually (fun s => c (S (S s)) (S s) (S s)).
Proof. intros [b H]. exists b; intros; apply H; lia. Qed.
Definition CheckEventuallyFalse (c : nat -> option bool) :=
  exists bound, forall s, bound <= s -> c s = Some false.
Lemma check_eventually_negative c : CheckEventuallyFalse c -> CheckEventually (fun s => negbOpt (c s)).
Proof. intros [b H]. exists b; intros s S'. rewrite H by assumption; reflexivity. Qed.
Lemma check_eventually_decOpt_neg P (d : DecOpt P) (M : @DecOptSizeMonotonic P d) (C : @DecOptCompleteNeg P d) :
  ~ P -> CheckEventuallyFalse (fun s => @decOpt P d (S s)).
Proof. intro H. destruct (@complete_neg P d C H) as [b E]. exists b; intros s Hsize.
  exact (@mon P d M b (S s) false ltac:(lia) E). Qed.
Lemma eventually_return_eq {A} (v x : A) : v = x -> Eventually (fun _ => returnGen (Some v)) x.
Proof. intro E; subst; apply eventually_ret. Qed.

(* G is invariant in its universe. Reconstruct the option at the Producer
   ceiling while preserving the seed, size and successful payload exactly. *)
Polymorphic Definition lift_option_generator@{u v} {A : Type@{u}}
    (g : G@{u} (option A)) : G@{v} (option A) :=
  MkGen (fun n r => match Generators.run g n r with
    | Some x => Some x | None => None end).
Polymorphic Lemma lift_option_support@{u v} {A : Type@{u}}
    (g : G@{u} (option A)) n x :
  Support (lift_option_generator@{u v} g) n (Some x) <-> Support g n (Some x).
Proof.
  split.
  - intros [r E]. exists r.
    change (match Generators.run g n r with Some y => Some y | None => None end = Some x) in E.
    destruct (Generators.run g n r) as [y|] eqn:H; [injection E as E; subst; reflexivity|discriminate].
  - intros [r E]. exists r.
    change (match Generators.run g n r with Some y => Some y | None => None end = Some x).
    rewrite E; reflexivity.
Qed.
Polymorphic Lemma correctSizedST_of_family_cert {A} (P : A -> Prop)
    (g : nat -> G (option A)) :
  FamilyCert P g -> @CorrectSizedST A P G ProducerGen
    (fun s => lift_option_generator (g s)).
Proof.
  intros [HS HM HC]. constructor. intro x; split.
  - intros [s [a [_ H]]]. exact (HS s a x (proj1 (@lift_option_support A (g s) a x) H)).
  - intro H. destruct (HC x H) as [b B]. exists b, b. split; [exact I|].
    apply (proj2 (@lift_option_support A (g b) b x)). apply B; lia.
Qed.
Print Assumptions lift_option_support.
Print Assumptions correctSizedST_of_family_cert.
Lemma includes_check_left {A} c (g g' : G (option A)) a a' :
  (c = Some true -> IncludesSome g g' a a') ->
  IncludesSome (match c with Some true => g | _ => returnGen None end) g' a a'.
Proof.
  intros K x X. destruct c as [[|]|]; cbn in X; try (destruct X as [r E]; discriminate).
  exact (K eq_refl x X).
Qed.
Lemma includes_check_right {A} c (g g' : G (option A)) a a' :
  c = Some true -> IncludesSome g g' a a' ->
  IncludesSome g (match c with Some true => g' | _ => returnGen None end) a a'.
Proof. intros E H; rewrite E; exact H. Qed.
Print Assumptions includes_check_left.
Print Assumptions includes_check_right.

(* Plain-G dependencies use QC3's frequency sampler, with a positive total.
   These contracts concern successful support, not sampling probabilities. *)
Fixpoint frequency_sum {A} (l : list (nat * A)) : nat :=
  match l with [] => 0 | (w,_) :: tail => w + frequency_sum tail end.
Lemma frequency_sum_fst {A} (l : list (nat * A)) : sum_fst l = frequency_sum l.
Proof.
  assert (H : forall (xs : list (nat * A)) b,
    seq.foldl (fun t p => t + fst p) b xs = b + frequency_sum xs).
  { induction xs as [|[w g] tail IH]; intro b; cbn.
    - lia.
    - change (seq.foldl (fun t p => t + fst p) (b + w) tail = b + (w + frequency_sum tail)).
      rewrite IH; lia. }
  unfold sum_fst. apply (H l 0).
Qed.
Lemma frequency_pick_step {A} (d : G A) w g tail n :
  pick d ((w,g)::tail) n =
    if ssrfun.fun_of_simpl (ssrnat.ltn n) w then (w,g) else pick d tail (n-w).
Proof. reflexivity. Qed.
Lemma frequency_pick_member {A} (d : G A) l n : n < frequency_sum l ->
  exists w g, In (w,g) l /\ 0 < w /\ pick d l n = (w,g).
Proof.
  revert n. induction l as [|[w g] tail IH]; intros n N; cbn in N; [lia|].
  rewrite frequency_pick_step. destruct (ssrfun.fun_of_simpl (ssrnat.ltn n) w) eqn:E.
  - exists w,g. split; [left; reflexivity|]. split; [|reflexivity].
    pose proof (ssrbool.elimT (@ssrnat.ltP n w) E); lia.
  - destruct (IH (n-w)) as [v [k [I [V P]]]].
    + pose proof (ssrbool.elimF (@ssrnat.ltP n w) E); lia.
    + exists v,k. split; [right; exact I|auto].
Qed.
Lemma frequency_pick_hit {A} (d : G A) l w (g : G A) :
  In (w,g) l -> 0 < w -> exists n, n < frequency_sum l /\ pick d l n = (w,g).
Proof.
  induction l as [|[v k] tail IH]; intros I W; [destruct I|].
  destruct I as [E|I].
  - inversion E; subst. exists 0. split; [cbn; lia|]. rewrite frequency_pick_step.
    assert (ssrfun.fun_of_simpl (ssrnat.ltn 0) w = true) by (apply (ssrbool.introT (@ssrnat.ltP 0 w)); lia).
    rewrite H; reflexivity.
  - destruct (IH I W) as [n [N P]]. exists (v+n). split; [cbn; lia|].
    rewrite frequency_pick_step. assert (ssrfun.fun_of_simpl (ssrnat.ltn (v+n)) v = false) by
      (apply (ssrbool.introF (@ssrnat.ltP (v+n) v)); lia).
    rewrite H. replace (v+n-v) with n by lia. exact P.
Qed.
Lemma support_frequency {A} (d : G A) l a x : 0 < frequency_sum l ->
  Support (freq_ d l) a x <-> exists w g, In (w,g) l /\ 0 < w /\ Support g a x.
Proof.
  intro L. unfold freq_. rewrite support_bindGen_iff, frequency_sum_fst. split.
  - intros [n [N G]]. apply (support_choose_nat 0 (frequency_sum l-1) a n) in N; [|lia].
    destruct (frequency_pick_member d l n ltac:(lia)) as [w [g [I [W E]]]].
    rewrite E in G. exists w,g; auto.
  - intros [w [g [I [W G]]]]. destruct (frequency_pick_hit d l w g I W) as [n [N E]].
    exists n. split.
    + apply (support_choose_nat 0 (frequency_sum l-1) a n); lia.
    + rewrite E; exact G.
Qed.
Inductive FrequencyPrefix {A} (a a' : nat) : list (nat * G A) -> list (nat * G A) -> Prop :=
| frequency_prefix_nil : forall l, FrequencyPrefix a a' [] l
| frequency_prefix_cons : forall w w' g g' l l',
    w <= w' -> Includes g g' a a' -> FrequencyPrefix a a' l l' ->
    FrequencyPrefix a a' ((w,g)::l) ((w',g')::l').
Lemma includes_frequency {A} (d d' : G A) l l' a a' :
  0 < frequency_sum l -> FrequencyPrefix a a' l l' ->
  Includes (freq_ d l) (freq_ d' l') a a'.
Proof.
  intros L C x X. apply (support_frequency d l a x L) in X.
  destruct X as [w [g [I [W G]]]].
  assert (K : exists w' g', In (w',g') l' /\ 0 < w' /\ Support g' a' x).
  { clear L. revert I. induction C as [l'|v v' k k' tail tail' V H C IH]; intro I; [destruct I|].
    destruct I as [E|I].
    - inversion E; subst. exists v',k'. split; [left; reflexivity|]. split; [lia|apply H; exact G].
    - destruct (IH I) as [z [j [J [Z S]]]]. exists z,j; split; [right; exact J|auto]. }
  destruct K as [w' [g' [I' [W' G']]]].
  apply (support_frequency d' l' a' x).
  - clear C. induction l' as [|[v k] tail IH]; [destruct I'|]. destruct I' as [E|I']; [inversion E; subst; cbn; lia|cbn; specialize (IH I'); lia].
  - exists w',g'; auto.
Qed.
Lemma includes_thunk_data {A} (g g' : unit -> G A) a a' :
  Includes (g tt) (g' tt) a a' -> Includes (thunkGen g) (thunkGen g') a a'.
Proof. exact (fun H => H). Qed.
Definition RawDataMonotone {A} (g : nat -> nat -> nat -> G A) :=
  forall f f' i i' s s' a a', f <= f' -> i <= i' -> s <= s' -> a <= a' ->
    Includes (g f i s) (g f' i' s') a a'.
Definition RawDataEventually {A} (g : nat -> nat -> nat -> G A) (x : A) :=
  exists bound, forall f i s a, bound <= f -> bound <= i -> bound <= s -> bound <= a -> Support (g f i s) a x.
(* Family lifting uses element support at the current fuel, never a claim
   of unbounded completeness for a fixed predecessor dictionary. *)
Lemma includes_list_data {A} (g g' : G A) a a' :
  a <= a' -> Includes g g' a a' ->
  Includes (@Producer.listOf G ProducerGen A g)
           (@Producer.listOf G ProducerGen A g') a a'.
Proof.
  intros B M xs X. apply support_list in X. destruct X as [L F].
  apply support_list. split; [lia|]. eapply List.Forall_impl; [|exact F]. exact M.
Qed.
Lemma data_eventually_list_nil {A} (g : nat -> G A) :
  DataEventually (fun s => @Producer.listOf G ProducerGen A (g s)) nil.
Proof. exists 0; intros; apply support_list; split; [cbn; lia|constructor]. Qed.
Lemma data_eventually_list_cons {A} (g : nat -> G A) x xs :
  DataEventually g x ->
  DataEventually (fun s => @Producer.listOf G ProducerGen A (g s)) xs ->
  DataEventually (fun s => @Producer.listOf G ProducerGen A (g s)) (x :: xs).
Proof.
  intros [b H] [c T]. exists (Nat.max b (Nat.max c (S (List.length xs)))).
  intros s a S' A'. apply support_list. split; [cbn; lia|]. constructor.
  - apply H; lia.
  - specialize (T s a ltac:(lia) ltac:(lia)). apply support_list in T. exact (proj2 T).
Qed.
Definition raw_list_family {A} (g : nat -> nat -> nat -> G A) f i s :=
  @Producer.listOf G ProducerGen A (g f i s).
Lemma raw_list_family_monotone {A} (g : nat -> nat -> nat -> G A) :
  RawDataMonotone g -> RawDataMonotone (raw_list_family g).
Proof.
  intros M f f' i i' s s' a a' F I S' A'.
  apply includes_list_data; [exact A'|apply M; assumption].
Qed.
Lemma raw_list_family_eventually {A} (g : nat -> nat -> nat -> G A) xs :
  List.Forall (RawDataEventually g) xs -> RawDataEventually (raw_list_family g) xs.
Proof.
  intro H.
  assert (B : exists b, forall f i s a, b <= f -> b <= i -> b <= s -> b <= a ->
    List.Forall (fun x => Support (g f i s) a x) xs).
  { induction H as [|x xs [b X] _ [c C]].
    - exists 0; intros; constructor.
    - exists (Nat.max b c); intros; constructor; [apply X|apply C]; lia. }
  destruct B as [b B]. exists (Nat.max b (List.length xs)). intros.
  apply support_list; split; [lia|apply B; lia].
Qed.
Definition raw_pair_family {A B} (g : nat -> nat -> nat -> G A)
  (h : nat -> nat -> nat -> G B) f i s :=
  bindGen (g f i s) (fun x => bindGen (h f i s) (fun y => returnGen (x,y))).
Lemma raw_pair_family_monotone {A B} (g : nat -> nat -> nat -> G A)
  (h : nat -> nat -> nat -> G B) :
  RawDataMonotone g -> RawDataMonotone h -> RawDataMonotone (raw_pair_family g h).
Proof.
  intros G H f f' i i' s s' a a' F I S' A'.
  apply includes_bindGen; [apply G; assumption|]. intro x.
  apply includes_bindGen; [apply H; assumption|]. intro y. apply includes_ret.
Qed.
Lemma raw_pair_family_eventually {A B} (g : nat -> nat -> nat -> G A)
  (h : nat -> nat -> nat -> G B) x y :
  RawDataEventually g x -> RawDataEventually h y ->
  RawDataEventually (raw_pair_family g h) (x,y).
Proof.
  intros [b X] [c Y]. exists (Nat.max b c). intros.
  apply support_bindGen with x; [apply X; lia|].
  apply support_bindGen with y; [apply Y; lia|apply support_ret].
Qed.
Lemma data_eventually_raw_same {A} (g : nat -> nat -> nat -> G A) x :
  RawDataEventually g x -> DataEventually (fun s => g s s s) x.
Proof. intros [b H]; exists b; intros; apply H; assumption. Qed.
Lemma raw_data_eventually_from_diagonal {A} (g : nat -> nat -> nat -> G A) x :
  RawDataMonotone g -> DataEventually (fun s => g (S s) s s) x -> RawDataEventually g x.
Proof. intros M [b H]. exists (S b). intros f i s a F I S' A'. eapply M with (f:=S b) (i:=b) (s:=b) (a:=b); try lia. apply H; lia. Qed.
Lemma data_eventually_raw_diagonal {A} (g : nat -> nat -> nat -> G A) x :
  RawDataEventually g x -> DataEventually (fun s => g (S s) s s) x.
Proof. intros [b H]. exists b; intros; apply H; lia. Qed.
(* Package the already proved raw data family at its actual sized method.
   Kernel conversion must identify the concrete dictionary at use sites. *)
Lemma genSized_support_raw_diagonal {A} (g : nat -> nat -> nat -> G A) :
  RawDataMonotone g -> (forall x, RawDataEventually g x) ->
  GenSizedSupport {| arbitrarySized := fun s => g (S s) s s |}.
Proof.
  intros M C. constructor.
  - intros s s' a a' x S' A' H. eapply (M (S s) (S s') s s' s s' a a'); try lia. exact H.
  - intro x. apply data_eventually_raw_diagonal. apply C.
Qed.
Print Assumptions genSized_support_raw_diagonal.

Lemma data_eventually_raw_child {A} (g : nat -> nat -> nat -> G A) x :
  RawDataEventually g x -> DataEventually (fun s => g s s (s-1)) x.
Proof. intros [b H]. exists (S b); intros; apply H; lia. Qed.
Lemma data_eventually_return_eq {A} (v x : A) : v = x -> DataEventually (fun _ => returnGen v) x.
Proof. intros ->. exists 0; intros; apply support_ret. Qed.
Lemma data_eventually_bind {A B} (g : nat -> G A) (k : nat -> A -> G B) x y :
  DataEventually g x -> DataEventually (fun s => k s x) y -> DataEventually (fun s => bindGen (g s) (k s)) y.
Proof. intros [b G] [c K]. exists (Nat.max b c); intros; eapply support_bindGen; [apply G|apply K]; lia. Qed.
Lemma data_eventually_thunk {A} (g : nat -> unit -> G A) x :
  DataEventually (fun s => g s tt) x -> DataEventually (fun s => thunkGen (g s)) x.
Proof. exact (fun H => H). Qed.
Lemma data_eventually_frequency {A} (d : nat -> G A) (l : nat -> list (nat * G A))
    (w : nat -> nat) (g : nat -> G A) x :
  (forall s, In (w s,g s) (l s)) -> WeightPositive w -> DataEventually g x ->
  DataEventually (fun s => freq_ (d s) (l s)) x.
Proof.
  intros I [b W] [c H]. exists (Nat.max b c); intros s a S A'.
  assert (P : 0 < frequency_sum (l s)).
  { specialize (I s). specialize (W s ltac:(lia)).
    induction (l s) as [|[v k] tail IH]; [destruct I|].
    destruct I as [E|I]; [inversion E; subst; cbn; lia|cbn; specialize (IH I); lia]. }
  apply (support_frequency (d s) (l s) a x P). exists (w s),(g s). split; [apply I|]. split; [apply W|apply H]; lia.
Qed.
Print Assumptions support_frequency.
Print Assumptions includes_frequency.
Print Assumptions data_eventually_frequency.
Lemma frequency_positive_head {A} w (g : G A) l : 0 < w -> 0 < frequency_sum ((w,g)::l).
Proof. cbn; lia. Qed.
Lemma frequency_positive_tail {A} w (g : G A) l : 0 < frequency_sum l -> 0 < frequency_sum ((w,g)::l).
Proof. cbn; lia. Qed.

(* publicDerive's existing unsized dictionary adapter needs its own exact
   proof contract, separate from the executable Gen argument. *)
Class GenSupport {A} (d : Gen A) : Prop := {
  gen_support_mono : forall a a' x, a <= a' -> Support (@arbitrary A d) a x -> Support (@arbitrary A d) a' x;
  gen_support_complete : forall x, exists b, forall a, b <= a -> Support (@arbitrary A d) a x
}.
#[global] Instance support_unsized_adapter {A} (d : Gen A) (H : GenSupport d) :
  GenSizedSupport {| arbitrarySized := fun _ => @arbitrary A d |}.
Proof.
  constructor.
  - intros s s' a a' x S A' X. exact (@gen_support_mono A d H a a' x A' X).
  - intro x. destruct (@gen_support_complete A d H x) as [b B]. exists b; intros; apply B; assumption.
Qed.
#[global] Instance support_gen_of_sized {A} (d : GenSized A) (H : GenSizedSupport d) :
  GenSupport (@GenOfGenSized A d).
Proof.
  constructor.
  - intros a a' x M X. change (Support (@arbitrarySized A d a') a' x).
    apply (@genSized_support_monotone A d H a a' a a' x M M). exact X.
  - intro x. destruct (@genSized_support_complete A d H x) as [b B]. exists b; intros; apply B; assumption.
Qed.
Lemma frequency_pick_zero {A} (d : G A) l : frequency_sum l = 0 -> pick d l 0 = (0,d).
Proof.
  induction l as [|[w g] tail IH]; intro E; [reflexivity|].
  cbn in E. assert (w=0) by lia; subst w.
  rewrite frequency_pick_step. cbn. apply IH; lia.
Qed.
Lemma support_frequency_zero {A} (d : G A) l a x : frequency_sum l = 0 ->
  Support (freq_ d l) a x <-> Support d a x.
Proof.
  intro Z. unfold freq_. rewrite support_bindGen_iff, frequency_sum_fst, Z. cbn.
  split.
  - intros [n [N G]]. apply (support_choose_nat 0 0 a n) in N; [|lia].
    assert (n=0) by lia; subst n. rewrite frequency_pick_zero in G by exact Z. exact G.
  - intro G. exists 0. split; [apply (support_choose_nat 0 0 a 0); lia|].
    rewrite frequency_pick_zero by exact Z. exact G.
Qed.
Lemma includes_frequency_fallback {A} (d d' : G A) l l' a a' :
  Includes d (freq_ d' l') a a' -> FrequencyPrefix a a' l l' ->
  Includes (freq_ d l) (freq_ d' l') a a'.
Proof.
  intros D C x X. destruct (Nat.eq_dec (frequency_sum l) 0) as [Z|P].
  - apply D. apply (support_frequency_zero d l a x Z); exact X.
  - eapply (includes_frequency d d' l l' a a'); try eassumption; lia.
Qed.
Lemma includes_frequency_member {A} (g d : G A) l w (k : G A) a a' :
  In (w,k) l -> 0 < w -> Includes g k a a' -> Includes g (freq_ d l) a a'.
Proof.
  intros I W H x X. destruct (frequency_pick_hit d l w k I W) as [n [N E]].
  apply (support_frequency d l a' x); [lia|]. exists w,k; split; [exact I|]. split; [exact W|apply H; exact X].
Qed.
Lemma includes_frequency_singleton {A} (g d k : G A) w a a' :
  Includes g d a a' -> Includes g k a a' -> Includes g (freq_ d [(w,k)]) a a'.
Proof.
  intros D K x X. destruct w as [|w].
  - apply (support_frequency_zero d [(0,k)] a' x); [reflexivity|apply D; exact X].
  - eapply (includes_frequency_member g d [(S w,k)] (S w) k a a'); [left; reflexivity|lia|exact K|exact X].
Qed.
Lemma includes_frequency_empty_left {A} (d g : G A) a a' :
  Includes d g a a' -> Includes (freq_ d []) g a a'.
Proof. intros H x X; apply H; apply (support_frequency_zero d [] a x eq_refl); exact X. Qed.
Lemma includes_frequency_empty_right {A} (g d : G A) a a' :
  Includes g d a a' -> Includes g (freq_ d []) a a'.
Proof. intros H x X; apply (support_frequency_zero d [] a' x eq_refl); apply H; exact X. Qed.
Lemma eventually_return_option {A} (v : option A) x : v = Some x -> Eventually (fun _ => returnGen v) x.
Proof. intros ->; apply eventually_ret. Qed.
Print Assumptions support_unsized_adapter.
Print Assumptions support_gen_of_sized.
Print Assumptions support_frequency_zero.
Print Assumptions includes_frequency_fallback.

Lemma le_drop_lower x y : S x <= y -> x <= y.
Proof. lia. Qed.
Lemma le_raise_upper x y : x <= y -> x <= S y.
Proof. lia. Qed.
Inductive FrequencyCover {A} (target : G A) (a a' : nat) : list (nat * G A) -> Prop :=
| frequency_cover_nil : FrequencyCover target a a' []
| frequency_cover_cons : forall w g tail, Includes g target a a' ->
    FrequencyCover target a a' tail -> FrequencyCover target a a' ((w,g)::tail).
Lemma includes_frequency_cover {A} (d d' : G A) l l' a a' :
  Includes d (freq_ d' l') a a' -> FrequencyCover (freq_ d' l') a a' l ->
  Includes (freq_ d l) (freq_ d' l') a a'.
Proof.
  intros D C x X. destruct (Nat.eq_dec (frequency_sum l) 0) as [Z|P].
  - apply D. apply (support_frequency_zero d l a x Z); exact X.
  - apply (support_frequency d l a x ltac:(lia)) in X.
    destruct X as [w [g [I [W X]]]]. clear P.
    revert I. induction C as [|v k tail K C IH]; intro I; [destruct I|].
    destruct I as [E|I]; [inversion E; subst; apply K; exact X|apply IH; exact I].
Qed.
Print Assumptions includes_frequency_cover.

Polymorphic Definition lift_generator@{a u v} {A : Type@{a}} (g : G@{u} A) : G@{v} A :=
  MkGen (fun n r => Generators.run g n r).
Polymorphic Lemma includes_lift_generator@{a u v} {A : Type@{a}} (g g' : G@{u} A) n n' :
  Includes g g' n n' -> Includes (lift_generator@{a u v} g) (lift_generator@{a u v} g') n n'.
Proof. exact (fun H => H). Qed.
Polymorphic Lemma includes_some_lift_generator@{a u v} {A : Type@{a}} (g g' : G@{u} (option A)) n n' :
  IncludesSome g g' n n' -> IncludesSome (lift_generator@{a u v} g) (lift_generator@{a u v} g') n n'.
Proof. exact (fun H => H). Qed.
Print Assumptions includes_lift_generator.
Print Assumptions includes_some_lift_generator.
Polymorphic Lemma eventually_lift_generator@{a u v} {A : Type@{a}}
    (g : nat -> G@{u} (option A)) x :
  Eventually g x -> Eventually (fun n => lift_generator@{a u v} (g n)) x.
Proof. exact (fun H => H). Qed.
Polymorphic Lemma data_eventually_lift_generator@{a u v} {A : Type@{a}}
    (g : nat -> G@{u} A) x :
  DataEventually g x -> DataEventually (fun n => lift_generator@{a u v} (g n)) x.
Proof. exact (fun H => H). Qed.
Print Assumptions eventually_lift_generator.
Print Assumptions data_eventually_lift_generator.
(* Ordinary Gen/GenSized dictionaries use the pinned library's fixed G
   universe. Their semantic certificates do not depend on which upper
   universe is used to view the payload type. *)
Polymorphic Lemma genSized_support_reindex@{a u v} {A : Type@{a}} (d : GenSized A) :
  @GenSizedSupport@{u} A d -> @GenSizedSupport@{v} A d.
Proof. intros [M C]; constructor; assumption. Qed.
Polymorphic Lemma gen_support_reindex@{a u v} {A : Type@{a}} (d : Gen A) :
  @GenSupport@{u} A d -> @GenSupport@{v} A d.
Proof. intros [M C]; constructor; assumption. Qed.
Print Assumptions genSized_support_reindex.
Print Assumptions gen_support_reindex.

(* Internal provider interfaces. Existing public support classes are unchanged. *)
Definition GenSizedRelation {A} (d d' : GenSized A) : Prop :=
  forall s s' a a', s <= s' -> a <= a' ->
    Includes (@arbitrarySized A d s) (@arbitrarySized A d' s') a a'.
Definition GenRelation {A} (d d' : Gen A) : Prop :=
  forall a a', a <= a' -> Includes (@arbitrary A d) (@arbitrary A d') a a'.
Lemma genSized_relation_support {A} (d : GenSized A) :
  GenSizedSupport d -> GenSizedRelation d d.
Proof. intros H s s' a a' S A' x X; eapply (@genSized_support_monotone A d H); eassumption. Qed.
Lemma gen_relation_support {A} (d : Gen A) : GenSupport d -> GenRelation d d.
Proof. intros H a a' A' x X; eapply (@gen_support_mono A d H); eassumption. Qed.
Lemma includes_genSized_relation {A} (d d' : GenSized A) s s' a a' :
  GenSizedRelation d d' -> s <= s' -> a <= a' ->
  Includes (@arbitrarySized A d s) (@arbitrarySized A d' s') a a'.
Proof. intro H; apply H. Qed.
Lemma includes_gen_relation {A} (d d' : Gen A) a a' :
  GenRelation d d' -> a <= a' -> Includes (@arbitrary A d) (@arbitrary A d') a a'.
Proof. intro H; apply H. Qed.
Definition CoFinal (h : nat -> nat) := exists gap, forall q, q - gap <= h q.
Lemma cofinal_identity : CoFinal (fun q => q).
Proof. exists 0; intros; lia. Qed.
Lemma cofinal_succ h : CoFinal h -> CoFinal (fun q => S (h q)).
Proof. intros [b H]; exists b; intro q; specialize (H q); lia. Qed.
Lemma cofinal_sub h k : CoFinal h -> CoFinal (fun q => h q - k).
Proof. intros [b H]; exists (b+k); intro q; specialize (H q); lia. Qed.
Lemma cofinal_add h k : CoFinal h -> CoFinal (fun q => h q + k).
Proof. intros [b H]; exists b; intro q; specialize (H q); lia. Qed.
Lemma data_eventually_raw_at {A} (g : nat -> nat -> nat -> G A) f i s x :
  RawDataEventually g x -> CoFinal f -> CoFinal i -> CoFinal s ->
  DataEventually (fun q => g (f q) (i q) (s q)) x.
Proof.
  intros [b H] [bf F] [bi I] [bs S']. exists (b+bf+bi+bs).
  intros q a Q A'. specialize (F q); specialize (I q); specialize (S' q). apply H; lia.
Qed.
Lemma data_eventually_genSized_at {A} (d : GenSized A) h x :
  GenSizedSupport d -> CoFinal h ->
  DataEventually (fun q => @arbitrarySized A d (h q)) x.
Proof.
  intros H [gap G]. destruct (@genSized_support_complete A d H x) as [b B].
  exists (b+gap). intros q a Q A'. specialize (G q). apply B; lia.
Qed.
Definition ProviderMonotone {A} (g : nat -> nat -> nat -> nat -> G A) :=
  forall q q' f f' i i' s s' a a',
    q <= q' -> f <= f' -> i <= i' -> s <= s' -> a <= a' ->
    Includes (g q f i s) (g q' f' i' s') a a'.
Definition ProviderEventually {A} (g : nat -> nat -> nat -> nat -> G A) x :=
  exists b, forall q f i s a, b <= q -> b <= f -> b <= i -> b <= s -> b <= a ->
    Support (g q f i s) a x.
Lemma provider_eventually_from_diagonal {A} (g : nat -> nat -> nat -> nat -> G A) x :
  ProviderMonotone g -> DataEventually (fun q => g q (S q) q q) x -> ProviderEventually g x.
Proof.
  intros M [b H]. exists (S b). intros q f i s a Q F I S' A'.
  eapply (M b q (S b) f b i b s b a); try lia. apply H; lia.
Qed.
Lemma provider_eventually_at {A} (g : nat -> nat -> nat -> nat -> G A) f i s x :
  ProviderEventually g x -> CoFinal f -> CoFinal i -> CoFinal s ->
  DataEventually (fun q => g q (f q) (i q) (s q)) x.
Proof.
  intros [b H] [bf F] [bi I] [bs S']. exists (b+bf+bi+bs).
  intros q a Q A'. specialize (F q); specialize (I q); specialize (S' q). apply H; lia.
Qed.
Print Assumptions genSized_relation_support.
Print Assumptions provider_eventually_from_diagonal.
Print Assumptions provider_eventually_at.
