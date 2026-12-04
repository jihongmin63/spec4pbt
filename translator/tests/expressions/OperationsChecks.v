From Coq Require Import NArith.
From Coq Require Import String List ZArith.
From ALCoq Require Import Execution Values.
From FixtureSpec Require Import Spec.
From FixtureSpec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope string_scope.

Open Scope N_scope.

#[local] Hint Constructors
  Apply tick_eval eager_path_1_after_call_1 eager_eval_path
  eager_eval subtract_eval_path subtract_eval sliced_eval_path
  sliced_eval indexed_eval_path indexed_eval updated_eval_path
  updated_eval paired_path_1_iteration_1 paired_eval_path paired_eval
  text_replace_eval_path text_replace_eval slice_replace_eval_path slice_replace_eval
  text_slice_replace_eval_path text_slice_replace_eval nested_text_slice_replace_eval_path nested_text_slice_replace_eval
  nested_eval_path nested_eval : fixture.
#[local] Hint Extern 0 (_ = _) => reflexivity : fixture.

#[local] Hint Extern 1 => progress (unfold eager_paths, implication_paths, indexed_paths, nested_paths, nested_text_slice_replace_paths, paired_paths, slice_replace_paths, sliced_paths, subtract_paths, text_replace_paths, text_slice_replace_paths, tick_paths, updated_paths in *) : fixture.
Ltac execute := solve [eauto 8 with fixture nocore].

Example subtraction_below_zero : subtract 2 5 (-3)%Z.
Proof. unfold subtract. eexists. execute. Qed.
(* An eager boolean still calls its right operand. With no model for tick,
   neither tick nor the enclosing expression has execution evidence. *)
Theorem unbound_tick_has_no_execution state outcome final :
 ~ tick_eval (tick_paths tt) None state outcome final.
Proof.
 intro H. inversion H; subst;
 match goal with Hmodel : @UnboundExternal _ _ _ _ _ _ _ |- _ => inversion Hmodel end.
Qed.
Theorem eager_external_requires_a_model state outcome final :
 ~ eager_eval (eager_paths tt) None state outcome final.
Proof.
 intro H. inversion H; subst;
 match goal with Hbranch : eager_eval_path _ _ _ _ |- _ => inversion Hbranch; subst end;
 eapply unbound_tick_has_no_execution; eassumption.
Qed.
Example byte_slice : exists final, sliced_eval "abcd" 1 2 (sliced_paths tt) None {| next_fresh := 0 |} (Success "bc") final.
Proof. eexists. execute. Qed.
Example list_index : exists final, indexed_eval [2;4] 1 (indexed_paths tt) None {| next_fresh := 0 |} (Success 4) final.
Proof. eexists. execute. Qed.
Example missing_list_index :
 indexed_eval [2;4] 2 (indexed_paths tt) None {| next_fresh := 0 |}
  Unmatch {| next_fresh := 0 |}.
Proof. execute. Qed.

(* Exercise public direct relations at the real host boundary, with a symbolic
   natural so the proof never allocates max_int Peano constructors. *)
Ltac solve_host_boundary H :=
  cbv beta iota zeta delta [text_splice_host_error splice_list splice_text
    slice_sum_overflows host_sum_overflows];
  rewrite ?H; reflexivity.

Example direct_text_slice_overflow n : Z.of_N n = 4611686018427387903%Z ->
 sliced_eval "abc" n 1 (sliced_paths tt) None {| next_fresh := 0 |}
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:19.28-19.38"; host_detail := "String.sub / Bytes.sub" |}))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Example direct_text_slice_count_overflow n : Z.of_N n = 4611686018427387903%Z ->
 sliced_eval "abc" 1 n (sliced_paths tt) None {| next_fresh := 0 |}
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:19.28-19.38"; host_detail := "String.sub / Bytes.sub" |}))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Example direct_text_update_overflow n : Z.of_N n = 4611686018427387903%Z ->
 text_slice_replace_eval "abc" n 1 "x" (text_slice_replace_paths tt) None {| next_fresh := 0 |}
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:37.57-37.75"; host_detail := "String.sub / Bytes.sub" |}))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Example direct_text_update_checks_length_first n : Z.of_N n = 4611686018427387903%Z ->
 text_slice_replace_eval "abc" n 1 "" (text_slice_replace_paths tt) None {| next_fresh := 0 |}
   (Error (InternalErr (InternalFailure "@FIXTURE_SOURCE@:37.57-37.75" "partial expression failed")))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Example direct_nested_text_update_reads_parent n : Z.of_N n = 4611686018427387903%Z ->
 nested_text_slice_replace_eval "abc" n 1 "" (nested_text_slice_replace_paths tt) None {| next_fresh := 0 |}
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:40.64-40.82"; host_detail := "String.sub / Bytes.sub" |}))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Example direct_list_update_overflow n : Z.of_N n = 4611686018427387903%Z ->
 slice_replace_eval [4;8] n 1 [7] (slice_replace_paths tt) None {| next_fresh := 0 |}
   (Success [4;8]) {| next_fresh := 0 |}.
Proof. intro H. econstructor 5; [econstructor; try reflexivity; solve_host_boundary H | constructor]. Qed.
Example direct_list_update_checks_length n : Z.of_N n = 4611686018427387903%Z ->
 slice_replace_eval [4;8] n 1 [] (slice_replace_paths tt) None {| next_fresh := 0 |}
   (Error (InternalErr (InternalFailure "@FIXTURE_SOURCE@:34.55-34.73" "partial expression failed")))
   {| next_fresh := 0 |}.
Proof. intro H. econstructor 4; econstructor; try reflexivity; solve_host_boundary H. Qed.
Print Assumptions direct_text_update_checks_length_first.
Print Assumptions direct_nested_text_update_reads_parent.

(* These statements quantify over every overflowing pair admitted by the host
   conversions, not just max_int + 1 or a finite sample. *)
Theorem every_text_slice_overflow s start count state :
 (Z.of_N start <= host_int_max)%Z -> (Z.of_N count <= host_int_max)%Z ->
 (host_int_max < Z.of_N start + Z.of_N count)%Z ->
 sliced_eval s start count (sliced_paths tt) None state
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:19.28-19.38"; host_detail := "String.sub / Bytes.sub" |})) state.
Proof.
 intros Hs Hc Ho. econstructor 4; econstructor; try reflexivity.
 - apply Z.leb_le. exact Hs.
 - apply Z.leb_le. exact Hc.
 - unfold slice_sum_overflows, host_sum_overflows. apply Z.ltb_lt. exact Ho.
Qed.
Theorem every_text_update_overflow s start count replacement state :
 (Z.of_N start <= host_int_max)%Z -> (Z.of_N count <= host_int_max)%Z ->
 (host_int_max < Z.of_N start + Z.of_N count)%Z ->
 N.of_nat (String.length replacement) = count ->
 text_slice_replace_eval s start count replacement (text_slice_replace_paths tt) None state
   (Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:37.57-37.75"; host_detail := "String.sub / Bytes.sub" |})) state.
Proof.
 intros Hs Hc Ho Hl. econstructor 4; econstructor; try reflexivity.
 - apply Z.leb_le. exact Hs.
 - apply Z.leb_le. exact Hc.
 - unfold text_splice_host_error, slice_sum_overflows, host_sum_overflows.
   apply Bool.andb_true_iff. split; [apply Z.ltb_lt; exact Ho | apply N.eqb_eq; exact Hl].
Qed.
Theorem every_list_update_overflow xs start count replacement state :
 (Z.of_N start <= host_int_max)%Z -> (Z.of_N count <= host_int_max)%Z ->
 (host_int_max < Z.of_N start + Z.of_N count)%Z ->
 N.of_nat (List.length replacement) = count ->
 slice_replace_eval xs start count replacement (slice_replace_paths tt) None state (Success xs) state.
Proof.
 intros Hs Hc Ho Hl. econstructor 5; [econstructor; try reflexivity | constructor].
 - apply Z.leb_le. exact Hs.
 - apply Z.leb_le. exact Hc.
 - unfold splice_list, slice_sum_overflows, host_sum_overflows.
   apply Z.ltb_lt in Ho. rewrite Ho, Hl, N.eqb_refl. reflexivity.
Qed.
Print Assumptions every_text_slice_overflow.
Print Assumptions every_text_update_overflow.
Print Assumptions every_list_update_overflow.
Theorem text_slice_overflow_outcome_iff s start count state outcome final :
 (Z.of_N start <= host_int_max)%Z -> (Z.of_N count <= host_int_max)%Z ->
 (host_int_max < Z.of_N start + Z.of_N count)%Z ->
 (sliced_eval s start count (sliced_paths tt) None state outcome final <->
  outcome = Error (HostRaised {| host_kind := HostInvalidArgument; host_location := "@FIXTURE_SOURCE@:19.28-19.38"; host_detail := "String.sub / Bytes.sub" |}) /\
  final = state).
Proof.
 intros Hs Hc Ho.
 assert (Bs : Z.leb (Z.of_N start) 4611686018427387903 = true) by (apply Z.leb_le; exact Hs).
 assert (Bc : Z.leb (Z.of_N count) 4611686018427387903 = true) by (apply Z.leb_le; exact Hc).
 assert (Bo : slice_sum_overflows start count = true) by
   (unfold slice_sum_overflows, host_sum_overflows; apply Z.ltb_lt; exact Ho).
 split.
 - intro H. inversion H; subst;
   match goal with Hbranch : sliced_eval_path _ _ _ _ _ _ _ |- _ => inversion Hbranch; subst end;
   rewrite ?Bs, ?Bc, ?Bo in *; try discriminate; split; reflexivity.
 - intros [-> ->]. apply every_text_slice_overflow; assumption.
Qed.
Print Assumptions text_slice_overflow_outcome_iff.
Example record_update : exists final, updated_eval (type_box_make 3 7) 8 (updated_paths tt) None {| next_fresh := 0 |} (Success (type_box_make 8 7)) final.
Proof. eexists. execute. Qed.
Example pair_iteration : exists final, paired_eval [1;2] [3;4] (paired_paths tt) None {| next_fresh := 0 |} (Success [(1,3);(2,4)]) final.
Proof.
 eexists. econstructor 5 with (eval_value := [(1,3);(2,4)]).
 - econstructor; try reflexivity. cbn [combine]. execute.
 - constructor.
Qed.
Example fixed_length_text_update : exists final, text_replace_eval "abc" 1 "x" (text_replace_paths tt) None {| next_fresh := 0 |} (Success "axc") final.
Proof. eexists. execute. Qed.
Example rejects_text_resize :
 text_replace_eval "a" 0 "xy" (text_replace_paths tt) None {| next_fresh := 0 |}
  (Error (InternalErr (InternalFailure "@FIXTURE_SOURCE@:31.36-31.40" "partial expression failed"))) {| next_fresh := 0 |}.
Proof. execute. Qed.
Example fixed_length_list_update : exists final, slice_replace_eval [1;2;3] 1 1 [8] (slice_replace_paths tt) None {| next_fresh := 0 |} (Success [1;8;3]) final.
Proof. eexists. execute. Qed.
Example rejects_list_resize :
 slice_replace_eval [1;2] 0 2 [] (slice_replace_paths tt) None {| next_fresh := 0 |}
  (Error (InternalErr (InternalFailure "@FIXTURE_SOURCE@:34.55-34.73" "partial expression failed"))) {| next_fresh := 0 |}.
Proof. execute. Qed.
Example nested_store_update : exists final,
 nested_eval (type_store_make [type_box_make 1 2;type_box_make 3 4] 9) 1 8 (nested_paths tt) None
  {| next_fresh := 0 |} (Success (type_store_make [type_box_make 1 2;type_box_make 8 4] 9)) final.
Proof. eexists. execute. Qed.
Print Assumptions subtraction_below_zero.
Print Assumptions rejects_text_resize.
Print Assumptions nested_store_update.

Example invalid_slice_is_al_error :
 sliced_eval "a" 2 0 (sliced_paths tt) None {| next_fresh := 0 |}
  (Error (InternalErr (InternalFailure "@FIXTURE_SOURCE@:19.28-19.38" "partial expression failed"))) {| next_fresh := 0 |}.
Proof. execute. Qed.

Print Assumptions unbound_tick_has_no_execution.
Print Assumptions eager_external_requires_a_model.
Print Assumptions byte_slice.
Print Assumptions list_index.
Print Assumptions missing_list_index.
Print Assumptions direct_text_slice_overflow.
Print Assumptions direct_text_slice_count_overflow.
Print Assumptions direct_text_update_overflow.
Print Assumptions direct_list_update_overflow.
Print Assumptions direct_list_update_checks_length.
Print Assumptions record_update.
Print Assumptions pair_iteration.
Print Assumptions fixed_length_text_update.
Print Assumptions fixed_length_list_update.
Print Assumptions rejects_list_resize.
Print Assumptions invalid_slice_is_al_error.

(* The compiler's lambda parameters a/b must not be substituted as source locals. *)
#[local] Hint Constructors implication_eval implication_eval_path : fixture.
Example implication_uses_its_lambda : implication true false false.
Proof.
 unfold implication. eexists.
 execute.
Qed.
Print Assumptions implication_uses_its_lambda.
