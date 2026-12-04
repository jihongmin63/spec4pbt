From Coq Require Import NArith.
From Coq Require Import String List ZArith.
From ALCoq Require Import Execution Values.
From P4Spec Require Import Spec.
From P4Spec.Generated Require Import InductiveRelations_0000.
Import ListNotations.
Open Scope string_scope.

Ltac execute :=
  solve [repeat (first [solve [reflexivity] | solve [econstructor; reflexivity] | econstructor])].

Open Scope N_scope.

Example failed_path_consumes_fresh :
 Paths_eval 0 (Paths_paths tt) None {| next_fresh := 0 |}
  (Success "FRESH__1") {| next_fresh := 2 |}.
Proof. execute. Qed.
Example paths_second_result : exists final,
 Paths_eval 0 (Paths_paths tt) None {| next_fresh := 0 |}
  (Success "FRESH__1") final.
Proof. eexists. execute. Qed.
Lemma twice_path_result xs ys state first middle second final path :
 twice_path_1_id tt = path ->
 twice_path_1_iteration_1 xs state (Success first) middle ->
 twice_path_1_iteration_2 ys middle (Success second) final ->
 twice_eval_path xs ys path state
  (Success (map (fun x => x) first, map (fun x => x) second)) final.
Proof. intros. econstructor; eassumption. Qed.
Example independent_iteration_locals :
 twice_eval [1;2] [3;4] (twice_paths tt) None {| next_fresh := 0 |}
  (Success (["FRESH__0";"FRESH__1"],["FRESH__2";"FRESH__3"])) {| next_fresh := 4 |}.
Proof.
  econstructor 5 with
    (eval_value := (["FRESH__0";"FRESH__1"],["FRESH__2";"FRESH__3"])); [|constructor].
  eapply twice_path_result with
    (first := ["FRESH__0";"FRESH__1"]) (second := ["FRESH__2";"FRESH__3"]);
    execute.
Qed.
Print Assumptions failed_path_consumes_fresh.
Print Assumptions independent_iteration_locals.

Example boolean_effects_are_ordered :
 both_eval (both_paths tt) None {| next_fresh := 0 |}
  (Success true) {| next_fresh := 2 |}.
Proof. execute. Qed.
Example false_left_still_runs_right :
 both_false_eval (both_false_paths tt) None {| next_fresh := 0 |}
  (Success false) {| next_fresh := 2 |}.
Proof. execute. Qed.
Print Assumptions boolean_effects_are_ordered.
Print Assumptions false_left_still_runs_right.

Example common_match_is_reexecuted_after_unmatch :
 Common_eval "FRESH__0" (Common_paths tt) None {| next_fresh := 0 |}
  Unmatch {| next_fresh := 2 |}.
Proof. execute. Qed.
Example second_common_match_consumes_next_fresh :
 Common_eval "FRESH__1" (Common_paths tt) None {| next_fresh := 0 |}
  (Success 7) {| next_fresh := 2 |}.
Proof. execute. Qed.
Print Assumptions common_match_is_reexecuted_after_unmatch.

Print Assumptions paths_second_result.
Print Assumptions second_common_match_consumes_next_fresh.
