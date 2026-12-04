From Coq Require Import NArith.
From Coq Require Import String Arith.
From ALCoq Require Import Execution Values.
From ALCoq.Builtins Require Import P4.
From P4Spec.Generated Require Import InductiveRelations Relations_0000.
From P4Spec Require Import DirectAutomation.
Open Scope string_scope.

Open Scope N_scope.

Definition state n : FreshState := {| next_fresh := n |}.

Lemma fresh_builtin_direct s o t :
  fresh_typeId_eval (fresh_typeId_paths tt) None s o t <->
  o = Success (String.append "FRESH__" (print_nat (next_fresh s))) /\
  t = state (S (next_fresh s)).
Proof.
  split.
  - intro H. inversion H; subst; auto.
  - destruct s as [counter]. intros [-> ->]. constructor. reflexivity.
Qed.

Theorem failed_clause_consumes_fresh n s :
  Paths_eval n (Paths_paths tt) None (state s)
    (Success (String.append "FRESH__" (print_nat (S s))))
    (state (S (S s))).
Proof.
  unfold state. direct_construct.
Qed.

Theorem public_paths_uses_direct n : Paths n "FRESH__1".
Proof.
  unfold Paths.
  exists (state 2).
  exact (failed_clause_consumes_fresh n 0).
Qed.

Print Assumptions fresh_builtin_direct.
Print Assumptions failed_clause_consumes_fresh.
Print Assumptions public_paths_uses_direct.
