From Coq Require Import NArith.
From Coq Require Import List Arith.
From ALCoq Require Import Execution Values.
From FixtureSpec.Generated Require Import InductiveRelations.
Import ListNotations.
From FixtureSpec Require Import DirectAutomation.

Open Scope N_scope.

Definition step (n : N) := N.succ n.

Lemma step_matches_source n : step n = N.add n 1.
Proof. unfold step; rewrite nat_add_one_as_successor; reflexivity. Qed.

Lemma direct_traverse xs s o t :
  each_path_1_iteration_1 xs s o t <->
  o = Success (map step xs) /\ t = s.
Proof.
  split.
  - intro H. induction H; subst; simpl in *.
    + auto.
    + destruct IHeach_path_1_iteration_1 as [E T].
      inversion E; subst. unfold step. auto.
    + destruct IHeach_path_1_iteration_1 as [E _]. discriminate.
    + destruct IHeach_path_1_iteration_1 as [E _]. discriminate.
  - revert s o t. induction xs as [| x xs IH]; intros s o t [-> ->]; simpl.
    + constructor.
    + change (each_path_1_iteration_1 (x :: xs) s
        (Success (N.succ x :: map step xs)) s).
      econstructor 2.
      * reflexivity.
      * apply IH. split; reflexivity.
Qed.

Lemma direct_each xs s o t :
  each_eval xs (each_paths tt) None s o t <->
  o = Success (map step xs) /\ t = s.
Proof.
  split.
  - intro H. repeat first [
      match goal with T : each_path_1_iteration_1 _ _ _ _ |- _ =>
        apply direct_traverse in T; destruct T as [E S]; subst end
      | invert_generated ]; auto; discriminate.
  - intros [-> ->].
    assert (T : each_path_1_iteration_1 xs s (Success (map step xs)) s)
      by (apply direct_traverse; split; reflexivity).
    direct_construct.
Qed.

Print Assumptions direct_traverse.
Print Assumptions direct_each.
