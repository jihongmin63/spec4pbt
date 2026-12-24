From QuickChick Require Import QuickChick.
Definition trap : unit -> G (option nat) := fun _ => returnGen None.
Extract Constant trap => "(fun _ -> failwith ""zero weight forced"")".
Definition fail_leaf : unit -> G (option nat) := fun _ => returnGen None.
Definition good_leaf : unit -> G (option nat) := fun _ => returnGen (Some 7).
Definition zero_tree : G (option nat) :=
  backtrack_pair 1 1
    (fun _ => backtrack_pair 0 1 trap fail_leaf)
    (fun _ => backtrack_pair 1 0 good_leaf trap).
Lemma zero_left seed size : run (backtrack_pair 0 1 trap good_leaf) size seed = Some 7.
Proof. reflexivity. Qed.
Lemma zero_right seed size : run (backtrack_pair 1 0 good_leaf trap) size seed = Some 7.
Proof. reflexivity. Qed.
