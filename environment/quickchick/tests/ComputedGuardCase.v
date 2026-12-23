From QuickChick Require Import QuickChick.

Inductive Packet : Type :=
| Number : nat -> Packet
| Flag : bool -> Packet
| Transform : (nat -> nat) -> Packet.
Definition packet_guard (packet : Packet) : bool :=
  match packet with
  | Number n => Nat.eqb n 0
  | Flag b => b
  | Transform _ => false
  end.
Inductive Guarded (packet : Packet) : nat -> Prop :=
| accepted : packet_guard packet = true -> Guarded packet 0
| rejected : packet_guard packet = false -> Guarded packet 1.
Section Request.
Variable packet : Packet.
QuickChick Derive (Generator, Correctness) for (fun output => Guarded packet output).
End Request.
Check Correct_GenSizedSuchThatGuarded.
Print Assumptions Correct_GenSizedSuchThatGuarded.
Check CorrectSizedST_GenSizedSuchThatGuarded.
Print Assumptions CorrectSizedST_GenSizedSuchThatGuarded.
