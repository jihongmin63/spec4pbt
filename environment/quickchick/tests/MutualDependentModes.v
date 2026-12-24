From QuickChick Require Import QuickChick.
Set Universe Polymorphism.
Unset Implicit Arguments.

Inductive MutualSeed (A : Type) (B : A -> Type)
    (refill : forall x : A, B x) : A -> Prop :=
| MutualSeedHere : forall x, MutualSeed A B refill x
| MutualSeedAgain : forall packet : {x : A & B x},
    MutualPacket A B refill packet ->
    MutualSeed A B refill (projT1 packet)
with MutualPacket (A : Type) (B : A -> Type)
    (refill : forall x : A, B x) : {x : A & B x} -> Prop :=
| MutualPacketNext : forall x,
    let payload := refill x in
    MutualSeed A B refill x ->
    MutualPacket A B refill (existT B x payload).

Section Request.
Universes input payload.
Context (A : Type@{input}) (B : A -> Type@{payload})
        (refill : forall x : A, B x).
QuickChick Derive Generator for (fun value => MutualSeed A B refill value).
End Request.
