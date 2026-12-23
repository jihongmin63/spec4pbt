From QuickChick Require Import QuickChick LazyList.

(* The emitter traces a thunk under run. These equalities close by reduction
   of the existing trace definition and introduce no axioms. They describe
   the observation wrapper, not a manually authored property generator. *)
Lemma source_order_trace_thunk_identity (A : Type) (message : string)
    (thunk : unit -> A) :
  (let f := @trace (unit -> A) message thunk in f tt) = thunk tt.
Proof. reflexivity. Qed.

Lemma source_order_trace_generator_run_identity (A : Type) (message : string)
    (g : G A) size seed :
  Generators.run
    (MkGen (fun size seed =>
      let f := @trace (unit -> A) message
        (fun _ : unit => Generators.run g size seed) in f tt)) size seed
  = Generators.run g size seed.
Proof. reflexivity. Qed.

Lemma source_order_trace_enumerator_run_identity (A : Type) (message : string)
    (g : E A) size :
  Enumerators.run
    (MkEnum (fun size =>
      let f := @trace (unit -> LazyList A) message
        (fun _ : unit => Enumerators.run g size) in f tt)) size
  = Enumerators.run g size.
Proof. reflexivity. Qed.

Print Assumptions source_order_trace_thunk_identity.
Print Assumptions source_order_trace_generator_run_identity.
Print Assumptions source_order_trace_enumerator_run_identity.


(* Explicit universe instantiation prevents a monomorphic trace from silently
   imposing a global upper bound on typed witness payloads. *)
Set Universe Polymorphism.
Section HighTrace.
Universes low high payload.
Constraint low < high.
Constraint high < payload.
Definition high_trace (message : string) : Type@{high} :=
  @trace@{payload} Type@{high} message Type@{low}.
Lemma high_trace_identity message : high_trace message = Type@{low}.
Proof. reflexivity. Qed.
Print Assumptions high_trace_identity.
End HighTrace.
