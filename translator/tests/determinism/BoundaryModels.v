From Coq Require Import NArith.
Open Scope N_scope.

Definition consume (s : State) : State := {| next_fresh := S (next_fresh s) |}.
Definition returned_miss_model s (e : ExternalEvent N) t :=
  e = ExternalReturned (PublicFail PublicUnmatch) /\ t = consume s.
Definition returned_abort_model s (e : ExternalEvent N) t :=
  e = ExternalReturned (PublicFail (Abort "stub" "abort")) /\ t = consume s.
Definition thrown_miss_model s (e : ExternalEvent N) t :=
  e = ExternalThrown PublicUnmatch /\ t = consume s.
Definition host_model s (e : ExternalEvent N) t :=
  e = ExternalHost {| host_kind := HostInvalidArgument; host_location := "stub"; host_detail := "host" |} /\ t = consume s.
Definition callback_model (run : State -> Outcome N -> State -> Prop) s (e : ExternalEvent N) t :=
  exists o, run s o t /\ e = adapt_callback (callback_result (observe_api o)).
Definition echo_model (A : Type) (_ : ValueOps A) (v : A) (s : State) (e : ExternalEvent A) (t : State) :=
 e = ExternalReturned (PublicPass v) /\ t = s.
