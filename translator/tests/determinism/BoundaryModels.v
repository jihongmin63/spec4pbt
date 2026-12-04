From Coq Require Import NArith.
Open Scope N_scope.

Definition consume (s : FreshState) : FreshState := {| next_fresh := S (next_fresh s) |}.
Definition returned_miss_model s (e : ExternalEvent N) t :=
  e = ExternalReturned (PublicFail PublicUnmatch) /\ t = consume s.
Definition returned_abort_model s (e : ExternalEvent N) t :=
  e = ExternalReturned (PublicFail (Abort "stub" "abort")) /\ t = consume s.
Definition thrown_miss_model s (e : ExternalEvent N) t :=
  e = ExternalThrown PublicUnmatch /\ t = consume s.
Definition host_model s (e : ExternalEvent N) t :=
  e = ExternalHost {| host_kind := HostInvalidArgument; host_location := "stub"; host_detail := "host" |} /\ t = consume s.
Definition callback_model (run : FreshState -> EvalResult N -> FreshState -> Prop) s (e : ExternalEvent N) t :=
  exists o, run s o t /\ e = adapt_callback (callback_result (observe_api o)).
Definition echo_model (A : Type) (_ : ValueOps A) (v : A) (s : FreshState) (e : ExternalEvent A) (t : FreshState) :=
 e = ExternalReturned (PublicPass v) /\ t = s.
