From Coq Require Import NArith.
Definition error_abort_model (s : FreshState) (e : ExternalEvent N) (t : FreshState) :=
  (e, t) = (ExternalThrown (Abort "" "abort"), s).
Definition error_miss_model (s : FreshState) (e : ExternalEvent N) (t : FreshState) :=
  (e, t) = (ExternalThrown PublicUnmatch, s).
