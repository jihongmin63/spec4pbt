From Coq Require Import String List.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Record FreshState := { next_fresh : nat }.
Record PathId := { path_name : string; path_location : string }.
Inductive InternalCause :=
| InternalFailure : string -> string -> InternalCause
| Nondeterminism : PathId -> PathId -> InternalCause.
Inductive PublicFailure := Abort : string -> string -> PublicFailure | PublicUnmatch.
Inductive HostErrorKind := HostConversion | HostInvalidArgument | HostAssertion | HostTypeError | HostFailure | NumericTrap | BuiltinException.
Record HostCause := { host_kind : HostErrorKind; host_location : string; host_detail : string }.
Inductive ExecutionError :=
| InternalErr : InternalCause -> ExecutionError
| ExternalRaised : PublicFailure -> ExecutionError
| HostRaised : HostCause -> ExecutionError.
(* Categories used by the raw Wasm helpers before their native catch boundaries. *)
Inductive ErrorKind := ALAbort | ExternalAbort | StructureError | HostKind : HostErrorKind -> ErrorKind.
Definition primitive_error (kind : ErrorKind) (detail : string) : ExecutionError :=
  match kind with
  | ALAbort | StructureError => InternalErr (InternalFailure "" detail)
  | ExternalAbort => HostRaised {| host_kind := BuiltinException; host_location := ""; host_detail := detail |}
  | HostKind k => HostRaised {| host_kind := k; host_location := ""; host_detail := detail |}
  end.
Definition error_at (location : string) (e : ExecutionError) : ExecutionError :=
 match e with
 | InternalErr (InternalFailure _ detail) => InternalErr (InternalFailure location detail)
 | HostRaised h => HostRaised {| host_kind := host_kind h; host_location := location; host_detail := host_detail h |}
 | other => other
 end.
(* The Testing Theorems tactic cannot reify a universe-polymorphic EvalResult
   premise: it emits an undeclared universe for even a concrete EvalResult nat.
   EvalResult has no need for universe polymorphism; keep the rest of this runtime
   polymorphic for builtin Action results. *)
Unset Universe Polymorphism.
Inductive EvalResult (A : Type) :=
| Success : A -> EvalResult A
| Unmatch : EvalResult A
| Error : ExecutionError -> EvalResult A.
Arguments Success {A} _.
Arguments Unmatch {A}.
Arguments Error {A} _.
Set Universe Polymorphism.

Inductive PublicResult (A : Type) :=
| PublicPass : A -> PublicResult A
| PublicFail : PublicFailure -> PublicResult A
| PublicHost : HostCause -> PublicResult A.
Arguments PublicPass {A} _.
Arguments PublicFail {A} _.
Arguments PublicHost {A} _.
Definition observe_api {A} (o : EvalResult A) : PublicResult A :=
 match o with
 | Success v => PublicPass v | Unmatch => PublicFail PublicUnmatch
 | Error (InternalErr _) => PublicFail PublicUnmatch
 | Error (ExternalRaised f) => PublicFail f
 | Error (HostRaised h) => PublicHost h
 end.
Inductive ExternalEvent (A : Type) :=
| ExternalReturned : PublicResult A -> ExternalEvent A
| ExternalThrown : PublicFailure -> ExternalEvent A
| ExternalHost : HostCause -> ExternalEvent A.
Arguments ExternalReturned {A} _.
Arguments ExternalThrown {A} _.
Arguments ExternalHost {A} _.
Definition import_external {A} (e : ExternalEvent A) : EvalResult A :=
 match e with
 | ExternalReturned (PublicPass v) => Success v
 | ExternalReturned (PublicFail PublicUnmatch) => Unmatch
 | ExternalReturned (PublicFail f) | ExternalThrown f => Error (ExternalRaised f)
 | ExternalReturned (PublicHost h) | ExternalHost h => Error (HostRaised h)
 end.
Definition callback_result {A} (p : PublicResult A) : ExternalEvent A :=
 match p with PublicPass v => ExternalReturned (PublicPass v)
 | PublicFail f => ExternalThrown f | PublicHost h => ExternalHost h end.
Definition adapt_callback {A} (e : ExternalEvent A) : ExternalEvent A :=
 match e with ExternalThrown f => ExternalReturned (PublicFail f) | other => other end.

(* Builtin results still use Action; direct relations inspect its Return and
   error constructors. *)
Inductive Action (Call : Type -> Type) : Type -> Type :=
| Return : forall A, A -> Action Call A
| Invoke : forall A, Call A -> Action Call A
| Bind : forall A B, Action Call A -> (A -> Action Call B) -> Action Call B
| OrElse : forall A, Action Call A -> Action Call A -> Action Call A
| Unmatched : forall A, Action Call A
| Raise : forall A, ExecutionError -> Action Call A
| Fresh : Action Call nat
| Choose : forall A, Action Call A
| Negate : forall A, Action Call A -> Action Call unit.
Arguments Return {Call A} _.
Arguments Invoke {Call A} _.
Arguments Bind {Call A B} _ _.
Arguments OrElse {Call A} _ _.
Arguments Unmatched {Call A}.
Arguments Raise {Call A} _.
Arguments Fresh {Call}.
Arguments Choose {Call A}.
Arguments Negate {Call A} _.

(* An unbound external has no evidence. Logs and arbitrary chosen values cannot
   construct an execution. Concrete bindings provide checked model premises. *)
Inductive UnboundExternal (I O : Type) (name : string) (input : I) :
  FreshState -> ExternalEvent O -> FreshState -> Prop := .
