From QuickChick Require Import QuickChick.
From Coq Require Import String List.
Import ListNotations.
Open Scope string_scope.

(* A mutual family with many rules: its rule bodies are declared outside the
   recursive block and share the long constants that several rules return. *)
Inductive Reply := Value : nat -> Reply | Unmatched | Failure : string -> nat -> Reply.
Inductive Expr := Lit : nat -> Expr | Neg : Expr -> Expr | Add : Expr -> Expr -> Expr
  | If : Expr -> Expr -> Expr -> Expr | Seq : list Expr -> Expr.

Inductive Eval : Expr -> Reply -> Prop :=
| eval_lit : forall n, Eval (Lit n) (Value n)
| eval_neg : forall e r s, Eval e r -> Negate r s -> Eval (Neg e) s
| eval_add : forall a b r s, Eval a r -> First r b s -> Eval (Add a b) s
| eval_if : forall c t f r s, Eval c r -> Choose r t f s -> Eval (If c t f) s
| eval_seq : forall es r, EvalList es r -> Eval (Seq es) r
with Negate : Reply -> Reply -> Prop :=
| negate_zero : Negate (Value 0) (Value 1)
| negate_next : forall n, Negate (Value (S n)) (Value 0)
| negate_unmatched : Negate Unmatched
    (Failure "specification/expressions/evaluation.watsup: negation has no value" 12)
| negate_fail : forall s n, Negate (Failure s n) (Failure s n)
with First : Reply -> Expr -> Reply -> Prop :=
| first_value : forall n b r s, Eval b r -> Second n r s -> First (Value n) b s
| first_unmatched : forall b, First Unmatched b Unmatched
| first_fail : forall s n b, First (Failure s n) b
    (Failure "specification/expressions/evaluation.watsup: left operand failed" 27)
with Second : nat -> Reply -> Reply -> Prop :=
| second_value : forall n m, Second n (Value m) (Value (n + m))
| second_unmatched : forall n, Second n Unmatched Unmatched
| second_fail : forall n s k, Second n (Failure s k)
    (Failure "specification/expressions/evaluation.watsup: right operand failed" 28)
with Choose : Reply -> Expr -> Expr -> Reply -> Prop :=
| choose_false : forall t f r, Eval f r -> Choose (Value 0) t f r
| choose_true : forall n t f r, Eval t r -> Choose (Value (S n)) t f r
| choose_unmatched : forall t f, Choose Unmatched t f Unmatched
| choose_fail : forall s n t f, Choose (Failure s n) t f
    (Failure "specification/expressions/evaluation.watsup: left operand failed" 27)
with EvalList : list Expr -> Reply -> Prop :=
| list_nil : EvalList [] Unmatched
| list_last : forall e r, Eval e r -> EvalList [e] r
| list_next : forall e e' es r s, Eval e r -> EvalList (e' :: es) s -> EvalList (e :: e' :: es) s.

Section Derive.
Variable e : Expr.
QuickChick Derive Generator for (fun r => Eval e r).
End Derive.
