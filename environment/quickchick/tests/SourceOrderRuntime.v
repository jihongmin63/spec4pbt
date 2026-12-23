From QuickChick Require Import QuickChick.
From Followup Require Import SourceOrder.

(* SourceOrder.v must be compiled with QC_SOURCE_ORDER_RUNTIME_TRACE=1.
   These execute its actual public derived instances. No input declaration or
   generator implementation is replaced. One successful test per fixture is
   sufficient to observe the successful branch; this is execution evidence,
   not generator soundness/completeness evidence. *)

QuickChickWith (updMaxSuccess stdArgs 1)
  (forAllMaybe (MkGen (fun n r => run (@arbitrarySizeST _ (fun '(x, y) => Width.Ordered x y) _ 5) n r))
    (fun '(x, y) =>
       match @decOpt (Width.Ordered x y) _ 5 with
       | Some true => true | _ => false end)).

QuickChickWith (updMaxSuccess stdArgs 1)
  (forAllMaybe (MkGen (fun n r => run (@arbitrarySizeST _ (fun '(x, y) => Interleave.Ordered x y) _ 5) n r))
    (fun '(x, y) =>
       match @decOpt (Interleave.Ordered x y) _ 5 with
       | Some true => true | _ => false end)).

QuickChickWith (updMaxSuccess stdArgs 1)
  (forAllMaybe (MkGen (fun n r => run (@arbitrarySizeST _ (fun x => Eager.Ordered x) _ 5) n r))
    (fun _ => true)).

QuickChickWith (updMaxSuccess stdArgs 1)
  (forAllMaybe (MkGen (fun n r => run (@arbitrarySizeST _ (fun x => Duplicate.Ordered x) _ 5) n r))
    (fun _ => true)).

QuickChickWith (updMaxSuccess stdArgs 1)
  (forAllMaybe (MkGen (fun n r => run (@arbitrarySizeST _ (fun '(x, y) => Child.Outer x y) _ 5) n r))
    (fun '(x, y) =>
       match @decOpt (Child.Outer x y) _ 5 with
       | Some true => true | _ => false end)).
