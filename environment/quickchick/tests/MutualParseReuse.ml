(* Allocation control: querying every member must reuse a parsed mutual family.
   This measures actual parser work, without a wall-clock or cache-layout test. *)
open Quickchick_plugin
let run () =
  let lookup i =
    let name = Libnames.qualid_of_string (Printf.sprintf "MutualParseReuse.Node%02d" i) in
    RelationInfo.ty_ctr_to_rocq_relation (RocqRelation.global_reference (Nametab.locate name)) in
  RelationInfo.rocq_relation_memo := RelationInfo.TyCtrMap.empty;
  Gc.full_major ();
  let before = Gc.allocated_bytes () in
  ignore (lookup 0);
  let first = Gc.allocated_bytes () -. before in
  let before = Gc.allocated_bytes () in
  for i = 1 to 23 do ignore (lookup i) done;
  let rest = Gc.allocated_bytes () -. before in
  Feedback.msg_notice Pp.(str (Printf.sprintf
    "[mutual-parse-allocation] first=%.0f remaining23=%.0f ratio=%.3f" first rest (rest /. first)));
  if rest >= 4. *. first then
    CErrors.user_err Pp.(str "Mutual metadata queries repeat whole-family parsing")

let () =
  let open Ltac_plugin.Tacentries in
  tactic_extend "coq-quickchick-mutual-parse-reuse" "mutual_parse_reuse" ~level:0
    [TyML (TyIdent ("mutual_parse_reuse",TyNil),
      (fun _ -> run (); Proofview.tclUNIT ()))]
