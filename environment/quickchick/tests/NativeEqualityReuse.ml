(* Actual native proof probes must share positive closed-family capability,
   while remaining read-only and preserving unsupported equality boundaries. *)
open Quickchick_plugin
let run () =
  let env = Global.env () in
  let lookup name =
    let sigma,ty = Evd.fresh_global (Global.env ()) (Evd.from_env (Global.env ()))
      (Nametab.locate (Libnames.qualid_of_string ("NativeEqualityReuse." ^ name))) in
    sigma,ty in
  let probe name = let sigma,ty=lookup name in
    if not (ScheduleContext.native_eq_derivable sigma ty) then
      CErrors.user_err Pp.(str ("Native equality probe rejected " ^ name)) in
  (match Nametab.locate (Libnames.qualid_of_string "NativeEqualityReuse.Item00") with
  | Names.GlobRef.IndRef (mind,_) ->
      let mib=Environ.lookup_mind mind env in
      let kind,empty=match mib.Declarations.mind_universes with
        | Declarations.Monomorphic -> "monomorphic",true
        | Declarations.Polymorphic context -> "polymorphic",UVars.AbstractContext.is_empty context in
      Feedback.msg_notice Pp.(str (Printf.sprintf "[native-equality-universes] kind=%s empty=%b" kind empty))
  | _ -> assert false);
  ScheduleContext.reset_derived_instances ();
  Gc.full_major ();
  let before=Gc.allocated_bytes () in probe "Item00";
  let first=Gc.allocated_bytes () -. before in
  let before=Gc.allocated_bytes () in
  for i=1 to 11 do probe (Printf.sprintf "Item%02d" i) done;
  let rest=Gc.allocated_bytes () -. before in
  Feedback.msg_notice Pp.(str (Printf.sprintf
    "[native-equality-allocation] first=%.0f remaining11=%.0f ratio=%.3f" first rest (rest /. first)));
  if rest >= 4. *. first then CErrors.user_err Pp.(str "Native equality probes repeat closed mutual-family proof construction");
  let sigma,ty=lookup "Item01" in
  let sigma,list=Evd.fresh_global env sigma (Coqlib.lib_ref "core.list.type") in
  let before=Gc.allocated_bytes () in
  (match ScheduleContext.dec_eq_plan env sigma [] (EConstr.mkApp(list,[|ty|])) with
  | Some (_::_) -> () | _ -> CErrors.user_err Pp.(str "Missing actual list equality declaration plan"));
  let composite=Gc.allocated_bytes () -. before in
  Feedback.msg_notice Pp.(str (Printf.sprintf "[native-equality-composition] allocated=%.0f" composite));
  if composite >= 4. *. first then CErrors.user_err Pp.(str "List equality repeats closed-family proof construction");
  List.iter (fun name -> let sigma,ty=lookup name in
    if ScheduleContext.native_eq_derivable sigma ty then
      CErrors.user_err Pp.(str ("Unsupported native equality accepted: " ^ name))) ["FunctionField";"Indexed"];
  if Global.env () != env then CErrors.user_err Pp.(str "Native availability probe leaked declarations");
  Feedback.msg_notice Pp.(str "[native-equality-reuse] positive, container, negative, rollback PASS")
let () =
  let open Ltac_plugin.Tacentries in
  tactic_extend "coq-quickchick-native-equality-reuse" "native_equality_reuse" ~level:0
    [TyML (TyIdent ("native_equality_reuse",TyNil),
      (fun _ -> run (); Proofview.tclUNIT ()))]
