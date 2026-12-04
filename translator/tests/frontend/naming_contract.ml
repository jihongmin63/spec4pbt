(* Names are observable Coq API; expectations do not use the naming helper. *)
let () =
  List.iter (fun profile ->
    List.iter (fun (source, expected) ->
      let actual = Context.generated_name {Coq_ir.name=profile} "dec" source in
      if actual <> expected then failwith (source ^ ": " ^ actual ^ " <> " ^ expected))
      ["Mixed_case_", "Mixed_case_"; "a'", "a'"; "a_x27_", "a_x27_";
       "match", "coq_match"; "Type", "coq_Type"; "SProp", "coq_SProp"; "a-b", "a_x2d_b";
       "9start", "coq_9start"; "_", "coq__"])
    ["p4"; "wasm"; "candidate_v001"];
  print_endline "callable identifier contracts passed"

let () =
  let open Coq_ir in
  let parameter = Naming.parameter "A" in
  List.iter (fun (typ, expected) -> assert (Naming.type_token typ = expected))
    [List (Option Nat), "list_option_N_end_end";
     Option (List Nat), "option_list_N_end_end";
     Product [Nat; Int], "product_N_and_Z_end";
     Named ("type_box", [Nat]), "type_box_of_N_end";
     Named ("type_box", [Int]), "type_box_of_Z_end";
     Type_parameter parameter, "A";
     Function_ref {parameters=[parameter]; inputs=[Type_parameter parameter];
                   output=Type_parameter parameter}, "function_A_from_A_to_A_end"];
  print_endline "structural type token contracts passed"

let () =
  assert (Naming.scoped_names ~reserved:["property_paths_0"]
    ["path", "property_paths_0"; "first", "a_x2d_b"; "second", "a_x2d_b"] =
    ["path", "property_paths_0_1"; "first", "a_x2d_b"; "second", "a_x2d_b_1"])
