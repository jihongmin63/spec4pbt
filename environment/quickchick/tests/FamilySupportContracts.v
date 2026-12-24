From QuickChick Require Import QuickChick DerivedProofs.
(* Audit the family interfaces themselves in addition to the generated public
   certificates in the structural container regressions. *)
Check raw_list_family_monotone.
Check raw_list_family_eventually.
Check raw_pair_family_monotone.
Check raw_pair_family_eventually.
Check genSized_support_raw_diagonal.
Print Assumptions includes_list_data.
Print Assumptions data_eventually_list_nil.
Print Assumptions data_eventually_list_cons.
Print Assumptions raw_list_family_monotone.
Print Assumptions raw_list_family_eventually.
Print Assumptions raw_pair_family_monotone.
Print Assumptions raw_pair_family_eventually.
Print Assumptions genSized_support_raw_diagonal.

(* Relational dictionaries keep the provider query independent of its fuel. *)
Check genSized_relation_support.
Print Assumptions genSized_relation_support.
Check gen_relation_support.
Print Assumptions gen_relation_support.
Check includes_genSized_relation.
Print Assumptions includes_genSized_relation.
Check includes_gen_relation.
Print Assumptions includes_gen_relation.
Check cofinal_identity.
Print Assumptions cofinal_identity.
Check cofinal_succ.
Print Assumptions cofinal_succ.
Check cofinal_sub.
Print Assumptions cofinal_sub.
Check cofinal_add.
Print Assumptions cofinal_add.
Check data_eventually_raw_at.
Print Assumptions data_eventually_raw_at.
Check data_eventually_genSized_at.
Print Assumptions data_eventually_genSized_at.
Check provider_eventually_from_diagonal.
Print Assumptions provider_eventually_from_diagonal.
Check provider_eventually_at.
Print Assumptions provider_eventually_at.
