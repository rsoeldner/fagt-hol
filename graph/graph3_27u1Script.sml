Theory graph3_27u1

Ancestors hlr6_12 hlr6_9 hlr6_7 hlr6_1 graph3_20 agraph11_11 graph2_3 graph2_2 catA_1 pred_set

(* Def 3.27-u1 p56 l3 | deps: Def 3.2, Def 6.7 | proof: book *)
Definition fagt_3_27_u1_def:
  g_extension_diagram ps G0 G0' k0 Gn Gn' kn <=>
    is_extension_diagram (tag_cat Graphs) (tag_mono Graphs) ps G0 G0' k0 Gn Gn' kn
End

(* Def 3.27-u1 p56 l20 | deps: Def 3.9, Def 6.1 | proof: book *)
Definition fagt_3_27_u1_boundary_def:
  g_boundary_context G0 G0' k0 B Cc b0 u c <=>
    is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) G0 G0' k0 B Cc b0 u c
End

(* Def 3.27-u1 p56 l25 | deps: Def 6.9, Def 6.12 | proof: book *)
Definition fagt_3_27_u1_consistent_def:
  g_consistent ts G0 D Gn d0 dn G0' k0 <=>
    is_consistent (tag_cat Graphs) (tag_mono Graphs) ts G0 D Gn d0 dn G0' k0
End

(* Def 3.27-u1 p56 l3 | deps: Def 3.2, Def 6.7 | proof: book *)
Definition fagt_3_27_u1_typed_def:
  tg_extension_diagram TG ps G0 G0' k0 Gn Gn' kn <=>
    is_extension_diagram (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      ps G0 G0' k0 Gn Gn' kn
End

(* Def 3.27-u1 p56 l20 | deps: Def 3.9, Def 6.1 | proof: book *)
Definition fagt_3_27_u1_tboundary_def:
  tg_boundary_context TG G0 G0' k0 B Cc b0 u c <=>
    is_initial_pushout (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      G0 G0' k0 B Cc b0 u c
End

(* Def 3.27-u1 p56 l25 | deps: Def 6.9, Def 6.12 | proof: book *)
Definition fagt_3_27_u1_tconsistent_def:
  tg_consistent TG ts G0 D Gn d0 dn G0' k0 <=>
    is_consistent (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      ts G0 D Gn d0 dn G0' k0
End
