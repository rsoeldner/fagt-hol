Theory hlr6_11u1

Ancestors hlr6_13c1 hlr5_7c1 hlr6_9 graph3_20 agraph11_11 graph2_3b graph2_3 graph2_2 graph2_1 catA_1 pred_set list

(* Constr 6.11-u1 p132 l3 | deps: Def 6.9 | proof: book *)
Definition fagt_6_11_u1_def:
  fagt_6_11_u1 =
    ((e57_S, e57_S, e57_G, e57_D4, e57_D4, e613_K),
     (* f : D -> S, g : D -> G, f' : D' -> G, g' : D' -> H *)
     (e57_S,(e57_incl e57_S,e57_S)), (e57_S,(e57_incl e57_S,e57_G)),
     (e57_D4,(e57_incl e57_D4,e57_G)), (e57_D4,(e57_incl e57_D4,e57_D4)),
     (* k1 : K -> D, k2 : K -> D' *)
     (e613_K,(e57_incl e613_K,e57_S)), (e613_K,(e57_incl e613_K,e57_D4)))
End

(* aux for 6.11-u1: (P) is a pullback of g and f' with pullback object K *)
Theorem fagt_6_11_u1_aux_pb:
  is_pullback (tag_cat Graphs) (e613_K,e57_D4,e57_S,e57_G)
    ((e57_S,(e57_incl e57_S,e57_G)),(e57_D4,(e57_incl e57_D4,e57_G)))
    ((e613_K,(e57_incl e613_K,e57_D4)),(e613_K,(e57_incl e613_K,e57_S)))
Proof
  rewrite_tac[fagt_11_11_aux_7] >> irule fagt_2_25_c1_aux_gpb >>
  simp[e613_wf, fagt_2_4_def, gmor_comp_def, restrict_def, FUN_EQ_THM,
       graph2_1Theory.gmor_component_equality, EXISTS_UNIQUE_THM,
       e57_S_def, e57_G_def, e57_D4_def, e613_K_def, e57_incl_def] >>
  rw[] >> fs[]
QED

(* Constr 6.11-u1 p132 l3 | deps: Def 6.9 | proof: book *)
Theorem fagt_6_11_u1_span:
  is_pullback (tag_cat Graphs) (e613_K,e57_D4,e57_S,e57_G)
    ((e57_S,(e57_incl e57_S,e57_G)),(e57_D4,(e57_incl e57_D4,e57_G)))
    ((e613_K,(e57_incl e613_K,e57_D4)),(e613_K,(e57_incl e613_K,e57_S))) /\
  derived_span (tag_cat Graphs) (tag_mono Graphs) e613_ts e57_S e613_K e57_D4
    ((tag_cat Graphs).comp e613_K e57_S e57_S
       (e57_S,(e57_incl e57_S,e57_S)) (e613_K,(e57_incl e613_K,e57_S)))
    ((tag_cat Graphs).comp e613_K e57_D4 e57_D4
       (e57_D4,(e57_incl e57_D4,e57_D4)) (e613_K,(e57_incl e613_K,e57_D4)))
Proof
  rewrite_tac[fagt_6_11_u1_aux_pb] >>
  `!(A : (num,num) graph) B Cc g f. (tag_cat Graphs).comp A B Cc g f =
      (A,(gmor_comp A (FST (SND g)) (FST (SND f)),Cc))` by
    simp[fagt_11_11_aux_1, Graphs_def] >>
  `gmor_comp e613_K (e57_incl e57_S) (e57_incl e613_K) = e57_incl e613_K /\
   gmor_comp e613_K (e57_incl e57_D4) (e57_incl e613_K) = e57_incl e613_K` by
    simp[gmor_comp_def, restrict_def, FUN_EQ_THM, graph2_1Theory.gmor_component_equality,
         e57_S_def, e57_D4_def, e613_K_def, e57_incl_def] >>
  asm_simp_tac std_ss [e613_span]
QED
