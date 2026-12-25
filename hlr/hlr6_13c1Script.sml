Theory hlr6_13c1

Ancestors hlr6_12 hlr6_9 hlr6_8c1 hlr5_5c1 hlr5_7c1 hlr5_2 hlr5_1 hlr6_1 graph3_34 graph3_34a graph3_20 agraph11_11 graph2_3b graph2_3 graph2_2 graph2_1 catA_1 pred_set list

(* aux for 6.13-c1: K = ({a,b,c,d},{x1}), the pullback object of der(t) *)
Definition e613_K_def:
  e613_K = <| V := {0n;1;2;3}; E := {0n}; s := (\e. 0n); t := (\e. 1n) |>
End

(* aux for 6.13-c1: the boundary B = ({b,d},{}) *)
Definition e613_B_def:
  e613_B = <| V := {1n;3}; E := {}; s := (\e. 0n); t := (\e. 1n) |>
End

(* aux for 6.13-c1: the context C = ({b,d},{x4 : b -> d}) *)
Definition e613_C_def:
  e613_C = <| V := {1n;3}; E := {3n};
              s := (\e. if e = 3 then 1n else 0n); t := (\e. if e = 3 then 3n else 1n) |>
End

(* aux for 6.13-c1: the two steps of t, tagged *)
Definition e613_ts_def:
  e613_ts =
    [((e57_L2,e57_L2,e57_R2,(e57_L2,(e57_incl e57_L2,e57_L2)),(e57_L2,(e57_incl e57_L2,e57_R2))),
      (e57_S,e57_S,e57_G),
      ((e57_L2,(e57_m2,e57_S)),(e57_L2,(e57_m2,e57_S)),(e57_R2,(e55_n2,e57_G)),
       (e57_S,(e57_incl e57_S,e57_S)),(e57_S,(e57_incl e57_S,e57_G))));
     ((e57_L4,e57_K4,e57_K4,(e57_K4,(e57_incl e57_K4,e57_L4)),(e57_K4,(e57_incl e57_K4,e57_K4))),
      (e57_G,e57_D4,e57_D4),
      ((e57_L4,(e57_m4,e57_G)),(e57_K4,(e57_incl e57_K4,e57_D4)),(e57_K4,(e57_incl e57_K4,e57_D4)),
       (e57_D4,(e57_incl e57_D4,e57_G)),(e57_D4,(e57_incl e57_D4,e57_D4))))]
End

(* aux for 6.13-c1: the graph facts used below *)
Theorem e613_wf:
  wf_graph e57_S /\ wf_graph e68_S /\ wf_graph e57_G /\ wf_graph e57_D4 /\
  wf_graph e613_K /\ wf_graph e613_B /\ wf_graph e57_L2 /\ wf_graph e57_R2 /\
  wf_graph e57_L4 /\ wf_graph e57_K4
Proof
  simp[fagt_2_1_def, e57_S_def, e68_S_def, e57_G_def, e57_D4_def, e613_K_def,
       e613_B_def, e57_L2_def, e57_R2_def, e57_L4_def, e57_K4_def]
QED

(* aux for 6.13-c1: the derived span of t is S <- K -> H with inclusions *)
Theorem e613_span:
  derived_span (tag_cat Graphs) (tag_mono Graphs) e613_ts e57_S e613_K e57_D4
    (e613_K,(e57_incl e613_K,e57_S)) (e613_K,(e57_incl e613_K,e57_D4))
Proof
  `!(A : (num,num) graph) B f. wf_graph A /\ wf_graph B ==>
      (mono Graphs A B f <=> gmor_inj A B f)` by metis_tac[fagt_2_15_aux_16] >>
  `is_direct_trans (tag_cat Graphs) (tag_mono Graphs)
     (e57_L2,e57_L2,e57_R2,(e57_L2,(e57_incl e57_L2,e57_L2)),(e57_L2,(e57_incl e57_L2,e57_R2)))
     (e57_S,e57_S,e57_G)
     ((e57_L2,(e57_m2,e57_S)),(e57_L2,(e57_m2,e57_S)),(e57_R2,(e55_n2,e57_G)),
      (e57_S,(e57_incl e57_S,e57_S)),(e57_S,(e57_incl e57_S,e57_G)))` by
    (simp[fagt_3_20_aux_3, mono_dpo_def, e613_wf] >>
     assume_tac e55_dt1 >> fs[fagt_5_2_def] >>
     simp[fagt_2_4_inj_def, fagt_2_4_def, e57_L2_def, e57_R2_def, e57_incl_def]) >>
  `is_direct_trans (tag_cat Graphs) (tag_mono Graphs)
     (e57_L4,e57_K4,e57_K4,(e57_K4,(e57_incl e57_K4,e57_L4)),(e57_K4,(e57_incl e57_K4,e57_K4)))
     (e57_G,e57_D4,e57_D4)
     ((e57_L4,(e57_m4,e57_G)),(e57_K4,(e57_incl e57_K4,e57_D4)),(e57_K4,(e57_incl e57_K4,e57_D4)),
      (e57_D4,(e57_incl e57_D4,e57_G)),(e57_D4,(e57_incl e57_D4,e57_D4)))` by
    (simp[fagt_3_20_aux_3, mono_dpo_def, e613_wf] >>
     assume_tac e55_dt2 >> fs[fagt_5_2_def] >>
     simp[fagt_2_4_inj_def, fagt_2_4_def, e57_L4_def, e57_K4_def, e57_incl_def]) >>
  rewrite_tac[e613_ts_def] >>
  qpat_assum `is_direct_trans _ _ (e57_L2,_) _ _`
    (assume_tac o MATCH_MP (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules)))) >>
  `is_pullback (tag_cat Graphs) (e613_K,e57_D4,e57_S,e57_G)
     ((e57_S,(e57_incl e57_S,e57_G)),(e57_D4,(e57_incl e57_D4,e57_G)))
     ((e613_K,(e57_incl e613_K,e57_D4)),(e613_K,(e57_incl e613_K,e57_S)))` by
    (rewrite_tac[fagt_11_11_aux_7] >> irule fagt_2_25_c1_aux_gpb >>
     simp[e613_wf, fagt_2_4_def, gmor_comp_def, restrict_def, FUN_EQ_THM,
          graph2_1Theory.gmor_component_equality, EXISTS_UNIQUE_THM,
          e57_S_def, e57_G_def, e57_D4_def, e613_K_def, e57_incl_def] >>
     rw[] >> fs[]) >>
  `[((e57_L2,e57_L2,e57_R2,(e57_L2,(e57_incl e57_L2,e57_L2)),(e57_L2,(e57_incl e57_L2,e57_R2))),
      (e57_S,e57_S,e57_G),
      ((e57_L2,(e57_m2,e57_S)),(e57_L2,(e57_m2,e57_S)),(e57_R2,(e55_n2,e57_G)),
       (e57_S,(e57_incl e57_S,e57_S)),(e57_S,(e57_incl e57_S,e57_G))));
     ((e57_L4,e57_K4,e57_K4,(e57_K4,(e57_incl e57_K4,e57_L4)),(e57_K4,(e57_incl e57_K4,e57_K4))),
      (e57_G,e57_D4,e57_D4),
      ((e57_L4,(e57_m4,e57_G)),(e57_K4,(e57_incl e57_K4,e57_D4)),(e57_K4,(e57_incl e57_K4,e57_D4)),
       (e57_D4,(e57_incl e57_D4,e57_G)),(e57_D4,(e57_incl e57_D4,e57_D4))))] =
    SNOC ((e57_L4,e57_K4,e57_K4,(e57_K4,(e57_incl e57_K4,e57_L4)),(e57_K4,(e57_incl e57_K4,e57_K4))),
      (e57_G,e57_D4,e57_D4),
      ((e57_L4,(e57_m4,e57_G)),(e57_K4,(e57_incl e57_K4,e57_D4)),(e57_K4,(e57_incl e57_K4,e57_D4)),
       (e57_D4,(e57_incl e57_D4,e57_G)),(e57_D4,(e57_incl e57_D4,e57_D4))))
    [((e57_L2,e57_L2,e57_R2,(e57_L2,(e57_incl e57_L2,e57_L2)),(e57_L2,(e57_incl e57_L2,e57_R2))),
      (e57_S,e57_S,e57_G),
      ((e57_L2,(e57_m2,e57_S)),(e57_L2,(e57_m2,e57_S)),(e57_R2,(e55_n2,e57_G)),
       (e57_S,(e57_incl e57_S,e57_S)),(e57_S,(e57_incl e57_S,e57_G))))]` by
    rewrite_tac[SNOC] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `is_direct_trans _ _ (e57_L4,_) _ _` mp_tac >>
  qpat_x_assum `derived_span _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >> rpt strip_tac >>
  drule_all (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  `!(A : (num,num) graph) B Cc g f. (tag_cat Graphs).comp A B Cc g f =
      (A,(gmor_comp A (FST (SND g)) (FST (SND f)),Cc))` by
    simp[fagt_11_11_aux_1, Graphs_def] >>
  `gmor_comp e613_K (e57_incl e57_S) (e57_incl e613_K) = e57_incl e613_K /\
   gmor_comp e613_K (e57_incl e57_D4) (e57_incl e613_K) = e57_incl e613_K` by
    simp[gmor_comp_def, restrict_def, FUN_EQ_THM, graph2_1Theory.gmor_component_equality,
         e57_S_def, e57_D4_def, e613_K_def, e57_incl_def] >>
  asm_simp_tac std_ss []
QED

(* aux for 6.13-c1: the boundary and context of k : S -> S' are B and C *)
Theorem e613_bd:
  gbd e57_S e68_S (e57_incl e57_S) = e613_B /\
  gctx e57_S e68_S (e57_incl e57_S) = e613_C /\
  gmor_id e613_B = e57_incl e613_B /\ gmor_id e613_C = e57_incl e613_C /\
  gbu e57_S e68_S (e57_incl e57_S) = e57_incl e613_B
Proof
  `e57_S.V = {0;1;2;3} /\ e57_S.E = {0;1} /\ e68_S.E = {0;1;3} /\
   e57_S.s = (\e. 0) /\ e57_S.t = (\e. 1) /\
   e68_S.s = (\e. if e = 3 then 1 else 0) /\ e68_S.t = (\e. if e = 3 then 3 else 1) /\
   (!x. x IN {0n;1} ==> (e57_incl e57_S).fE x = x) /\
   (!x. x IN {0n;1;2;3} ==> (e57_incl e57_S).fV x = x)` by
    simp[e57_S_def, e68_S_def, e57_incl_def] >>
  `gbd e57_S e68_S (e57_incl e57_S) = e613_B` by
    (rewrite_tac[gbd_def, e613_B_def] >>
     simp_tac (srw_ss()) [graph_component_equality] >>
     `(e57_incl e57_S).fE 0 = 0 /\ (e57_incl e57_S).fE 1 = 1 /\
      (e57_incl e57_S).fV 0 = 0 /\ (e57_incl e57_S).fV 1 = 1 /\
      (e57_incl e57_S).fV 2 = 2 /\ (e57_incl e57_S).fV 3 = 3` by
       simp[e57_incl_def, e57_S_def] >>
     rpt conj_tac >| [all_tac, simp[FUN_EQ_THM, e57_S_def], simp[FUN_EQ_THM, e57_S_def]] >>
     simp_tac std_ss [EXTENSION, GSPECIFICATION] >> gen_tac >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
     eq_tac >> strip_tac
     >- (`e <> 0 /\ e <> 1` by metis_tac[] >> fs[] >> rfs[] >> rw[] >> fs[] >> rfs[])
     >> rw[] >> fs[] >> qexists_tac `3` >> simp[] >> rpt strip_tac >> rw[] >> fs[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (simp[gctx_def, e613_B_def, e613_C_def, e57_S_def, e68_S_def, e57_incl_def, EXTENSION] >>
      rw[] >> eq_tac >> rw[] >> fs[] >>
      TRY (qexists_tac `1` >> simp[] >> NO_TAC) >>
      TRY (qexists_tac `3` >> simp[] >> NO_TAC) >>
      Cases_on `x = 0` >> fs[] >> Cases_on `x = 1` >> fs[] >>
      Cases_on `x = 2` >> fs[] >> Cases_on `x = 3` >> fs[] >> metis_tac[])
  >> simp[gmor_id_def, gbu_def, restrict_def, e57_incl_def, e613_B_def, e613_C_def,
          graph2_1Theory.gmor_component_equality, FUN_EQ_THM] >>
  rw[] >> fs[e57_S_def]
QED

(* Claim 6.13-c1 p132 l43 | deps: Def 6.12, Ex 6.8, Ex 6.11, Ex 6.2, Def 6.1 | proof: own *)
Theorem fagt_6_13_c1:
  is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) e57_S e68_S
    (e57_S,(e57_incl e57_S,e68_S)) e613_B e613_C
    (e613_B,(e57_incl e613_B,e57_S)) (e613_B,(e57_incl e613_B,e613_C))
    (e613_C,(e57_incl e613_C,e68_S)) /\
  (e613_B,(e57_incl e613_B,e613_K)) IN (tag_cat Graphs).hom e613_B e613_K /\
  (e613_B,(e57_incl e613_B,e613_K)) IN tag_mono Graphs /\
  (tag_cat Graphs).comp e613_B e613_K e57_S (e613_K,(e57_incl e613_K,e57_S))
    (e613_B,(e57_incl e613_B,e613_K)) = (e613_B,(e57_incl e613_B,e57_S)) /\
  is_consistent (tag_cat Graphs) (tag_mono Graphs) e613_ts e57_S e613_K e57_D4
    (e613_K,(e57_incl e613_K,e57_S)) (e613_K,(e57_incl e613_K,e57_D4))
    e68_S (e57_S,(e57_incl e57_S,e68_S))
Proof
  `gmor_inj e57_S e68_S (e57_incl e57_S) /\ gmor_inj e613_B e613_K (e57_incl e613_B)` by
    simp[fagt_2_4_inj_def, fagt_2_4_def, e57_S_def, e68_S_def, e613_B_def, e613_K_def,
         e57_incl_def] >>
  `wf_graph e68_S /\ wf_graph e57_S /\ wf_graph e613_B /\ wf_graph e613_K` by
    simp[e613_wf] >>
  `mono Graphs e57_S e68_S (e57_incl e57_S) /\ mono Graphs e613_B e613_K (e57_incl e613_B)` by
    (rpt strip_tac >> irule (iffRL fagt_2_15_aux_16) >> asm_rewrite_tac[e613_wf] >>
     simp[fagt_2_1_def, e613_B_def, e613_K_def, e68_S_def, e57_S_def]) >>
  `is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) e57_S e68_S
     (e57_S,(e57_incl e57_S,e68_S)) e613_B e613_C
     (e613_B,(e57_incl e613_B,e57_S)) (e613_B,(e57_incl e613_B,e613_C))
     (e613_C,(e57_incl e613_C,e68_S))` by
    (mp_tac (MATCH_MP fagt_3_34_aux_11 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)) >>
     disch_then (qspecl_then [`e57_S`,`e68_S`,`e57_incl e57_S`] mp_tac) >>
     asm_rewrite_tac[e613_bd]) >>
  `(e613_B,(e57_incl e613_B,e613_K)) IN (tag_cat Graphs).hom e613_B e613_K /\
   (e613_B,(e57_incl e613_B,e613_K)) IN tag_mono Graphs` by
    (simp[fagt_11_11_aux_1, tag_mono_def] >> simp[Graphs_def] >>
     fs[fagt_2_4_inj_def]) >>
  `(tag_cat Graphs).comp e613_B e613_K e57_S (e613_K,(e57_incl e613_K,e57_S))
     (e613_B,(e57_incl e613_B,e613_K)) = (e613_B,(e57_incl e613_B,e57_S))` by
    (simp[fagt_11_11_aux_1, Graphs_def, gmor_comp_def, restrict_def, e57_incl_def,
          graph2_1Theory.gmor_component_equality, FUN_EQ_THM, e613_B_def, e613_K_def] >>
     rw[] >> fs[]) >>
  `(e57_S,(e57_incl e57_S,e68_S)) IN (tag_cat Graphs).hom e57_S e68_S /\
   e68_S IN (tag_cat Graphs).obj` by
    (simp[fagt_11_11_aux_1, Graphs_def] >> fs[fagt_2_4_inj_def]) >>
  asm_rewrite_tac[fagt_6_12_def, e613_span] >>
  qexistsl_tac [`e613_B`,`e613_C`,`(e613_B,(e57_incl e613_B,e57_S))`,
                   `(e613_B,(e57_incl e613_B,e613_C))`,`(e613_C,(e57_incl e613_C,e68_S))`,
                   `(e613_B,(e57_incl e613_B,e613_K))`] >>
  asm_rewrite_tac[]
QED
