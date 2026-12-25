Theory hlr6_2c1cex

Ancestors hlr6_1 hlr4_18 agraph11_11 graph3_34a graph2_2 graph2_1 pred_set

(* aux for 6.2-c1: one node, no edges, over a one-element node type *)
Definition cx62_A_def:
  cx62_A = (<| V := {()} ; E := {} ; s := (\e. ()) ; t := (\e. ()) |>
            : ('e, unit) graph)
End

(* aux for 6.2-c1: the empty graph over the same types *)
Definition cx62_Z_def:
  cx62_Z = (<| V := {} ; E := {} ; s := (\e. ()) ; t := (\e. ()) |>
            : ('e, unit) graph)
End

(* aux for 6.2-c1: without a size hypothesis there is no initial pushout over an injective morphism *)
Theorem fagt_6_2_c1_aux_cex:
  wf_graph (cx62_A : ('e, unit) graph) /\
  gmor_inj cx62_A cx62_A (gmor_id (cx62_A : ('e, unit) graph)) /\
  ~(?B Cc b u c.
      is_initial_pushout (tag_cat Graphs) trg_M cx62_A cx62_A
        ((cx62_A : ('e, unit) graph),(gmor_id cx62_A,cx62_A)) B Cc b u c)
Proof
  `wf_graph (cx62_A : ('e,unit) graph) /\ wf_graph (cx62_Z : ('e,unit) graph)` by
    simp[fagt_2_1_def, cx62_A_def, cx62_Z_def] >>
  `gmor_inj cx62_A cx62_A (gmor_id (cx62_A : ('e,unit) graph))` by
    simp[fagt_2_4_inj_def, fagt_2_4_def, gmor_id_def, restrict_def, cx62_A_def] >>
  asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `A = cx62_A : ('e,unit) graph` >>
  qabbrev_tac `Z = cx62_Z : ('e,unit) graph` >>
  `A.V = {()} /\ A.E = {} /\ Z.V = {} /\ Z.E = {}` by
    simp[Abbr `A`, Abbr `Z`, cx62_A_def, cx62_Z_def] >>
  `is_gmor A A (gmor_id A)` by fs[fagt_2_4_inj_def] >>
  `!(X : ('e,unit) graph) h k. is_gmor A X h /\ is_gmor A X k ==> h = k` by
    (rw[fagt_2_4_def, gmor_component_equality, FUN_EQ_THM] >> gvs[] >>
     metis_tac[oneTheory.one]) >>
  `!(X : ('e,unit) graph) h. is_gmor Z X h <=> h = gmor_id Z` by
    (rw[fagt_2_4_def, gmor_component_equality, FUN_EQ_THM, gmor_id_def, restrict_def] >>
     metis_tac[]) >>
  `!(B : ('e,unit) graph) h. is_gmor B Z h ==> B.V = {} /\ B.E = {}` by
    (rw[fagt_2_4_def, EXTENSION] >> metis_tac[NOT_IN_EMPTY]) >>
  `~?h. is_gmor A Z h` by (rw[fagt_2_4_def] >> metis_tac[IN_SING, NOT_IN_EMPTY]) >>
  `!(X : ('e,unit) graph) h. is_gmor A X h ==> gmor_comp A h (gmor_id A) = h` by
    (rw[fagt_2_4_def, gmor_comp_def, gmor_id_def, restrict_def, gmor_component_equality,
        FUN_EQ_THM] >> rw[] >> gvs[]) >>
  `!(G : ('e,unit) graph) g f g' f'.
     G.V = {} /\ G.E = {} ==> gmor_comp G g f = gmor_comp G g' f'` by
    simp[gmor_comp_def, restrict_def] >>
  `!g f. gmor_comp Z g f = gmor_id Z` by
    simp[gmor_comp_def, gmor_id_def, restrict_def] >>
  `gmor_inj Z A (gmor_id Z) /\ is_gmor Z A (gmor_id Z) /\ is_gmor Z Z (gmor_id Z)` by
    simp[fagt_2_4_inj_def] >>
  qpat_x_assum `is_initial_pushout _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[fagt_6_1_def] >> strip_tac >>
  `?fu. u = (B,(fu,Cc)) /\ is_gmor B Cc fu` by fs[tag_cat_def, Graphs_def] >>
  `wf_graph B /\ wf_graph Cc` by fs[tag_cat_def, Graphs_def] >>
  first_assum (qspecl_then [`Z`, `Z`, `(Z,(gmor_id Z,A))`, `(Z,(gmor_id Z,Z))`,
                            `(Z,(gmor_id Z,A))`] mp_tac) >>
  impl_tac
  >- (simp[fagt_11_11_aux_6] >> simp[tag_cat_def, Graphs_def, trg_M_def] >>
      simp[fagt_2_16_def, Graphs_def] >> rpt strip_tac >>
      rpt conj_tac >- simp[gmor_comp_def, restrict_def] >>
      rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `h` >> rpt conj_tac
          >- first_assum ACCEPT_TAC
          >- (qpat_x_assum `!X h. is_gmor A X h ==> _` irule >>
              qexists_tac `X` >> first_assum ACCEPT_TAC)
          >> simp[gmor_comp_def, gmor_id_def, restrict_def]) >>
      metis_tac[]) >>
  disch_then (qx_choose_then `p1` strip_assume_tac o CONJUNCT1 o
              SIMP_RULE std_ss [EXISTS_UNIQUE_THM, LET_THM]) >>
  `B.V = {} /\ B.E = {} /\ Cc.V = {} /\ Cc.E = {}` by
    (fs[tag_cat_def, Graphs_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`Z`, `A`, `(Z,(gmor_id Z,A))`, `(Z,(gmor_id Z,A))`,
                              `(A,(gmor_id A,A))`] mp_tac) >>
  impl_tac
  >- (simp[fagt_11_11_aux_6] >> simp[tag_cat_def, Graphs_def, trg_M_def] >>
      simp[fagt_2_16_def, Graphs_def] >> rpt strip_tac >>
      `h = k` by metis_tac[] >> qpat_x_assum `h = k` SUBST_ALL_TAC >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `k` >> conj_tac >- first_assum ACCEPT_TAC >>
          qpat_x_assum `!X h. is_gmor A X h ==> _` irule >>
          qexists_tac `X` >> first_assum ACCEPT_TAC) >>
      metis_tac[]) >>
  disch_then (qx_choose_then `p2` strip_assume_tac o CONJUNCT1 o
              SIMP_RULE std_ss [EXISTS_UNIQUE_THM, LET_THM]) >>
  `?fb. FST p2 = (B,(fb,Z)) /\ is_gmor B Z fb` by fs[tag_cat_def, Graphs_def] >>
  qpat_x_assum `is_pushout _ (B,Z,Cc,A) _ _` mp_tac >>
  rewrite_tac[fagt_2_16_def] >> strip_tac >>
  first_x_assum (qspecl_then [`Z`, `(Z,(gmor_id Z,Z))`, `(Cc,(gmor_id Cc,Z))`] mp_tac) >>
  impl_tac
  >- (simp[tag_cat_def, Graphs_def] >>
      `is_gmor Cc Z (gmor_id Cc)` by simp[fagt_2_4_def, gmor_id_def, restrict_def] >>
      simp[] >>
      asm_simp_tac (srw_ss()) [gmor_comp_def, restrict_def]) >>
  simp[EXISTS_UNIQUE_THM, tag_cat_def, Graphs_def] >> metis_tac[]
QED
