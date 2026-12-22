Theory graph3_19c2

Ancestors graph3_17c2 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_6u1 graph3_2 graph2_2 graph2_1

(* Claim 3.19-c2 p50 l40 | deps: Fact 3.18, Ex 3.17, Claim 3.17-c2 | proof: own *)
Theorem fagt_3_19_c2:
  ?i j.
    is_gmor en_R e6_D i /\ i.fV 0 = 1 /\ gmor_comp en_R e6_f i = e5_n /\
    is_gmor sf_L e5_D j /\ j.fV 0 = 0 /\ gmor_comp sf_L e5_g j = e6_m
Proof
  qexistsl_tac [`e5_n`, `e6_m`] >>
  rpt conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_def, en_R_def, e6_D_def, e5_n_def, t1_H_def, sf_H_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[])
  >- simp[e5_n_def]
  >- (simp[gmor_comp_def, gmor_component_equality] >> conj_tac >>
      PURE_REWRITE_TAC[FUN_EQ_THM, restrict_def, en_R_def, e6_f_def, e5_n_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      gen_tac >> rpt (IF_CASES_TAC >> ASM_SIMP_TAC (srw_ss()) []) >> fs[])
  >- (PURE_REWRITE_TAC[fagt_2_4_def, sf_L_def, e5_D_def, e6_m_def, t1_H_def, sf_H_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> rw[])
  >- simp[e6_m_def]
  >- (simp[gmor_comp_def, gmor_component_equality] >> conj_tac >>
      PURE_REWRITE_TAC[FUN_EQ_THM, restrict_def, sf_L_def, e5_g_def, e6_m_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      gen_tac >> rpt (IF_CASES_TAC >> ASM_SIMP_TAC (srw_ss()) []) >> fs[])
QED
