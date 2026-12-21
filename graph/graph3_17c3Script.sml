Theory graph3_17c3

Ancestors graph3_16u1 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* Claim 3.17-c3 p49 l22 | deps: Def 3.15, Rem 3.16, Constr 3.6-u1, Claim 3.6-c3, Claim 3.6-c4 | proof: own *)
Theorem fagt_3_17_c3:
  tsequential_dependent ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r t1_m t1_D t1_tD t1_k t1_f t1_H t1_tH t1_n t1_g
Proof
  simp[fagt_3_16_u1_tsequential_def, fagt_3_6_c3, fagt_3_6_c4] >>
  simp[fagt_3_15_tsequential_def, fagt_3_6_c3, fagt_3_6_c4] >>
  simp[pred_setTheory.SUBSET_DEF] >>
  disj2_tac >> disj2_tac >> qexists_tac `3` >>
  PURE_REWRITE_TAC[sf_R_def, sf_K_def, sf_r_def, st1_L_def, st1_K_def, st1_l_def, sf_n_def, t1_m_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
                       pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  conj_tac
  >- (conj_tac >> qexists_tac `1` >> simp[])
  >- (rpt strip_tac >> Cases_on `x'' = 0` >> Cases_on `x'' = 3` >> gvs[] >>
      Cases_on `x' = 0` >> Cases_on `x' = 1` >> Cases_on `x' = 2` >> Cases_on `x' = 3` >> gvs[])
QED
