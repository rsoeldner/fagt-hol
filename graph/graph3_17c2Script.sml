Theory graph3_17c2

Ancestors graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph2_3 graph2_2 graph2_1 graph3_1

(* Claim 3.17-c2 p48 l43 | deps: Def 3.15, Constr 3.6-u1, Claim 3.6-c5, Claim 3.6-c6 | proof: own *)
Theorem fagt_3_17_c2:
  tsequential_independent ME_TG
    en_L en_tL en_K en_tK en_R en_tR en_l en_r t1_H t1_tH e5_m e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r e6_m e6_D e6_tD e6_k e6_f e6_H e6_tH e6_n e6_g
Proof
  simp[fagt_3_15_tsequential_def, fagt_3_6_c5, fagt_3_6_c6] >>
  conj_tac
  >- (PURE_REWRITE_TAC[en_R_def, en_K_def, en_r_def, sf_L_def, sf_K_def, sf_l_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY] >>
      PURE_REWRITE_TAC[e5_n_def, e6_m_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INTER,
                           pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> gvs[])
  >- (PURE_REWRITE_TAC[en_R_def, en_K_def, en_r_def, sf_L_def, sf_K_def, sf_l_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY] >>
      PURE_REWRITE_TAC[e5_n_def, e6_m_def] >>
      SIMP_TAC (srw_ss()) [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INTER,
                           pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
      rpt strip_tac >> gvs[] >> TRY (simp[pred_setTheory.EXTENSION] >> rpt strip_tac >> EVAL_TAC >> NO_TAC) >> TRY (EVAL_TAC >> NO_TAC))
QED
