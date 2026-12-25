Theory agraph12_10c3

Ancestors agraph12_10c2 agraph12_10c1 agraph12_2c3 agraph9_21c3 agraph9_6u1 agraph9_6u1a agraph8_8 agraph8_6 agraph8_1 hlr7_11 catA_1 pred_set

(* aux for 12.10-c3: t_1i o t sends both the variable k and the constant return to return (i = 2, 3) *)
Theorem fagt_12_10_c3_aux_data:
  !i. i = 2 \/ i = 3 ==>
    SND (FST (SND ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i)
                     (c1210_ti i) c1210_t))) (MM_sort DS_pDK) mm_vk = c1210_ret /\
    SND (FST (SND ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i)
                     (c1210_ti i) c1210_t))) (MM_sort DS_pDK) c1210_ret = c1210_ret
Proof
  `mm_vk IN mm_T.carrier (MM_sort DS_pDK) /\ c1210_ret IN mm_T.carrier (MM_sort DS_pDK)` by
    simp[fagt_9_6_u1_aux_terms, fagt_12_10_c2_aux_terms] >>
  rpt strip_tac >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1210_ti_def, c1210_t_def, c1210_mor_def,
       c1210_R_def, c1210_T1_def, c1210_dv_def, fagt_12_10_c2_aux_subv]
QED

(* aux for 12.10-c3: k and return are distinct data nodes *)
Theorem fagt_12_10_c3_aux_ne:
  mm_vk <> c1210_ret
Proof
  simp[mm_vk_def, c1210_ret_def]
QED

(* aux for 12.10-c3: t_1i o t is not in M'_1 (i = 2, 3) *)
Theorem fagt_12_10_c3_aux_notM1:
  !i. i = 2 \/ i = 3 ==>
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t
      NOTIN agM0 mm_sig mm_SD I mm_TG
Proof
  rpt gen_tac >> disch_tac >> first_assum (strip_assume_tac o MATCH_MP fagt_12_10_c3_aux_data) >>
  `mm_vk IN mm_T.carrier (MM_sort DS_pDK) /\ c1210_ret IN mm_T.carrier (MM_sort DS_pDK)` by
    simp[fagt_9_6_u1_aux_terms, fagt_12_10_c2_aux_terms] >>
  assume_tac fagt_12_10_c3_aux_ne >>
  qabbrev_tac `M = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i)
                     (c1210_ti i) c1210_t` >>
  `FST (FST M) = (mm_addParameter_R, mm_T)` by
    simp[Abbr`M`, fagt_8_8_def, fagt_A_5_def, c1210_R_def] >>
  CCONTR_TAC >> fs[agM0_def, inj_amor_def] >>
  first_x_assum (qspec_then `MM_sort DS_pDK` mp_tac) >> rewrite_tac[INJ_DEF] >>
  strip_tac >> first_x_assum (qspecl_then [`mm_vk`, `c1210_ret`] mp_tac) >> simp[]
QED

(* Claim 12.10-c3 p245 l17 | deps: Def 12.8, 12.10-c2, Ex 9.22 | proof: own *)
Theorem fagt_12_10_c3:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG ; M1 = agM0 mm_sig mm_SD I mm_TG ;
      M2 = agM2 mm_sig mm_SD I mm_TG in
  !i. i = 2 \/ i = 3 ==>
    SND (FST (SND (C.comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t)))
      (MM_sort DS_pDK) mm_vk =
    SND (FST (SND (C.comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t)))
      (MM_sort DS_pDK) c1210_ret /\
    mm_vk <> c1210_ret /\
    C.comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t NOTIN M1 /\
    (c1210_Ti i, c1210_ti i, c1210_ti i) NOTIN
      acc_quotients C M1 c1210_R c1210_C c1210_T1 c1210_t c1210_q /\
    (c1210_Ti i, c1210_ti i, c1210_ti i) IN
      acc_quotients C M2 c1210_R c1210_C c1210_T1 c1210_t c1210_q
Proof
  simp[] >> gen_tac >> disch_tac >>
  first_assum (strip_assume_tac o MATCH_MP fagt_12_10_c3_aux_data) >>
  first_assum (assume_tac o MATCH_MP fagt_12_10_c3_aux_notM1) >>
  rpt conj_tac >> TRY (fs[fagt_12_10_c3_aux_ne] >> NO_TAC)
  >- (simp[acc_quotients_def] >> metis_tac[])
  >> irule fagt_12_10_c2_aux_quot >> fs[]
QED
