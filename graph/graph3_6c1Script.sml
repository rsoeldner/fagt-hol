Theory graph3_6c1

Ancestors graph3_6c7 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_6u1 graph3_2 graph2_2 graph2_1 relation

(* aux for 3.6-c1: a DPO step with a production of MutualExclusion is a tgt_star step *)
Theorem fagt_3_6_c1_aux_step:
  !L tL K tK R tR l r G tG m D tD k f H tH n g X.
    ((L,tL),(K,tK),(R,tR),l,r) IN ME_prods /\
    tdpo_step ME_TG L tL K tK R tR l r G tG m D tD k f H tH n g /\
    tgt_star ME_TG ME_prods (H,tH) X ==>
    tgt_star ME_TG ME_prods (G,tG) X
Proof
  rw[tgt_star_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `(H,tH)` >> simp[] >> disj1_tac >>
  simp[tgt_direct_def] >> metis_tac[]
QED

(* Claim 3.6-c1 p41 l1 | deps: Def 3.1, Def 3.2, Def 3.4, Ex 3.6, Constr 3.6-u1, Claim 3.6-c3..c7 | proof: own *)
Theorem fagt_3_6_c1:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
            sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g /\
  tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
            sf_H sf_tH t1_m t1_D t1_tD t1_k t1_f t1_H t1_tH t1_n t1_g /\
  tdpo_step ME_TG en_L en_tL en_K en_tK en_R en_tR en_l en_r
            t1_H t1_tH e5_m e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g /\
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
            t1_H e5_tH e6_m e6_D e6_tD e6_k e6_f e6_H e6_tH e6_n e6_g /\
  tdpo_step ME_TG ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
            e6_H e6_tH e7_m e7_D e7_tD e7_k e7_f e7_H e7_tH e7_n e7_g /\
  tgt_star ME_TG ME_prods (sf_S,sf_tS) (e7_H,e7_tH)
Proof
  simp[fagt_3_6_c3, fagt_3_6_c4, fagt_3_6_c5, fagt_3_6_c6, fagt_3_6_c7] >>
  `!P. P IN ME_prods <=> P = ME_setFlag \/ P = ME_setTurn1 \/
                         P = ME_setTurn2 \/ P = ME_enter \/ P = ME_exit` by
    simp[ME_prods_def] >>
  irule fagt_3_6_c1_aux_step >> irule_at Any fagt_3_6_c3 >> simp[ME_setFlag_def] >>
  irule fagt_3_6_c1_aux_step >> irule_at Any fagt_3_6_c4 >> simp[ME_setTurn1_def] >>
  irule fagt_3_6_c1_aux_step >> irule_at Any fagt_3_6_c5 >> simp[ME_enter_def] >>
  irule fagt_3_6_c1_aux_step >> irule_at Any fagt_3_6_c6 >> simp[ME_setFlag_def] >>
  irule fagt_3_6_c1_aux_step >> irule_at Any fagt_3_6_c7 >> simp[ME_exit_def] >>
  simp[tgt_star_def, RTC_REFL]
QED
