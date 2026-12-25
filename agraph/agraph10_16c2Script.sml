Theory agraph10_16c2

Ancestors agraph10_16c2b agraph10_16c2k agraph10_16c2i agraph10_16c2h agraph10_16c2g agraph10_16c2f agraph10_16c2e agraph10_16c2d agraph10_16c2a agraph9_6u1 pred_set

(* Claim 10.16-c2 p216 l3 | deps: Def 10.13, Def 9.20, Ex 9.6, Remark 10.19 | proof: book *)
Theorem fagt_10_16_c2:
  c1016_cpn mm_addParameter mm_addParameter 2 /\
  c1016_cpn mm_addParameter mm_checkNewParameter 2 /\
  c1016_cpn mm_checkNewParameter mm_addParameter 2 /\
  c1016_cpn mm_checkNewParameter mm_checkNewParameter 2 /\
  c1016_cpn mm_checkNewParameter mm_exchangeParameter 4 /\
  c1016_cpn mm_exchangeParameter mm_checkNewParameter 4 /\
  c1016_cpn mm_exchangeParameter mm_exchangeParameter 6 /\
  (!p. p IN mm_P ==>
       c1016_cpn mm_addMethod p 0 /\ c1016_cpn p mm_addMethod 0 /\
       c1016_cpn mm_addClass p 0 /\ c1016_cpn p mm_addClass 0) /\
  c1016_cpn mm_addParameter mm_exchangeParameter 0 /\
  c1016_cpn mm_exchangeParameter mm_addParameter 0 /\
  ~c1016_cpn mm_checkNewParameter mm_exchangeParameter 5 /\
  ~c1016_cpn mm_exchangeParameter mm_exchangeParameter 11
Proof
  assume_tac fagt_10_16_c2_aux_Wlang >>
  assume_tac fagt_10_16_c2_aux_invK >>
  `c1016_cpn mm_addParameter mm_addParameter 2` by metis_tac[fagt_10_16_c2_aux_pAA] >>
  `c1016_cpn mm_addParameter mm_checkNewParameter 2` by metis_tac[fagt_10_16_c2_aux_pAC] >>
  `c1016_cpn mm_checkNewParameter mm_checkNewParameter 2` by metis_tac[fagt_10_16_c2_aux_pCC] >>
  `c1016_cpn mm_exchangeParameter mm_checkNewParameter 4` by metis_tac[fagt_10_16_c2_aux_pEC] >>
  `c1016_cpn mm_exchangeParameter mm_exchangeParameter 6` by metis_tac[fagt_10_16_c2_aux_pEE] >>
  simp[fagt_10_16_c2_aux_zeros] >>
  `c1016_cpn mm_checkNewParameter mm_exchangeParameter 4` by metis_tac[fagt_10_16_c2_aux_cpnsym] >>
  rpt conj_tac >>
  TRY (metis_tac[fagt_10_16_c2_aux_cpnsym]) >>
  strip_tac >> imp_res_tac fagt_10_16_c2_aux_uniq >> fs[]
QED
