Theory case13_10

Ancestors algB_11on case13_9 case13_8 case13_4 case13_1 agraph8_7 agraph8_4 agraph8_1 algB_11 pred_set

(* Fact 13.10 p267 l20 | deps: Def 13.8, Def 13.9, Def 13.4, Def 13.1 | proof: own *)
Theorem fagt_13_10:
  !SIG Sd zc TG Ig A.
    is_atgi SIG Sd zc TG Ig A ==>
    is_clan_morphism SIG Sd zc TG Ig A (abstract_closure Ig TG) (final_alg_on zc SIG)
      (FST (fagt_13_9 zc SIG))
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd TG (final_alg_on zc SIG)` by
    fs[fagt_13_1_def, fagt_8_7_atg_def] >>
  `wf_egraph TG` by fs[fagt_8_4_def] >>
  `!n m. n IN clan Ig m ==> n IN TG.VG` by
    (fs[fagt_13_1_def, fagt_13_1_clan_def] >> rw[] >> gvs[]) >>
  fs[fagt_8_1_def] >>
  simp[fagt_13_8_def, fagt_13_9_def, fagt_13_4_def] >>
  conj_tac >-
   (qpat_x_assum `is_attr_graph _ _ TG _` mp_tac >>
    simp[fagt_8_4_def, fagt_8_1_def] >> strip_tac >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    rw[] >> gvs[] >> metis_tac[]) >>
  conj_tac >-
   (fs[fagt_8_4_def, fagt_8_1_def] >> rw[] >> gvs[] >> metis_tac[]) >>
  `Sd SUBSET SIG.sorts` by fs[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN (final_alg_on zc SIG).carrier s ==> d = zc s` by
    (rpt strip_tac >> `s IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
     gvs[final_alg_on_carrier]) >>
  rw[] >>
  gvs[fagt_13_1_clan_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[]) >>
  TRY (fs[] >> NO_TAC) >>
  metis_tac[pred_setTheory.SUBSET_DEF]
QED
