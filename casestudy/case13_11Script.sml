Theory case13_11

Ancestors case13_8 case13_1 case13_1u1 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 graph2_1 pred_set

(* Fact 13.11 p267 l39 | deps: Def 13.8, Def 8.4, Def 8.1, Def 8.6, Def 13.1 | proof: own *)
Theorem fagt_13_11:
  !SIG Sd zc TG Ig A G' D' G D f ty.
    f IN (AGraphs SIG Sd).hom (G',D') (G,D) /\
    is_clan_morphism SIG Sd zc TG Ig A G D ty ==>
    is_clan_morphism SIG Sd zc TG Ig A G' D' (egmor_comp G' ty (FST f)) /\
    (is_concrete_clan_morphism SIG Sd zc TG Ig A G D ty ==>
     is_concrete_clan_morphism SIG Sd zc TG Ig A G' D' (egmor_comp G' ty (FST f)))
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  `!s x. s IN Sd /\ x IN D'.carrier s ==> x IN G'.VD` by
    (fs[fagt_8_4_def] >> rw[pred_setTheory.IN_BIGUNION, pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
  `wf_egraph G'` by fs[fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `!s x. x IN D'.carrier s ==> SND f s x IN D.carrier s` by fs[fagt_B_8_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A G' D' (egmor_comp G' ty (FST f))` by
    (fs[fagt_13_8_def, egmor_comp_def] >> rw[] >>
     TRY (`d IN G'.VD` by metis_tac[] >>
          `(FST f).fVD d = SND f s d` by metis_tac[] >>
          `SND f s d IN D.carrier s` by metis_tac[] >>
          metis_tac[] >> NO_TAC) >>
     metis_tac[]) >>
  simp[] >> strip_tac >>
  fs[fagt_13_8_concrete_def, egmor_comp_def] >> rw[] >> metis_tac[]
QED
