Theory case13_15c1

Ancestors case13_14 case13_11 case13_8 case13_1 agraph8_6 agraph8_4 agraph8_1 pred_set

(* Claim 13.15-c1 p272 l28 | deps: Def 13.14, Def 13.8, Fact 13.11, Def 13.1 | proof: own *)
Theorem fagt_13_15_c1:
  !SIG Sd zc TG Ig A G' D' G D g ty ty'.
    g IN (AGraphs SIG Sd).hom (G',D') (G,D) /\
    fagt_13_14 SIG Sd zc TG Ig A G D ty' ty ==>
    fagt_13_14 SIG Sd zc TG Ig A G' D'
      (egmor_comp G' ty' (FST g)) (egmor_comp G' ty (FST g))
Proof
  rpt gen_tac >> strip_tac >>
  `is_clan_morphism SIG Sd zc TG Ig A G D ty /\
   is_clan_morphism SIG Sd zc TG Ig A G D ty'` by fs[fagt_13_14_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A G' D' (egmor_comp G' ty (FST g))` by
    metis_tac[fagt_13_11] >>
  `is_clan_morphism SIG Sd zc TG Ig A G' D' (egmor_comp G' ty' (FST g))` by
    metis_tac[fagt_13_11] >>
  fs[fagt_13_14_def, egmor_comp_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  rw[] >> metis_tac[]
QED
