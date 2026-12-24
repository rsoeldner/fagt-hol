Theory agraph8_17c1

Ancestors agraph8_16 agraph8_13c2 agraph8_13c1 agraph8_12 agraph8_10 agraph8_5c1 agraph8_5c3 agraph8_5c2 agraph8_6 agraph8_4 agraph8_1 algB_7 algB_1 pred_set list

(* Claim 8.17-c1 p180 l52 | deps: Fact 8.16, Ex 8.13 | proof: own *)
Theorem fagt_8_17_c1:
  !AG3 f' g'. apo (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
                   (ex813_G2, fagt_8_5_c2) ex813_incl ex813_incl AG3 f' g' ==>
    is_pullback (AGraphs dsig dsig_SD)
      ((ex813_G0, fagt_8_5_c2), (fagt_8_5_c3, fagt_8_5_c2),
       (ex813_G2, fagt_8_5_c2), AG3)
      (f', g') (ex813_incl, ex813_incl)
Proof
  rpt strip_tac >>
  `is_pushout (AGraphs dsig dsig_SD)
     ((ex813_G0, fagt_8_5_c2), (fagt_8_5_c3, fagt_8_5_c2),
      (ex813_G2, fagt_8_5_c2), AG3) (ex813_incl, ex813_incl) (f', g')` by
    metis_tac[fagt_8_13_c2] >>
  `is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
     ex813_incl` by metis_tac[fagt_8_13_c2] >>
  irule (CONJUNCT1 fagt_8_16) >> simp[fagt_8_13_c2_aux_inf] >>
  qexistsl_tac [`fagt_8_5_c3,fagt_8_5_c2`] >> simp[] >> metis_tac[]
QED
