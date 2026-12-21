Theory agraph8_5c1

Ancestors agraph8_5c3 agraph8_5c2 agraph8_4 agraph8_1 algB_7 algB_1 pred_set list

(* Claim 8.5-c1 p173 l55 | deps: Def 8.1, Def 8.4, Constr 8.5-c2, Constr 8.5-c3 | proof: own *)
Theorem fagt_8_5_c1:
  is_attr_graph dsig dsig_SD fagt_8_5_c3 fagt_8_5_c2
Proof
  simp[fagt_8_4_def, fagt_8_5_c2, fagt_8_5_c3] >> rpt conj_tac
  >- (simp[fagt_8_5_c3_def, dsig_SD_def, pred_setTheory.EXTENSION] >> metis_tac[])
  >- (simp[dsig_SD_def] >> rpt strip_tac >> gvs[] >>
      simp[pred_setTheory.DISJOINT_DEF, pred_setTheory.EXTENSION,
           fagt_8_5_c2_def, dsig_carrier_def] >>
      gen_tac >> Cases_on `x` >> simp[])
QED
