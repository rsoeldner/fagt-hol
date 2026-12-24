Theory case13_19c2

Ancestors case13_18 case13_16 case13_14 agraph9_8 agraph8_1 pred_set

(* Claim 13.19-c2 p275 l30 | deps: Def 13.18, Def 13.16 | proof: own *)
Theorem fagt_13_19_c2:
  !SIG Sd zc TG Ig A Mp L K R l r tyL NAC G tyG m.
    INJ (FST r).fVG (FST K).VG (FST R).VG ==>
    (fagt_13_18 SIG Sd zc TG Ig A Mp L K R l r tyL NAC G tyG m <=>
     gluing_condition_AGraphs SIG Sd L K R G l r m /\
     fagt_13_14 SIG Sd zc TG Ig A (FST L) (SND L) (egmor_comp (FST L) tyG (FST m)) tyL /\
     (!N n tyN o'.
        (N,n,tyN) IN NAC /\ o' IN Mp /\
        o' IN (AGraphs SIG Sd).hom N G /\
        (AGraphs SIG Sd).comp L N G o' n = m /\
        fagt_13_14 SIG Sd zc TG Ig A (FST N) (SND N)
          (egmor_comp (FST N) tyG (FST o')) tyN ==> F))
Proof
  rpt strip_tac >> simp[fagt_13_18_def] >> eq_tac >- metis_tac[] >>
  strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (metis_tac[]) >>
  rpt strip_tac >>
  `x1 = x2` by metis_tac[INJ_DEF] >> pop_assum SUBST_ALL_TAC >> REFL_TAC
QED
