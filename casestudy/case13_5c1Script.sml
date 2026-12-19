Theory case13_5c1

Ancestors case13_4 case13_1 case13_1u1 agraph8_7 agraph8_4 agraph8_1 graph2_1 relation pred_set

(* aux for 13.5-c1: canonical inclusion TG -> closure *)
Definition c135_iota_def:
  c135_iota (TG : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) =
    <| fVG := (\v. if v IN TG.VG then v else ARB);
       fVD := (\v. if v IN TG.VD then v else ARB);
       fEG := (\e. if e IN TG.EG then (TG.sourceG e, e, TG.targetG e) else ARB);
       fENA := (\e. if e IN TG.ENA then (TG.sourceNA e, e, TG.targetNA e) else ARB);
       fEEA := (\e. if e IN TG.EEA
                    then ((TG.sourceG (TG.sourceEA e), TG.sourceEA e,
                           TG.targetG (TG.sourceEA e)), e, TG.targetEA e)
                    else ARB) |>
End

(* Claim 13.5-c1 p263 l20 | deps: Def 13.4, Def 13.1, Def 8.7 | proof: own *)
Theorem fagt_13_5_c1:
  !SIG Sd TG Ig A.
    is_atgi SIG Sd TG Ig A /\ wf_egraph TG ==>
    is_egmor TG (abstract_closure Ig TG) (c135_iota TG) /\
    INJ (c135_iota TG).fVG TG.VG TG.VG /\
    INJ (c135_iota TG).fVD TG.VD TG.VD /\
    INJ (c135_iota TG).fEG TG.EG (abstract_closure Ig TG).EG /\
    INJ (c135_iota TG).fENA TG.ENA (abstract_closure Ig TG).ENA /\
    INJ (c135_iota TG).fEEA TG.EEA (abstract_closure Ig TG).EEA
Proof
  rw[fagt_13_1_def] >>
  `!n. n IN TG.VG ==> n IN clan Ig n` by
    (rw[fagt_13_1_clan_def, RTC_REFL]) >>
  fs[fagt_8_1_def] >>
  rw[fagt_8_1_egmor_def, c135_iota_def, fagt_13_4_def, INJ_DEF] >>
  rw[] >> fs[] >> metis_tac[]
QED
