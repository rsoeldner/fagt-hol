Theory case13_5c1

Ancestors algB_11on case13_4 case13_1 case13_1u1 agraph8_7 agraph8_4 agraph8_1 graph2_1 relation pred_set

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

(* aux for 13.5-c1: the closure is an attributed graph over the final algebra *)
Theorem fagt_13_5_c1_aux_1:
  !SIG Sd zc TG Ig A.
    is_atgi SIG Sd zc TG Ig A ==>
    is_attr_graph SIG Sd (abstract_closure Ig TG) (final_alg_on zc SIG)
Proof
  rw[fagt_13_1_def, fagt_8_7_atg_def] >>
  fs[fagt_8_4_def, fagt_8_1_def, fagt_13_4_def, fagt_13_1_clan_def] >>
  rw[] >> fs[]
QED

(* Claim 13.5-c1 p263 l20 | deps: Def 13.4, Def 13.1, Def 8.7 | proof: own *)
Theorem fagt_13_5_c1:
  !SIG Sd zc (TG : ('vg,'eg,'vd,'ena,'eea) egraph) Ig A.
    is_atgi SIG Sd zc TG Ig A ==>
    is_egmor TG (abstract_closure Ig TG) (c135_iota TG) /\
    INJ (c135_iota TG).fVG TG.VG (abstract_closure Ig TG).VG /\
    INJ (c135_iota TG).fVD TG.VD (abstract_closure Ig TG).VD /\
    INJ (c135_iota TG).fEG TG.EG (abstract_closure Ig TG).EG /\
    INJ (c135_iota TG).fENA TG.ENA (abstract_closure Ig TG).ENA /\
    INJ (c135_iota TG).fEEA TG.EEA (abstract_closure Ig TG).EEA /\
    (!G D t.
       is_attr_gmor SIG Sd G D TG (final_alg_on zc SIG) (FST t) (SND t) ==>
       is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
         (egmor_comp G (c135_iota TG) (FST t)) (SND t))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_13_5_c1_aux_1 >> strip_tac >>
  `wf_egraph TG` by fs[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def] >>
  `!n. n IN TG.VG ==> n IN clan Ig n` by
    fs[fagt_13_1_def, fagt_13_1_clan_def, RTC_REFL] >>
  `is_egmor TG (abstract_closure Ig TG) (c135_iota TG)` by
    (fs[fagt_8_1_def] >>
     rw[fagt_8_1_egmor_def, c135_iota_def, fagt_13_4_def] >> metis_tac[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >~ [`is_attr_gmor`]
  >- (rpt gen_tac >> rw[fagt_8_4_mor_def] >>
      `!s x. s IN Sd /\ x IN D.carrier s ==> x IN G.VD` by
        (fs[fagt_8_4_def] >> rw[] >> metis_tac[]) >>
      `wf_egraph G` by fs[fagt_8_4_def] >>
      fs[fagt_8_1_def, fagt_8_1_egmor_def, egmor_comp_def] >> rw[] >>
      simp[c135_iota_def] >> metis_tac[])
  >> fs[fagt_8_1_def] >>
  rw[c135_iota_def, fagt_13_4_def, INJ_DEF] >> metis_tac[]
QED
