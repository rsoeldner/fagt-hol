Theory catA_32c2

Ancestors catA_4 algB_11 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* Claim A.32-c2 p344 l23 | deps: Rem A.32, Def B.8, Def B.9, Def B.11 | proof: book *)
Theorem fagt_A_32_c2:
  !(SIG : ('s,'o) alg_sig) Z.
    wf_sig SIG /\ is_alg SIG Z /\
    (!s. s IN SIG.sorts ==> SING (Z.carrier s)) ==>
    is_final (Alg SIG) Z
Proof
  rpt strip_tac >>
  rw[fagt_A_32_u1_def, fagt_B_9_def] >>
  rpt strip_tac >>
  `!s x. x IN A.carrier s ==> s IN SIG.sorts` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     rpt strip_tac >> CCONTR_TAC >>
     `A.carrier s = EMPTY` by metis_tac[] >> fs[]) >>
  `!s x. x IN A.carrier s ==> CHOICE (Z.carrier s) IN Z.carrier s` by
    (rpt strip_tac >>
     `s IN SIG.sorts` by metis_tac[] >>
     `SING (Z.carrier s)` by metis_tac[] >>
     fs[SING_DEF] >>
     metis_tac[pred_setTheory.CHOICE_SING, pred_setTheory.IN_SING]) >>
  `!w s op. op IN SIG.ops (w,s) ==> set w SUBSET SIG.sorts /\ s IN SIG.sorts` by
    (rpt strip_tac >>
     qpat_assum `wf_sig SIG`
       (strip_assume_tac o REWRITE_RULE [fagt_B_1_def]) >>
     CCONTR_TAC >>
     `SIG.ops (w,s) = EMPTY` by metis_tac[] >> fs[]) >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
      (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
      A.opfn op args IN A.carrier s` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >> metis_tac[]) >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
      (!i. i < LENGTH w ==> EL i args IN Z.carrier (EL i w)) ==>
      Z.opfn op args IN Z.carrier s` by
    (qpat_assum `is_alg SIG Z`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >> metis_tac[]) >>
  rw[boolTheory.EXISTS_UNIQUE_THM]
  >- (qexists_tac `\s x. if x IN A.carrier s then CHOICE (Z.carrier s) else ARB` >>
      rw[fagt_B_8_def] >> TRY (metis_tac[]) >>
      `LENGTH (GENLIST (\i. if EL i args IN A.carrier (EL i w)
                             then CHOICE (Z.carrier (EL i w)) else ARB)
                       (LENGTH w)) = LENGTH w`
        by simp[listTheory.LENGTH_GENLIST] >>
      `!i. i < LENGTH w ==>
          EL i (GENLIST (\i. if EL i args IN A.carrier (EL i w)
                              then CHOICE (Z.carrier (EL i w)) else ARB)
                        (LENGTH w)) IN Z.carrier (EL i w)` by
        (rpt strip_tac >> simp[listTheory.EL_GENLIST] >> metis_tac[]) >>
      `Z.opfn op (GENLIST (\i. if EL i args IN A.carrier (EL i w)
                                  then CHOICE (Z.carrier (EL i w)) else ARB)
                            (LENGTH w)) IN Z.carrier s`
        by metis_tac[] >>
      `s IN SIG.sorts` by metis_tac[] >>
      `SING (Z.carrier s)` by metis_tac[] >>
      metis_tac[pred_setTheory.SING_ELEMENT])
  >- (rpt strip_tac >>
      qpat_x_assum `is_hom SIG A Z h`
        (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      qpat_x_assum `is_hom SIG A Z h'`
        (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      rw[FUN_EQ_THM] >> rpt strip_tac >>
      Cases_on `x' IN A.carrier x`
      >- metis_tac[pred_setTheory.SING_ELEMENT]
      >- metis_tac[])
QED
