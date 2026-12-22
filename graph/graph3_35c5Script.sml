Theory graph3_35c5

Ancestors graph3_16u1 graph3_6u1 graph3_2 graph2_2 graph2_1 graph3_1 pred_set

(* aux for 3.35-c5: setFlag and setTurn1 at G are independent iff they use different non-active loops *)
Theorem fagt_3_35_c5_aux_indep:
  !G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
    tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
      G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 /\
    tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
      G tG o2 D2 tD2 k2 f2 P2 tP2 n2 g2 ==>
    (tparallel_independent ME_TG
       sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r G tG o1
       D1 tD1 k1 f1 P1 tP1 n1 g1
       st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r o2
       D2 tD2 k2 f2 P2 tP2 n2 g2 <=> o1.fE 0 <> o2.fE 0)
Proof
  rpt gen_tac >> strip_tac >>
  `is_typed_gmor ME_TG sf_L sf_tL G tG o1 /\
   is_typed_gmor ME_TG st1_L st1_tL G tG o2`
    by fs[tdpo_step_def, GraphsTG_def] >>
  `tG.fE (o1.fE 0) = 0 /\ tG.fE (o1.fE 1) = 1 /\ tG.fE (o2.fE 0) = 0 /\
   tG.fE (o2.fE 1) = 3 /\ tG.fE (o2.fE 2) = 6 /\ tG.fE (o2.fE 3) = 7`
    by fs[fagt_2_6_mor_def, sf_L_def, st1_L_def, sf_tL_def, st1_tL_def] >>
  `o1.fE 1 <> o2.fE 0 /\ o1.fE 1 <> o2.fE 1 /\ o1.fE 1 <> o2.fE 2 /\
   o1.fE 1 <> o2.fE 3 /\ o1.fE 0 <> o2.fE 1 /\ o1.fE 0 <> o2.fE 2 /\
   o1.fE 0 <> o2.fE 3`
    by (rpt conj_tac >> CCONTR_TAC >> fs[] >>
        metis_tac[numLib.DECIDE ``0n <> 1 /\ 0n <> 3 /\ 0n <> 6 /\ 0n <> 7 /\
                                  1n <> 3 /\ 1n <> 6 /\ 1n <> 7``]) >>
  simp[fagt_3_15_tparallel_def, SUBSET_DEF, PULL_EXISTS, sf_K_def, sf_L_def,
       st1_L_def, st1_K_def, sf_l_def, st1_l_def] >>
  eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* the non-active loop is edge 0 of L_setFlag (on p = node 0) and of L_setTurn1 (on p_a = node 0) *)
(* Claim 3.35-c5 p61 l21 | deps: Def 3.15, Def 3.16, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_35_c5:
  !G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
    tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
      G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 /\
    tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
      G tG o2 D2 tD2 k2 f2 P2 tP2 n2 g2 /\
    gmor_inj sf_L G o1 /\ gmor_inj st1_L G o2 ==>
    (tparallel_dependent ME_TG
       sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r G tG o1
       D1 tD1 k1 f1 P1 tP1 n1 g1
       st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r o2
       D2 tD2 k2 f2 P2 tP2 n2 g2 <=> o1.fE 0 = o2.fE 0)
Proof
  rpt strip_tac >>
  drule_all fagt_3_35_c5_aux_indep >> strip_tac >>
  simp[fagt_3_16_u1_tparallel_def]
QED
