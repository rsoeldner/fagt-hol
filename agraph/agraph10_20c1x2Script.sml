Theory agraph10_20c1x2

Ancestors agraph10_20c1x agraph10_20c1a agraph10_13 agraph10_3c2 agraph10_4c3a agraph10_2 agraph9_6u1a agraph9_6u1 agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_10 agraph8_8 agraph8_7 graph2_3b catA_1b catA_1 pred_set list

(* aux for 10.20-c1: the seven parts of a step *)
Theorem fagt_10_20_c1_aux_seven:
  !c. ?o1 D1 k1 f1 P1 n1 g1. c = (o1,D1,k1,f1,P1,n1,g1)
Proof
  metis_tac[pairTheory.PAIR]
QED

(* aux for 10.20-c1: the parts of a production *)
Theorem fagt_10_20_c1_aux_prodparts:
  !p. ?A GL tL GK tK GR tR l r. p = (A,(GL,tL),(GK,tK),(GR,tR),l,r)
Proof
  metis_tac[pairTheory.PAIR]
QED

(* aux for 10.20-c1: the joins of 10.20-c1 are symmetric in the two steps *)
Theorem fagt_10_20_c1_aux_sjsym:
  !Q c1 c2 r1 r2. c1020_sj Q c1 c2 r1 r2 ==> c1020_sj Q c2 c1 r2 r1
Proof
  rpt gen_tac >>
  qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
  asm_rewrite_tac[c1020_sj_def] >> strip_tac >>
  imp_res_tac fagt_2_25_c1_aux_pb_swap >>
  qexistsl_tac [`K'`,`ts2`,`ts1`,`N4`,`N3`,`v4`,`w4`,`v3`,`w3`,`N`,`z2`,`z1`,`z4`,`z3`] >>
  asm_rewrite_tac[]
QED

(* aux for 10.20-c1: a derived span of one step *)
Theorem fagt_10_20_c1_aux_span1:
  !A GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    ?ts. attr_derived_span mm_sig mm_SD I mm_TG ts G D H f g /\
         MAP FST ts = [(A,(GL,tL),(GK,tK),(GR,tR),l,r)]
Proof
  rpt strip_tac >> drule (cj 3 fagt_10_2_rules) >> strip_tac >>
  goal_assum (first_assum o mp_then Any mp_tac) >> simp[]
QED

(* aux for 10.20-c1: the facts used of a step: objects, legs, category *)
Theorem fagt_10_20_c1_aux_legs:
  !A GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    is_category (AGraphs_ATG mm_sig mm_SD I mm_TG) /\
    G IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    D IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    H IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    f IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D G /\
    g IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D H /\
    f IN atg_M mm_sig mm_SD I mm_TG
Proof
  rpt gen_tac >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  drule_at (Pos last) fagt_10_3_c2_aux_dpo >> asm_rewrite_tac[] >> strip_tac >>
  imp_res_tac fagt_4_11_c9_aux_cat >> asm_rewrite_tac[]
QED

(* aux for 10.20-c1: the pullback of the two contexts of steps from the same graph *)
Theorem fagt_10_20_c1_aux_ctxpb:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 ==>
    ?N z1 z2.
      is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D1,D2,Q) (f2,f1) (z1,z2) /\
      z1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N D1 /\
      z2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N D2 /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D1 Q f1 z1 =
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D2 Q f2 z2
Proof
  rpt gen_tac >> strip_tac >> imp_res_tac fagt_10_20_c1_aux_legs >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`] mp_tac fagt_4_11_c9 >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`D1`,`D2`,`Q`,`f2`,`f1`] mp_tac o cj 2) >>
  asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`A`,`f'`,`g'`] >>
  qpat_x_assum `is_pullback _ _ _ _` (fn th => strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th) >> assume_tac th) >>
  asm_rewrite_tac[]
QED

(* aux for 10.20-c1: two steps from Q that are both undone with the same contexts are joined at Q *)
Theorem fagt_10_20_c1_aux_undo2:
  !p1 p2 A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2 m1 h1 e1 m2 h2 e2.
    p1 = (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) /\ p2 = (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 P1 m1 D1 h1 g1 Q e1 f1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 P2 m2 D2 h2 g2 Q e2 f2 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) [p1] [p2]
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[c1020_sj_def] >>
  qpat_x_assum `p1 = _` kall_tac >> qpat_x_assum `p2 = _` kall_tac >>
  mp_tac (Q.SPECL [`A1`,`GL1`,`tL1`,`GK1`,`tK1`,`GR1`,`tR1`,`l1`,`r1`,`A2`,`GL2`,`tL2`,`GK2`,`tK2`,`GR2`,`tR2`,`l2`,`r2`]
    fagt_10_20_c1_aux_ctxpb) >>
  disch_then drule_all >> strip_tac >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ P1 _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_span1) >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ P2 _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_span1) >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  qexistsl_tac [`Q`,`ts`,`ts'`,`D1`,`D2`,`g1`,`f1`,`g2`,`f2`,`N`,`z1`,`z2`,`z1`,`z2`] >>
  asm_rewrite_tac[]
QED

(* aux for 10.20-c1: case (5): both exchange steps are undone, so P1 and P2 both derive Q *)
Theorem fagt_10_20_c1_aux_c5:
  c1020_c5
Proof
  REWRITE_TAC[c1020_c5_def] >> rpt gen_tac >>
  qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `mm_exchangeParameter` strip_assume_tac fagt_10_20_c1_aux_prodparts >>
  asm_rewrite_tac[c1020_cp_def, fagt_10_13_def] >> strip_tac >>
  irule fagt_10_20_c1_aux_undo2 >> asm_rewrite_tac[pairTheory.PAIR_EQ] >>
  metis_tac[fagt_10_20_c1_aux_xinvd]
QED

(* aux for 10.20-c1: if the step Q => P2 is undone with the same context, then P2 => Q => P1 and P1 itself are joined at P1 *)
Theorem fagt_10_20_c1_aux_undo1:
  !p1 p2 A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2 m2 h2 e2.
    p1 = (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) /\ p2 = (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 P2 m2 D2 h2 g2 Q e2 f2 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) [] [p2; p1]
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[c1020_sj_def] >>
  qpat_x_assum `p1 = _` kall_tac >> qpat_x_assum `p2 = _` kall_tac >>
  mp_tac (Q.SPECL [`A1`,`GL1`,`tL1`,`GK1`,`tK1`,`GR1`,`tR1`,`l1`,`r1`,`A2`,`GL2`,`tL2`,`GK2`,`tK2`,`GR2`,`tR2`,`l2`,`r2`]
    fagt_10_20_c1_aux_ctxpb) >>
  disch_then drule_all >> strip_tac >>
  qpat_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ P2 _ _ _ _ _ _ _` (fn t2 =>
    qpat_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ Q o1 _ _ _ _ _ _` (fn t1 =>
      qpat_assum `is_pullback _ _ _ _` (fn t3 =>
        assume_tac (MATCH_MP fagt_10_4_c3_aux_two (LIST_CONJ [t2,t1,t3]))))) >>
  imp_res_tac fagt_10_20_c1_aux_legs >>
  `attr_derived_span mm_sig mm_SD I mm_TG [] P1 P1 P1
     ((AGraphs_ATG mm_sig mm_SD I mm_TG).id P1) ((AGraphs_ATG mm_sig mm_SD I mm_TG).id P1)` by
    (irule (cj 1 fagt_10_2_rules) >> asm_rewrite_tac[]) >>
  qpat_assum `is_pullback _ _ _ _` (assume_tac o cj 1 o REWRITE_RULE [fagt_A_22_def]) >>
  qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qmatch_asmsub_abbrev_tac `attr_derived_span _ _ _ _ ts P2 N P1 v w` >>
  qexistsl_tac [`P1`,`[]`,`ts`,`P1`,`N`,`(AGraphs_ATG mm_sig mm_SD I mm_TG).id P1`,
                `(AGraphs_ATG mm_sig mm_SD I mm_TG).id P1`,`v`,`w`,`N`,`z1`,`z2`,`w`,
                `(AGraphs_ATG mm_sig mm_SD I mm_TG).id N`] >>
  `MAP FST ts = [(A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2); (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)]` by
    simp[Abbr `ts`] >>
  `v IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N P2 /\ w IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N P1` by
    (MAP_EVERY qunabbrev_tac [`v`,`w`] >> metis_tac[]) >>
  asm_rewrite_tac[MAP] >> metis_tac[]
QED

(* aux for 10.20-c1: case (4): P2 =>exch Q =>cNP P1, and the mirror pair *)
Theorem fagt_10_20_c1_aux_c4:
  c1020_c4
Proof
  `!Q c1 c2. c1020_cp mm_checkNewParameter mm_exchangeParameter Q c1 c2 ==>
     c1020_sj Q c1 c2 [] [mm_exchangeParameter; mm_checkNewParameter]` by
    (rpt gen_tac >>
     qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
     qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
     qspec_then `mm_exchangeParameter` strip_assume_tac fagt_10_20_c1_aux_prodparts >>
     qspec_then `mm_checkNewParameter` strip_assume_tac fagt_10_20_c1_aux_prodparts >>
     asm_rewrite_tac[c1020_cp_def, fagt_10_13_def] >> strip_tac >>
     irule fagt_10_20_c1_aux_undo1 >> asm_rewrite_tac[pairTheory.PAIR_EQ] >>
     metis_tac[fagt_10_20_c1_aux_xinvd]) >>
  REWRITE_TAC[c1020_c4_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >>
  qspec_then `c1` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `c2` strip_assume_tac fagt_10_20_c1_aux_seven >>
  qspec_then `mm_exchangeParameter` strip_assume_tac fagt_10_20_c1_aux_prodparts >>
  qspec_then `mm_checkNewParameter` strip_assume_tac fagt_10_20_c1_aux_prodparts >>
  asm_rewrite_tac[c1020_cp_def, fagt_10_13_def] >> strip_tac >>
  irule fagt_10_20_c1_aux_sjsym >>
  irule fagt_10_20_c1_aux_undo1 >> asm_rewrite_tac[pairTheory.PAIR_EQ] >>
  metis_tac[fagt_10_20_c1_aux_xinvd]
QED
