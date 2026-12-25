Theory agraph10_20c1c3

Ancestors agraph10_20c1c3a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph10_13 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_9c2 agraph8_8 agraph8_6 agraph4_11c9 hlr5_23d hlr4_11c1 algB_11c1 algB_8 catA_1b catA_1 pred_set list

(* aux for 10.20-c1: the typed graph of addParameter with the given items *)
Definition c1020p_ob_def:
  c1020p_ob V E NA EA =
    ((mm_gr mm_T mm_addParameter_F V E NA EA, mm_T),
     mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F V E NA EA))
End

(* aux for 10.20-c1: the typed graph of checkNewParameter with the given items *)
Definition c1020q_ob_def:
  c1020q_ob V E NA EA =
    ((mm_gr mm_T mm_checkNewParameter_F V E NA EA, mm_T),
     mm_ty mm_T mm_checkNewParameter_typ (mm_gr mm_T mm_checkNewParameter_F V E NA EA))
End

(* aux for 10.20-c1: L, K, R of addParameter *)
Theorem fagt_10_20_c1_aux_c3_obp:
  ((mm_addParameter_L,mm_T),mm_addParameter_tL) = c1020p_ob {MM_it 1; MM_it 2} {} {MM_it 4} {} /\
  ((mm_addParameter_K,mm_T),mm_addParameter_tK) = c1020p_ob {MM_it 1; MM_it 2} {} {} {} /\
  ((mm_addParameter_R,mm_T),mm_addParameter_tR) =
    c1020p_ob {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
Proof
  simp[c1020p_ob_def, mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
       mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def]
QED

(* aux for 10.20-c1: L, K, R of checkNewParameter *)
Theorem fagt_10_20_c1_aux_c3_obq:
  ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) =
    c1020q_ob {MM_it 1; MM_it 2; MM_it 3; MM_it 6} {MM_it 4; MM_it 5; MM_it 7; MM_it 8}
      {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14} /\
  ((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK) =
    c1020q_ob {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {} /\
  ((mm_checkNewParameter_R,mm_T),mm_checkNewParameter_tR) =
    c1020q_ob {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {}
Proof
  simp[c1020q_ob_def, mm_checkNewParameter_L_def, mm_checkNewParameter_K_def,
       mm_checkNewParameter_R_def, mm_checkNewParameter_tL_def, mm_checkNewParameter_tK_def,
       mm_checkNewParameter_tR_def]
QED

(* aux for 10.20-c1: the morphism K of addParameter -> K of checkNewParameter by c1020_rv *)
Definition c1020_rk_def:
  c1020_rk = (((mm_addParameter_K,mm_T),mm_addParameter_tK),
              (c1016k_mor mm_T mm_addParameter_K c1020_rv (\x. x),
               ((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK)))
End

(* aux for 10.20-c1: R of checkNewParameter is the pushout of L of addParameter, and L that of R *)
Theorem fagt_10_20_c1_aux_c3_two:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_L,mm_T),mm_addParameter_tL),
     ((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK),
     ((mm_checkNewParameter_R,mm_T),mm_checkNewParameter_tR))
    ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))), c1020_rk)
    ((((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK),
      (mm_checkNewParameter_k,((mm_checkNewParameter_R,mm_T),mm_checkNewParameter_tR))),
     (((mm_addParameter_L,mm_T),mm_addParameter_tL),
      (c1016k_mor mm_T mm_addParameter_L c1020_rv (\x. x),
       ((mm_checkNewParameter_R,mm_T),mm_checkNewParameter_tR)))) /\
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_R,mm_T),mm_addParameter_tR),
     ((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK),
     ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL))
    ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR))), c1020_rk)
    ((((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK),
      (mm_checkNewParameter_k,((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL))),
     (((mm_addParameter_R,mm_T),mm_addParameter_tR),
      (c1016k_mor mm_T mm_addParameter_R c1020_rv (\x. x),
       ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL))))
Proof
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then (\x. x) x else ARB)` by
    (simp[] >> metis_tac[fagt_B_11_c1_aux_7, fagt_9_6_u1_aux_alg]) >>
  REWRITE_TAC[c1020_rk_def, mm_addParameter_k_def, mm_checkNewParameter_k_def,
    mm_addParameter_tL_def, mm_addParameter_tK_def, mm_addParameter_tR_def,
    mm_checkNewParameter_tL_def, mm_checkNewParameter_tK_def, mm_checkNewParameter_tR_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def,
    mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_R_def] >>
  conj_tac >> irule (cj 2 fagt_10_20_c1_aux_c3_po) >>
  asm_rewrite_tac[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_10_20_c1_aux_c3_ok,
                  fagt_10_20_c1_aux_c3_cm, fagt_10_20_c1_aux_c3_pc]
QED

(* aux for 10.20-c1: pushouts on both sides of a morphism of spans compose, legs swapped *)
Theorem fagt_10_20_c1_aux_c3_stack:
  !(C : ('o,'m) cat) A B Cc D E F i a i' a' k f m.
    is_category C /\ is_pushout C (A,B,Cc,D) (i,a) (i',a') /\
    is_pushout C (Cc,D,E,F) (i',k) (f,m) ==>
    is_pushout C (A,B,E,F) (i, C.comp A Cc E k a) (f, C.comp B D F m a')
Proof
  rpt strip_tac >> metis_tac[cj 1 fagt_A_21, fagt_4_11_c1_aux_po_swap]
QED

(* aux for 10.20-c1: a step with checkNewParameter is undone by one with addParameter and the same context *)
Theorem fagt_10_20_c1_aux_c3_undo:
  !Q o1 D k f P n g.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_checkNewParameter_L,mm_checkNewParameter_tL)
      (mm_checkNewParameter_K,mm_checkNewParameter_tK) (mm_checkNewParameter_R,mm_checkNewParameter_tR)
      mm_checkNewParameter_k mm_checkNewParameter_k Q o1 D k f P n g ==>
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL)
      (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR)
      mm_addParameter_k mm_addParameter_k P
      ((AGraphs mm_sig mm_SD).comp (mm_addParameter_L,mm_T) (mm_checkNewParameter_R,mm_T) (FST P) n
         (c1016k_mor mm_T mm_addParameter_L c1020_rv (\x. x)))
      D
      ((AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_K,mm_T),mm_addParameter_tK)
         ((mm_checkNewParameter_K,mm_T),mm_checkNewParameter_tK) D k c1020_rk)
      g Q
      ((AGraphs mm_sig mm_SD).comp (mm_addParameter_R,mm_T) (mm_checkNewParameter_L,mm_T) (FST Q) o1
         (c1016k_mor mm_T mm_addParameter_R c1020_rv (\x. x)))
      f
Proof
  rpt gen_tac >> strip_tac >> imp_res_tac fagt_10_20_c1_aux_legs >>
  qpat_x_assum `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_2_def]) >>
  strip_assume_tac fagt_10_20_c1_aux_c3_two >>
  REWRITE_TAC[fagt_9_2_def, fagt_9_6_u1_aux_addParameter] >>
  qpat_x_assum `is_pushout _ (_,_,_,Q) _ _` (fn t1 => qpat_x_assum `is_pushout _ (_,_,_,P) _ _` (fn t2 =>
    qpat_x_assum `is_pushout _ (_,((mm_addParameter_L,_),_),_) _ _` (fn b2 =>
      qpat_x_assum `is_pushout _ (_,((mm_addParameter_R,_),_),_) _ _` (fn b1 =>
        qpat_x_assum `is_category _` (fn c =>
          map_every (fn (b,t) => mp_tac (REWRITE_RULE [fagt_10_20_c1_aux_xcomp, pairTheory.FST, pairTheory.SND]
            (MATCH_MP fagt_10_20_c1_aux_c3_stack (LIST_CONJ [c,b,t])))) [(b1,t1),(b2,t2)]))))) >>
  REWRITE_TAC[fagt_10_20_c1_aux_xcomp, pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  imp_res_tac fagt_5_23_aux_po_parts >> asm_rewrite_tac[]
QED

(* aux for 10.20-c1: two steps from Q undone by steps with productions q1, q2 and the same contexts are joined at Q *)
Theorem fagt_10_20_c1_aux_c3_join:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   B1 HL1 sL1 HK1 sK1 HR1 sR1 u1 v1 B2 HL2 sL2 HK2 sK2 HR2 sR2 u2 v2
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2 m1 h1 e1 m2 h2 e2.
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    attr_dpo_step mm_sig mm_SD I mm_TG B1 (HL1,sL1) (HK1,sK1) (HR1,sR1) u1 v1 P1 m1 D1 h1 g1 Q e1 f1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG B2 (HL2,sL2) (HK2,sK2) (HR2,sR2) u2 v2 P2 m2 D2 h2 g2 Q e2 f2 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
      [(B1,(HL1,sL1),(HK1,sK1),(HR1,sR1),u1,v1)] [(B2,(HL2,sL2),(HK2,sK2),(HR2,sR2),u2,v2)]
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[c1020_sj_def] >>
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

(* aux for 10.20-c1: every critical pair of checkNewParameter with itself is joined at Q by addParameter on both sides *)
Theorem fagt_10_20_c1_aux_c3_sj:
  !Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
    c1020_cp mm_checkNewParameter mm_checkNewParameter Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) [mm_addParameter] [mm_addParameter]
Proof
  rewrite_tac[c1020_cp_def, mm_checkNewParameter_def, fagt_10_13_def] >> rpt strip_tac >>
  rewrite_tac[mm_addParameter_def] >>
  irule fagt_10_20_c1_aux_c3_join >>
  metis_tac[fagt_10_20_c1_aux_c3_undo]
QED
