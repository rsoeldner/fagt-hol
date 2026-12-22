Theory graph3_35c1

Ancestors graph3_35c3 graph3_35c4 graph3_35c5 graph3_32u1 graph3_16u1 hlr7_12c1 graph3_6u1 graph3_2 graph3_1 graph2_2 graph2_1 pred_set

(* aux for 3.35-c1: G1 overlap of setFlag and setTurn1 is a critical pair *)
Theorem fagt_3_35_c1_aux_cp1:
  tcritical_pair ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
    c35_G c35_tG c35_o1 c35_D1 c35_tD1 c35_k1 c35_f1 c35_P1 c35_tP1 c35_n1 c35_g1
    c35_o2 c35_D2 c35_tD2 c35_k2 c35_f2 c35_P2 c35_tP2 c35_n2 c35_g2
Proof
  assume_tac fagt_3_35_c3 >>
  fs[fagt_3_32_u1_t_def, fagt_3_16_u1_tparallel_def] >>
  irule f712_aux_typed_surj_epi >>
  simp[fagt_3_35_c3_aux_tm1b, fagt_3_35_c3_aux_tm2b, fagt_3_35_c3_aux_ty_c35_G,
       fagt_3_35_c3_aux_wf_c35_G] >>
  `is_tprod ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r /\
   is_tprod ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r` by
    simp[fagt_3_6_u1_aux_setFlag_tprod, fagt_3_6_u1_aux_setTurn1_tprod] >>
  fs[is_tprod_def] >>
  PURE_REWRITE_TAC[c35_G_def, c35_o1_def, c35_o2_def, sf_L_def, st1_L_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
    pred_setTheory.INSERT_UNION_EQ, pred_setTheory.UNION_EMPTY] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.EXTENSION] >>
  rpt strip_tac >> EQ_TAC >> rw[]
QED

(* aux for 3.35-c1: G2 overlap of setFlag and setTurn1 is a critical pair *)
Theorem fagt_3_35_c1_aux_cp2:
  tcritical_pair ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
    c45_G c45_tG c45_o1 c45_D1 c45_tD1 c45_k1 c45_f1 c45_P1 c45_tP1 c45_n1 c45_g1
    c45_o2 c45_D2 c45_tD2 c45_k2 c45_f2 c45_P2 c45_tP2 c45_n2 c45_g2
Proof
  assume_tac fagt_3_35_c4 >>
  fs[fagt_3_32_u1_t_def, fagt_3_16_u1_tparallel_def] >>
  irule f712_aux_typed_surj_epi >>
  simp[fagt_3_35_c4_aux_tm1b, fagt_3_35_c4_aux_tm2b, fagt_3_35_c4_aux_ty_c45_G,
       fagt_3_35_c4_aux_wf_c45_G] >>
  `is_tprod ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r /\
   is_tprod ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r` by
    simp[fagt_3_6_u1_aux_setFlag_tprod, fagt_3_6_u1_aux_setTurn1_tprod] >>
  fs[is_tprod_def] >>
  PURE_REWRITE_TAC[c45_G_def, c45_o1_def, c45_o2_def, sf_L_def, st1_L_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
    pred_setTheory.INSERT_UNION_EQ, pred_setTheory.UNION_EMPTY] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.EXTENSION] >>
  rpt strip_tac >> EQ_TAC >> rw[]
QED

(* Claim 3.35-c1 p61 l21 | deps: 3.32-u1, Def 3.15, Ex 3.6, Constr 3.6-u1, Claim 3.35-c3, Claim 3.35-c4, Claim 3.35-c5 | proof: own *)
Theorem fagt_3_35_c1:
  (!G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
     tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
       G tG o1 D1 tD1 k1 f1 P1 tP1 n1 g1 /\
     tdpo_step ME_TG st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
       G tG o2 D2 tD2 k2 f2 P2 tP2 n2 g2 /\
     gmor_inj sf_L G o1 /\ gmor_inj st1_L G o2 ==>
     (tparallel_dependent ME_TG
        sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r G tG o1
        D1 tD1 k1 f1 P1 tP1 n1 g1
        st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r o2
        D2 tD2 k2 f2 P2 tP2 n2 g2 <=> o1.fE 0 = o2.fE 0)) /\
  tcritical_pair ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
    c35_G c35_tG c35_o1 c35_D1 c35_tD1 c35_k1 c35_f1 c35_P1 c35_tP1 c35_n1 c35_g1
    c35_o2 c35_D2 c35_tD2 c35_k2 c35_f2 c35_P2 c35_tP2 c35_n2 c35_g2 /\
  tcritical_pair ME_TG
    sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
    st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
    c45_G c45_tG c45_o1 c45_D1 c45_tD1 c45_k1 c45_f1 c45_P1 c45_tP1 c45_n1 c45_g1
    c45_o2 c45_D2 c45_tD2 c45_k2 c45_f2 c45_P2 c45_tP2 c45_n2 c45_g2
Proof
  simp[fagt_3_35_c5, fagt_3_35_c1_aux_cp1, fagt_3_35_c1_aux_cp2]
QED
