Theory agraph10_19c1

Ancestors agraph10_18 agraph10_17 agraph10_14 agraph10_13 agraph10_10 agraph11_17 agraph11_11 agraph11_5 agraph11_3 agraph9_5c1 agraph9_20 agraph9_4 agraph9_2 hlr6_28 hlr6_28a hlr6_26 hlr6_24 hlr6_22 hlr6_20 hlr6_19c1 hlr6_19u1 hlr6_18 hlr6_16 hlr6_14 hlr6_12 hlr6_9 hlr6_7 hlr6_6u1 hlr6_5 hlr6_5u1 hlr6_4 hlr6_1 hlr6_25c1 hlr5_27 hlr5_25 hlr5_12 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 graph2_2 graph2_2b catA_1b catA_1 pred_set list relation pair

(* aux for 10.19-c1: Thm 6.28 for two direct transformations of one G, using only the critical pairs with an M'-morphism into G *)
Theorem fagt_10_19_c1_aux_main:
  !(C : ('o,'m) cat) M P E' M'
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\ is_ahs C M P /\
    has_pair_factorization C E' M' /\
    mprime_closed_along_M C M M' /\
    (!X Y f. X IN C.obj /\ Y IN C.obj /\ f IN C.hom X Y /\ f IN M' ==>
             ?B0 C0 b0 u0 c0. is_initial_pushout C M X Y f B0 C0 b0 u0 c0) /\
    has_M_Mprime_po_pb_decomp C M M' /\
    (!p1 p2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
       p1 IN P /\ p2 IN P /\
       is_critical_pair C M P E' M' p1 p2 (K,D1,P1)
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) /\
       (?m. m IN C.hom K G /\ m IN M') ==>
       is_strictly_confluent_pair C M P E' M' p1 p2 (K,D1,P1)
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2)) /\
    (L1,K1,R1,l1,r1) IN P /\ (L2,K2,R2,l2,r2) IN P /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) ==>
    ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    (fs[fagt_5_4_ahs_def] >> metis_tac[fagt_6_4_aux_adh_weak]) >>
  (* 1 *)
  Cases_on `is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
              (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)`
  >- (qspecl_then [`C`,`M`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,
                   `G`,`D1`,`H1`,`D2`,`H2`,`m1`,`k1`,`n1`,`f1`,`g1`,
                   `m2`,`k2`,`n2`,`f2`,`g2`] mp_tac (CONJUNCT1 fagt_5_12) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `G' IN C.obj` by fs[fagt_5_2_def] >>
      `is_transformation_P C M P G' G'` by
        metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl] >>
      metis_tac[is_transformation_P_rules]) >>
  (* 2 *)
  `is_parallel_dependent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
     (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)` by
    asm_rewrite_tac[fagt_5_10_u1_par_def] >>
  qspecl_then [`C`,`M`,`P`,`E'`,`M'`,`L1`,`K1`,`R1`,`l1`,`r1`,
               `L2`,`K2`,`R2`,`l2`,`r2`,`G`,`D1`,`H1`,`D2`,`H2`,
               `m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`]
    mp_tac fagt_6_28_aux_cp >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`K0`,`o1`,`o2`,`m`,`N1`,`P1`,`N2`,`P2`,
    `t1`,`u1`,`v1`,`w1`,`q1`,`t2`,`u2`,`v2`,`w2`,`q2`,`e1`,`e2`] strip_assume_tac) >>
  first_x_assum (qspecl_then [`(L1,K1,R1,l1,r1)`,`(L2,K2,R2,l2,r2)`,`K0`,`N1`,`P1`,
    `o1`,`t1`,`u1`,`v1`,`w1`,`N2`,`P2`,`o2`,`t2`,`u2`,`v2`,`w2`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[fagt_6_20_def] >> metis_tac[]) >>
  rewrite_tac[fagt_6_26_def] >> strip_tac >>
  `po_closed_along_M C M M' /\ pb_closed_along_M C M M'` by
    fs[fagt_6_19_u1_def] >>
  `v1 IN M /\ w1 IN M /\ v2 IN M /\ w2 IN M` by
    (qpat_x_assum `is_parallel_dependent C M _ _ (K0,N1,P1) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_5_10_u1_par_def, fagt_5_2_def, fagt_5_1_def]) >>
     metis_tac[fagt_6_5_u1_aux_po_M]) >>
  (* 3 *)
  `N IN C.obj /\ N1 IN C.obj /\ N2 IN C.obj /\ z1 IN C.hom N N1 /\
   z2 IN C.hom N N2 /\ v1 IN C.hom N1 K0 /\ v2 IN C.hom N2 K0` by
    fs[fagt_A_22_def] >>
  `z1 IN M /\ z2 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  (* 4 *)
  `G IN C.obj` by fs[fagt_5_2_def] >>
  `?B Cc b u c. is_initial_pushout C M K0 G m B Cc b u c` by metis_tac[] >>
  (* 5, 6, 9 *)
  qspecl_then [`C`,`M`,`M'`,`P`,`ts1`,`K0`,`G`,`m`,`B`,`Cc`,`b`,`u`,`c`,
               `N1`,`D1`,`P1`,`H1`,`v1`,`e1`,`f1`,`w1`,`g1`,`q1`,
               `N3`,`K'`,`v3`,`w3`,`N`,`z1`,`z3`] mp_tac fagt_6_28_aux_half >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `b1` strip_assume_tac) >>
  (* 7, 10 *)
  qspecl_then [`C`,`M`,`M'`,`P`,`ts2`,`K0`,`G`,`m`,`B`,`Cc`,`b`,`u`,`c`,
               `N2`,`D2`,`P2`,`H2`,`v2`,`e2`,`f2`,`w2`,`g2`,`q2`,
               `N4`,`K'`,`v4`,`w4`,`N`,`z2`,`z4`] mp_tac fagt_6_28_aux_half >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `b2` strip_assume_tac) >>
  (* 8 *)
  `B IN C.obj` by fs[fagt_6_1_def] >>
  `?b3. b3 IN C.hom B N /\ C.comp B N N1 z1 b3 = b1 /\
        C.comp B N N2 z2 b3 = b2` by
    (irule fagt_6_18_aux_pullback_med >> asm_rewrite_tac[] >> metis_tac[]) >>
  (* 11 *)
  first_x_assum (qspec_then `b3` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`X2`,`kn2`,`cn2`] strip_assume_tac) >>
  first_x_assum (qspec_then `b3` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`X1`,`kn1`,`cn1`] strip_assume_tac) >>
  (* 12 *)
  `N3 IN C.obj /\ N4 IN C.obj /\ K' IN C.obj /\ w3 IN C.hom N3 K' /\
   w4 IN C.hom N4 K'` by metis_tac[fagt_6_14_aux_span_hom] >>
  `C.comp B N3 K' w3 (C.comp B N N3 z3 b3) =
   C.comp B N K' (C.comp N N3 K' w3 z3) b3` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  `C.comp B N4 K' w4 (C.comp B N N4 z4 b3) =
   C.comp B N K' (C.comp N N4 K' w4 z4) b3` by
    metis_tac[fagt_6_25_c1_aux_assoc] >>
  irule fagt_6_28_aux_join >> asm_rewrite_tac[] >> metis_tac[]
QED

(* Claim 10.19-c1 p219 l43 | deps: Thm 10.18, Lem 10.14, Def 10.17, Def 10.13, Thm 6.28, Def 9.4, Def 9.2 | proof: own *)
Theorem fagt_10_19_c1:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P S E' M'.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_grammar ((SIG,Sd,zc,TG,P),S) /\
    fagt_9_20 SIG Sd zc TG E' M' /\
    mprime_closed_along_M (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M' /\
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M' /\
    (!A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
      A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
      K0 o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
       (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) IN P /\
       (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) IN P /\
       attr_critical_pair SIG Sd zc TG E' M'
         (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
       (?G m. G IN typed_attr_language ((SIG,Sd,zc,TG,P),S) /\
              m IN (AGraphs_ATG SIG Sd zc TG).hom K0 G /\ m IN M') ==>
       attr_strictly_confluent_pair SIG Sd zc TG P E' M'
         (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)) ==>
    !G H1 H2.
      G IN typed_attr_language ((SIG,Sd,zc,TG,P),S) /\
      attr_gt_direct SIG Sd zc TG P G H1 /\
      attr_gt_direct SIG Sd zc TG P G H2 ==>
      ?X. attr_gt_star SIG Sd zc TG P H1 X /\ attr_gt_star SIG Sd zc TG P H2 X
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `is_typed_attr_gts SIG Sd zc TG P` by fs[fagt_9_4_grammar_def] >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_ahs (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) (c95_prods SIG Sd zc TG P)` by
    (mp_tac (Q.SPECL [`SIG`,`Sd`,`zc`,`TG`,`P`] fagt_9_5_c1) >>
     asm_rewrite_tac[fagt_11_5_ag_def] >> strip_tac) >>
  `!X Y f. X IN (AGraphs_ATG SIG Sd zc TG).obj /\ Y IN (AGraphs_ATG SIG Sd zc TG).obj /\
           f IN (AGraphs_ATG SIG Sd zc TG).hom X Y ==>
           ?B0 C0 b0 u0 c0. is_initial_pushout (AGraphs_ATG SIG Sd zc TG)
             (agraphs_atg_M SIG Sd zc TG) X Y f B0 C0 b0 u0 c0` by
    (rpt strip_tac >> irule (CONJUNCT2 fagt_11_17) >> asm_rewrite_tac[]) >>
  `!p1 p2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
     p1 IN c95_prods SIG Sd zc TG P /\ p2 IN c95_prods SIG Sd zc TG P /\
     is_critical_pair (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
       (c95_prods SIG Sd zc TG P) E' M' p1 p2 (K,D1,P1)
       (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) /\
     (?m. m IN (AGraphs_ATG SIG Sd zc TG).hom K G /\ m IN M') ==>
     is_strictly_confluent_pair (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
       (c95_prods SIG Sd zc TG P) E' M' p1 p2 (K,D1,P1)
       (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2)` by
    (rpt gen_tac >> strip_tac >>
     `?q1 q2. q1 IN P /\ p1 = ag1010_prod q1 /\ q2 IN P /\ p2 = ag1010_prod q2` by
       metis_tac[fagt_10_18_aux_mem] >>
     rpt BasicProvers.VAR_EQ_TAC >>
     `?A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1. q1 = (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)` by
       metis_tac[pair_CASES] >>
     `?A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2. q2 = (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)` by
       metis_tac[pair_CASES] >>
     rpt BasicProvers.VAR_EQ_TAC >>
     drule_all fagt_10_18_aux_cp >> strip_tac >>
     qpat_x_assum `o1 = _` SUBST_ALL_TAC >> qpat_x_assum `n1 = _` SUBST_ALL_TAC >>
     qpat_x_assum `o2 = _` SUBST_ALL_TAC >> qpat_x_assum `n2 = _` SUBST_ALL_TAC >>
     irule fagt_10_18_aux_strict >> asm_rewrite_tac[] >> fs[] >> metis_tac[]) >>
  qpat_x_assum `attr_gt_direct _ _ _ _ _ G H1` mp_tac >>
  qpat_x_assum `attr_gt_direct _ _ _ _ _ G H2` mp_tac >>
  rewrite_tac[attr_gt_direct_def] >> rpt strip_tac >>
  imp_res_tac fagt_10_14_aux_step >>
  fs[GSYM fagt_11_11_aux_33, fagt_9_20_def] >>
  qmatch_asmsub_abbrev_tac `is_direct_trans _ _ pp1 (G,_,H1) dd1` >>
  qmatch_asmsub_abbrev_tac `is_direct_trans _ _ pp2 (G,_,H2) dd2` >>
  qmatch_asmsub_rename_tac `is_direct_trans _ _ pp1 (G,DD1,H1) dd1` >>
  qmatch_asmsub_rename_tac `is_direct_trans _ _ pp2 (G,DD2,H2) dd2` >>
  `pp1 IN c95_prods SIG Sd zc TG P /\ pp2 IN c95_prods SIG Sd zc TG P` by
    (conj_tac >> simp[Abbr`pp1`, Abbr`pp2`, c95_prods_def] >> metis_tac[]) >>
  `?Y. is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
         (c95_prods SIG Sd zc TG P) H1 Y /\
       is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
         (c95_prods SIG Sd zc TG P) H2 Y` by
    (qpat_x_assum `Abbrev (pp1 = _)` kall_tac >> qpat_x_assum `Abbrev (pp2 = _)` kall_tac >>
     qpat_x_assum `Abbrev (dd1 = _)` kall_tac >> qpat_x_assum `Abbrev (dd2 = _)` kall_tac >>
     `?L1 K1 R1 l1 r1. pp1 = (L1,K1,R1,l1,r1)` by metis_tac[pair_CASES] >>
     `?L2 K2 R2 l2 r2. pp2 = (L2,K2,R2,l2,r2)` by metis_tac[pair_CASES] >>
     `?m1 k1 n1 f1 g1. dd1 = (m1,k1,n1,f1,g1)` by metis_tac[pair_CASES] >>
     `?m2 k2 n2 f2 g2. dd2 = (m2,k2,n2,f2,g2)` by metis_tac[pair_CASES] >>
     rpt BasicProvers.VAR_EQ_TAC >>
     qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`,
                  `c95_prods SIG Sd zc TG P`,`E'`,`M'`,
                  `L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,
                  `G`,`DD1`,`H1`,`DD2`,`H2`,`m1`,`k1`,`n1`,`f1`,`g1`,
                  `m2`,`k2`,`n2`,`f2`,`g2`] mp_tac fagt_10_19_c1_aux_main >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]) >>
  metis_tac[fagt_10_18_aux_star]
QED
