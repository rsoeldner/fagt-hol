Theory hlr6_28

Ancestors hlr6_28a hlr6_26 hlr6_24 hlr6_22 hlr6_20 hlr6_19c1 hlr6_19u1 hlr6_18 hlr6_16 hlr6_14 hlr6_12 hlr6_9 hlr6_7 hlr6_6u1 hlr6_5 hlr6_5u1 hlr6_4 hlr6_1 hlr6_25c1 hlr5_27 hlr5_25 hlr5_12 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 graph2_2 graph2_2b catA_1b catA_1 pred_set list

(* aux for 6.28: b'3 = z3 o b3 satisfies v3 o b'3 = w1 o b1, from (2) and z1 o b3 = b1 *)
Theorem fagt_6_28_aux_cons:
  !(C : ('o,'m) cat) B N N1 N3 P1 b3 z1 z3 v3 w1 b1.
    is_category C /\ B IN C.obj /\ N IN C.obj /\ N1 IN C.obj /\
    N3 IN C.obj /\ P1 IN C.obj /\
    b3 IN C.hom B N /\ z1 IN C.hom N N1 /\ z3 IN C.hom N N3 /\
    v3 IN C.hom N3 P1 /\ w1 IN C.hom N1 P1 /\
    C.comp N N3 P1 v3 z3 = C.comp N N1 P1 w1 z1 /\
    C.comp B N N1 z1 b3 = b1 ==>
    C.comp B N3 P1 v3 (C.comp B N N3 z3 b3) = C.comp B N1 P1 w1 b1
Proof
  rpt strip_tac >> fs[fagt_A_1_def] >>
  `C.comp B N3 P1 v3 (C.comp B N N3 z3 b3) = C.comp B N P1 (C.comp N N3 P1 v3 z3) b3`
    by metis_tac[] >>
  `C.comp B N1 P1 w1 (C.comp B N N1 z1 b3) = C.comp B N P1 (C.comp N N1 P1 w1 z1) b3`
    by metis_tac[] >>
  metis_tac[]
QED

(* aux for 6.28: step 2, Lemma 6.22 with the pushouts of its two extension diagrams *)
Theorem fagt_6_28_aux_cp:
  !(C : ('o,'m) cat) M P E' M'
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\
    is_ahs C M P /\
    has_pair_factorization C E' M' /\
    has_M_Mprime_po_pb_decomp C M M' /\
    is_parallel_dependent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 t2 u2 v2 w2 z2 e1 e2.
      is_parallel_dependent C M
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (K0,N1,P1) (o1,t1,u1,v1,w1)
        (N2,P2) (o2,t2,u2,v2,w2) /\
      (o1,o2) IN E' /\
      m IN C.hom K0 G /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\
      C.comp L2 K0 G m o2 = m2 /\
      K0 IN C.obj /\
      is_pushout C (N1,K0,D1,G) (v1,e1) (f1,m) /\
      is_pushout C (N1,P1,D1,H1) (w1,e1) (g1,z1) /\
      is_pushout C (N2,K0,D2,G) (v2,e2) (f2,m) /\
      is_pushout C (N2,P2,D2,H2) (w2,e2) (g2,z2)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_ahs C M P`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_4_ahs_def] th)) >>
  qpat_x_assum `is_parallel_dependent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_10_u1_par_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  `?K0 o1 o2 m.
      K0 IN C.obj /\ o1 IN C.hom L1 K0 /\ o2 IN C.hom L2 K0 /\
      m IN C.hom K0 G /\ (o1,o2) IN E' /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\ C.comp L2 K0 G m o2 = m2` by
    (qspecl_then [`C`,`E'`,`M'`,`L1`,`L2`,`G`,`m1`,`m2`] mp_tac
       e6_22_aux_pf >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `?P1 N1 t1 u1 v1 w1 delta1 z1.
      is_direct_trans C M (L1,K1,R1,l1,r1) (K0,N1,P1) (o1,t1,u1,v1,w1) /\
      is_pullback C (N1,K0,D1,G) (f1,m) (v1,delta1) /\
      is_pushout C (N1,K0,D1,G) (v1,delta1) (f1,m) /\
      is_pushout C (N1,P1,D1,H1) (w1,delta1) (g1,z1) /\
      C.comp K1 N1 D1 delta1 t1 = k1 /\
      C.comp R1 P1 H1 z1 u1 = n1 /\
      C.comp N1 P1 H1 z1 w1 = C.comp N1 D1 H1 g1 delta1 /\
      is_extension_diagram C M [(L1,K1,R1,l1,r1)] K0 G m P1 H1 z1` by
    (qspecl_then [`C`,`M`,`M'`,
       `L1`,`K1`,`R1`,`l1`,`r1`,
       `G`,`D1`,`H1`,`m1`,`k1`,`n1`,`f1`,`g1`,
       `m`,`K0`,`o1`] mp_tac fagt_6_19_c1 >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     disch_then strip_assume_tac >>
     qexistsl_tac [`H`,`D`,`k`,`n`,`f`,`g`,`d`,`h`] >> fs[]) >>
  pop_assum strip_assume_tac >>
  `?P2 N2 t2 u2 v2 w2 delta2 z2.
      is_direct_trans C M (L2,K2,R2,l2,r2) (K0,N2,P2) (o2,t2,u2,v2,w2) /\
      is_pullback C (N2,K0,D2,G) (f2,m) (v2,delta2) /\
      is_pushout C (N2,K0,D2,G) (v2,delta2) (f2,m) /\
      is_pushout C (N2,P2,D2,H2) (w2,delta2) (g2,z2) /\
      C.comp K2 N2 D2 delta2 t2 = k2 /\
      C.comp R2 P2 H2 z2 u2 = n2 /\
      C.comp N2 P2 H2 z2 w2 = C.comp N2 D2 H2 g2 delta2 /\
      is_extension_diagram C M [(L2,K2,R2,l2,r2)] K0 G m P2 H2 z2` by
    (qspecl_then [`C`,`M`,`M'`,
       `L2`,`K2`,`R2`,`l2`,`r2`,
       `G`,`D2`,`H2`,`m2`,`k2`,`n2`,`f2`,`g2`,
       `m`,`K0`,`o2`] mp_tac fagt_6_19_c1 >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     disch_then strip_assume_tac >>
     qexistsl_tac [`H`,`D`,`k`,`n`,`f`,`g`,`d`,`h`] >> fs[]) >>
  pop_assum strip_assume_tac >>
  `~is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (K0,N1,P1) (o1,t1,u1,v1,w1) (N2,P2) (o2,t2,u2,v2,w2)` by
    (qspecl_then [`C`,`M`,
       `L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,
       `K0`,`N1`,`P1`,`N2`,`P2`,`G`,`D1`,`H1`,`D2`,`H2`,
       `o1`,`t1`,`u1`,`v1`,`w1`,`o2`,`t2`,`u2`,`v2`,`w2`,
       `m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`,
       `m`,`delta1`,`delta2`] mp_tac e6_22_aux_par >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `is_parallel_dependent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (K0,N1,P1) (o1,t1,u1,v1,w1) (N2,P2) (o2,t2,u2,v2,w2)` by
    (rw[fagt_5_10_u1_par_def] >> fs[]) >>
  qexistsl_tac [`K0`,`o1`,`o2`,`m`,`N1`,`P1`,`N2`,`P2`,
                `t1`,`u1`,`v1`,`w1`,`z1`,`t2`,`u2`,`v2`,`w2`,`z2`,`delta1`,`delta2`] >>
  fs[]
QED

(* aux for 6.28: steps 4 to 6 and 9, 11 for one side *)
Theorem fagt_6_28_aux_half:
  !(C : ('o,'m) cat) M M' P ts K0 G m B Cc b u c N1 D1 P1 H1 v1 e f1 w1 g1 q
     N3 K' v3 w3 N z1 z3.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    po_closed_along_M C M M' /\ pb_closed_along_M C M M' /\
    (!X Y f. X IN C.obj /\ Y IN C.obj /\ f IN C.hom X Y /\ f IN M' ==>
             ?B0 C0 b0 u0 c0. is_initial_pushout C M X Y f B0 C0 b0 u0 c0) /\
    is_initial_pushout C M K0 G m B Cc b u c /\ m IN M' /\
    is_pushout C (N1,K0,D1,G) (v1,e) (f1,m) /\ v1 IN M /\
    is_pushout C (N1,P1,D1,H1) (w1,e) (g1,q) /\ w1 IN M /\
    derived_span C M ts P1 N3 K' v3 w3 /\ (!x. MEM x ts ==> FST x IN P) /\
    N IN C.obj /\ z1 IN C.hom N N1 /\ z1 IN M /\ z3 IN C.hom N N3 /\
    C.comp N N1 P1 w1 z1 = C.comp N N3 P1 v3 z3 ==>
    ?b1. b1 IN C.hom B N1 /\ b1 IN M /\ C.comp B N1 K0 v1 b1 = b /\
         !b3. b3 IN C.hom B N /\ C.comp B N N1 z1 b3 = b1 ==>
              ?X kn cn.
                is_transformation_P C M P H1 X /\
                is_pushout C (B,K',Cc,X)
                  (C.comp B N3 K' w3 (C.comp B N N3 z3 b3),u) (cn,kn)
Proof
  rpt strip_tac >>
  `B IN C.obj /\ N1 IN C.obj /\ P1 IN C.obj /\ w1 IN C.hom N1 P1` by
    fs[fagt_A_17_def, fagt_6_1_def] >>
  (* 4, 5, 6 *)
  qspecl_then [`C`,`M`,`M'`,`K0`,`G`,`P1`,`H1`,`N1`,`D1`,`B`,`Cc`,`m`,`v1`,`w1`,
               `e`,`f1`,`g1`,`q`,`b`,`u`,`c`] mp_tac fagt_6_5 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`b1`,`c1`] strip_assume_tac) >>
  qexists_tac `b1` >> asm_rewrite_tac[] >> rpt strip_tac >>
  `is_pushout C (B,P1,Cc,H1) (C.comp B N1 P1 w1 b1,u)
     (C.comp Cc D1 H1 g1 c1,q)` by fs[fagt_6_1_def] >>
  `N3 IN C.obj /\ K' IN C.obj /\ v3 IN C.hom N3 P1 /\ w3 IN C.hom N3 K'` by
    metis_tac[fagt_6_14_aux_span_hom] >>
  (* 3 *)
  `C.id P1 IN M` by metis_tac[fagt_6_16_aux_id_M] >>
  `v3 IN M` by metis_tac[fagt_6_28_aux_span_M] >>
  `C.comp N N1 P1 w1 z1 IN M` by metis_tac[fagt_6_5_u1_aux_M_comp] >>
  `z3 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     qpat_x_assum `!A B Cc f g. _ ==> f IN M`
       (qspecl_then [`N`,`N3`,`P1`,`z3`,`v3`] mp_tac) >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  (* 8 *)
  `b3 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     qpat_x_assum `!A B Cc f g. _ ==> f IN M`
       (qspecl_then [`B`,`N`,`N1`,`b3`,`z1`] mp_tac) >> asm_rewrite_tac[]) >>
  (* 9 *)
  `C.comp B N N3 z3 b3 IN C.hom B N3` by metis_tac[fagt_6_25_c1_aux_hom_comp] >>
  `C.comp B N N3 z3 b3 IN M` by metis_tac[fagt_6_5_u1_aux_M_comp] >>
  `C.comp B N3 P1 v3 (C.comp B N N3 z3 b3) = C.comp B N1 P1 w1 b1` by
    (irule fagt_6_28_aux_cons >> asm_rewrite_tac[] >>
     qexistsl_tac [`z1`] >> asm_rewrite_tac[]) >>
  (* 11 *)
  irule fagt_6_28_aux_side >> asm_rewrite_tac[] >>
  qexistsl_tac [`P1`,`C.comp Cc D1 H1 g1 c1`,`q`,`ts`,`v3`] >> asm_rewrite_tac[]
QED

(* aux for 6.28: the theorem for two given direct transformations *)
Theorem fagt_6_28_aux_main:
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
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) ==>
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
  impl_tac >- asm_rewrite_tac[fagt_6_20_def] >>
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

(* Thm 6.28 p147 l6 | deps: Thm 5.12, Lem 6.22, Def 6.26, Def 6.20, Def 6.24, Lem 6.5, Def 6.1, Def 6.12, Thm 6.14, Thm 6.16, Def 6.7, Def 6.9, Def 5.9, Def 5.10-u1, Def 5.25, Def 5.27, Assum 6.19-u1, Def 6.6-u1, Def 5.4, Def 4.9, Def 4.13, Def A.22 | proof: own *)
Theorem fagt_6_28:
  !(C : ('o,'m) cat) M P E' M'.
    is_category C /\ is_ahs C M P /\
    has_pair_factorization C E' M' /\
    mprime_closed_along_M C M M' /\
    (!X Y f. X IN C.obj /\ Y IN C.obj /\ f IN C.hom X Y /\ f IN M' ==>
             ?B0 C0 b0 u0 c0. is_initial_pushout C M X Y f B0 C0 b0 u0 c0) /\
    has_M_Mprime_po_pb_decomp C M M' /\
    (!p1 p2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
       p1 IN P /\ p2 IN P /\
       is_critical_pair C M P E' M' p1 p2 (K,D1,P1)
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) ==>
       is_strictly_confluent_pair C M P E' M' p1 p2 (K,D1,P1)
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2)) ==>
    is_locally_confluent C M P
Proof
  rpt strip_tac >> asm_rewrite_tac[fagt_6_24_local_def] >> rpt gen_tac >>
  PairCases_on `p1` >> PairCases_on `p2` >> PairCases_on `d1` >>
  PairCases_on `d2` >> strip_tac >>
  irule fagt_6_28_aux_main >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  metis_tac[]
QED
