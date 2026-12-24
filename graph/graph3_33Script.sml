Theory graph3_33

Ancestors graph3_32u1 graph3_20 hlr7_1c2 hlr6_22 hlr6_20 hlr6_19c1 hlr6_7 hlr6_4 hlr5_27 hlr5_25 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 agraph11_11 graph3_2 graph3_1 graph2_2 graph2_1 catA_1b catA_1 pred_set

(* aux for 3.33: Lem 6.22 with the squares of its extension diagrams *)
Theorem fagt_3_33_aux_1:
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
    ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 d1 t2 u2 v2 w2 z2 d2.
      is_parallel_dependent C M
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (K0,N1,P1) (o1,t1,u1,v1,w1)
        (N2,P2) (o2,t2,u2,v2,w2) /\
      (o1,o2) IN E' /\
      m IN C.hom K0 G /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\
      C.comp L2 K0 G m o2 = m2 /\
      is_pushout C (N1,K0,D1,G) (v1,d1) (f1,m) /\
      is_pushout C (N1,P1,D1,H1) (w1,d1) (g1,z1) /\
      C.comp K1 N1 D1 d1 t1 = k1 /\ C.comp R1 P1 H1 z1 u1 = n1 /\
      is_pushout C (N2,K0,D2,G) (v2,d2) (f2,m) /\
      is_pushout C (N2,P2,D2,H2) (w2,d2) (g2,z2) /\
      C.comp K2 N2 D2 d2 t2 = k2 /\ C.comp R2 P2 H2 z2 u2 = n2 /\
      is_extension_diagram C M [(L1,K1,R1,l1,r1)] K0 G m P1 H1 z1 /\
      is_extension_diagram C M [(L2,K2,R2,l2,r2)] K0 G m P2 H2 z2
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
                `t1`,`u1`,`v1`,`w1`,`z1`,`delta1`,
                `t2`,`u2`,`v2`,`w2`,`z2`,`delta2`] >>
  fs[]
QED

(* aux for 3.33: the morphisms of a pushout of the tagged category are tagged *)
Theorem fagt_3_33_aux_2:
  !C A B Cc D f g f' g'.
    is_pushout (tag_cat C) (A,B,Cc,D) (f,g) (f',g') ==>
    ?f0 g0 f0' g0'. f = (A,(f0,B)) /\ g = (A,(g0,Cc)) /\
                    f' = (Cc,(f0',D)) /\ g' = (B,(g0',D))
Proof
  simp[fagt_2_16_def, fagt_11_11_aux_1] >> rpt strip_tac >> gvs[]
QED

(* aux for 3.33: Lem 6.22 for double pushouts over monomorphisms, M' = M *)
Theorem fagt_3_33_aux_3:
  !C EP.
    is_category C /\ is_adhesive_category C /\
    (!A1 A2 Cc f1 f2.
       A1 IN C.obj /\ A2 IN C.obj /\ Cc IN C.obj /\
       f1 IN C.hom A1 Cc /\ f2 IN C.hom A2 Cc ==>
       ?K e1 e2 m.
         K IN C.obj /\ e1 IN C.hom A1 K /\ e2 IN C.hom A2 K /\
         EP A1 A2 K e1 e2 /\ mono C K Cc m /\
         C.comp A1 K Cc m e1 = f1 /\ C.comp A2 K Cc m e2 = f2) ==>
    !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 H2
     m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
      mono_dpo C (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
      mono_dpo C (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
      ~(?i j. i IN C.hom L1 D2 /\ j IN C.hom L2 D1 /\
              C.comp L1 D2 G f2 i = m1 /\ C.comp L2 D1 G f1 j = m2) ==>
      ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 d1 t2 u2 v2 w2 z2 d2.
        mono_dpo C (L1,K1,R1,l1,r1) (K0,N1,P1) (o1,t1,u1,v1,w1) /\
        mono_dpo C (L2,K2,R2,l2,r2) (K0,N2,P2) (o2,t2,u2,v2,w2) /\
        ~(?i j. i IN C.hom L1 N2 /\ j IN C.hom L2 N1 /\
                C.comp L1 N2 K0 v2 i = o1 /\ C.comp L2 N1 K0 v1 j = o2) /\
        EP L1 L2 K0 o1 o2 /\ mono C K0 G m /\
        C.comp L1 K0 G m o1 = m1 /\ C.comp L2 K0 G m o2 = m2 /\
        is_pushout C (N1,K0,D1,G) (v1,d1) (f1,m) /\
        is_pushout C (N1,P1,D1,H1) (w1,d1) (g1,z1) /\
        C.comp K1 N1 D1 d1 t1 = k1 /\ C.comp R1 P1 H1 z1 u1 = n1 /\
        is_pushout C (N2,K0,D2,G) (v2,d2) (f2,m) /\
        is_pushout C (N2,P2,D2,H2) (w2,d2) (g2,z2) /\
        C.comp K2 N2 D2 d2 t2 = k2 /\ C.comp R2 P2 H2 z2 u2 = n2 /\
        is_extension_diagram (tag_cat C) (tag_mono C)
          [(L1,K1,R1,(K1,(l1,L1)),(K1,(r1,R1)))]
          K0 G (K0,(m,G)) P1 H1 (P1,(z1,H1)) /\
        is_extension_diagram (tag_cat C) (tag_mono C)
          [(L2,K2,R2,(K2,(l2,L2)),(K2,(r2,R2)))]
          K0 G (K0,(m,G)) P2 H2 (P2,(z2,H2))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `is_category (tag_cat C) /\
   is_adhesive_hlr_category (tag_cat C) (tag_mono C)`
    by simp[fagt_11_11_aux_3, fagt_3_20_aux_2] >>
  qabbrev_tac `E' = {(h1,h2) | ?A1 A2 K e1 e2.
     h1 = (A1,((e1:'a),(K:'b))) /\ h2 = (A2,(e2,K)) /\ EP A1 A2 K e1 e2}` >>
  qspecl_then [`tag_cat C`,`tag_mono C`,`{}`,`E'`,`tag_mono C`,
     `L1`,`K1`,`R1`,`(K1,(l1,L1))`,`(K1,(r1,R1))`,
     `L2`,`K2`,`R2`,`(K2,(l2,L2))`,`(K2,(r2,R2))`,
     `G`,`D1`,`H1`,`D2`,`H2`,
     `(L1,(m1,G))`,`(K1,(k1,D1))`,`(R1,(n1,H1))`,`(D1,(f1,G))`,`(D1,(g1,H1))`,
     `(L2,(m2,G))`,`(K2,(k2,D2))`,`(R2,(n2,H2))`,`(D2,(f2,G))`,`(D2,(g2,H2))`]
    mp_tac fagt_3_33_aux_1 >>
  impl_tac
  >- (asm_rewrite_tac[fagt_5_4_ahs_def, fagt_5_10_u1_par_def, fagt_5_9_par_def,
                      fagt_3_20_aux_3] >>
      rpt conj_tac
      >- simp[]
      >- (simp[fagt_5_25_def, fagt_11_11_aux_1, PULL_EXISTS, Abbr `E'`,
               tag_mono_def] >>
          rpt strip_tac >>
          first_x_assum (qspecl_then [`A1`,`A2`,`Cc`,`f`,`f'`] mp_tac) >>
          simp[] >> strip_tac >>
          qexistsl_tac [`K'`,`e1`,`e2`,`m`] >> fs[fagt_A_12_def] >> first_assum ACCEPT_TAC)
      >- (irule e71_aux_decomp >> simp[fagt_6_4_aux_adh_weak])
      >> simp[fagt_11_11_aux_1, PULL_EXISTS] >> rpt strip_tac >>
      CCONTR_TAC >> gvs[] >> metis_tac[]) >>
  rewrite_tac[fagt_5_10_u1_par_def, fagt_5_9_par_def] >> strip_tac >>
  imp_res_tac fagt_3_20_aux_4 >> imp_res_tac fagt_3_33_aux_2 >>
  gvs[fagt_3_20_aux_3, fagt_11_11_aux_6] >>
  gvs[fagt_11_11_aux_1, Abbr `E'`, tag_mono_def] >>
  qexistsl_tac [`K0`,`m0'`,`m0`,`g0'5'`,`N1`,`P1`,`N2`,`P2`,
                `k0'`,`n0'`,`f0'`,`f0'6'`,`g0'7'`,`g0'6'`,
                `k0`,`n0`,`f0`,`f0''`,`g0'3'`,`g0''`] >>
  asm_rewrite_tac[] >> rpt strip_tac >> CCONTR_TAC >>
  first_x_assum (qspecl_then [`(L1,(i,N2))`,`(L2,(j,N1))`] mp_tac) >>
  gvs[]
QED
