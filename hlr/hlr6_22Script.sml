Theory hlr6_22

Ancestors hlr6_20 hlr6_19c1 hlr6_7 hlr6_4 hlr5_25 hlr5_27 hlr5_4 hlr5_10u1 hlr5_9 hlr5_2 hlr5_1 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 pred_set

(* aux for 6.22: parallel dependence descends to the factor *)
Theorem e6_22_aux_par:
  !(C : ('o,'m) cat) M
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    K0 N1 P1 N2 P2 G D1 H1 D2 H2
    o1 t1 u1 v1 w1 o2 t2 u2 v2 w2
    m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 m delta1 delta2.
    is_category C /\
    C.comp L1 K0 G m o1 = m1 /\
    C.comp L2 K0 G m o2 = m2 /\
    is_pullback C (N1,K0,D1,G) (f1,m) (v1,delta1) /\
    is_pullback C (N2,K0,D2,G) (f2,m) (v2,delta2) /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (K0,N1,P1) (o1,t1,u1,v1,w1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (K0,N2,P2) (o2,t2,u2,v2,w2) /\
    ~is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    ~is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (K0,N1,P1) (o1,t1,u1,v1,w1) (N2,P2) (o2,t2,u2,v2,w2)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback C (N1,K0,D1,G) (f1,m) (v1,delta1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  qpat_x_assum `is_pullback C (N2,K0,D2,G) (f2,m) (v2,delta2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L1,K1,R1,l1,r1) (K0,N1,P1) (o1,t1,u1,v1,w1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  qpat_x_assum `is_direct_trans C M (L2,K2,R2,l2,r2) (K0,N2,P2) (o2,t2,u2,v2,w2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def, fagt_5_1_def] th)) >>
  rpt strip_tac >>
  qpat_x_assum `is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (K0,N1,P1) (o1,t1,u1,v1,w1) (N2,P2) (o2,t2,u2,v2,w2)`
    (strip_assume_tac o REWRITE_RULE [fagt_5_9_par_def]) >>
  qabbrev_tac `ip = C.comp L1 N2 D2 delta2 i` >>
  qabbrev_tac `jp = C.comp L2 N1 D1 delta1 j` >>
  `ip IN C.hom L1 D2` by
    (simp[Abbr `ip`] >>
     qspecl_then [`C`,`L1`,`N2`,`D2`,`delta2`,`i`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `jp IN C.hom L2 D1` by
    (simp[Abbr `jp`] >>
     qspecl_then [`C`,`L2`,`N1`,`D1`,`delta1`,`j`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `C.comp L1 D2 G f2 ip = m1` by
    (simp[Abbr `ip`] >>
     `C.comp N2 D2 G f2 delta2 = C.comp N2 K0 G m v2` by fs[] >>
     `C.comp L1 D2 G f2 (C.comp L1 N2 D2 delta2 i) =
       C.comp L1 N2 G (C.comp N2 D2 G f2 delta2) i` by
       (qspecl_then [`C`,`L1`,`N2`,`D2`,`G`,`i`,`delta2`,`f2`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        strip_tac >> simp[]) >>
     `C.comp L1 N2 G (C.comp N2 K0 G m v2) i =
       C.comp L1 K0 G m (C.comp L1 N2 K0 v2 i)` by
       (qspecl_then [`C`,`L1`,`N2`,`K0`,`G`,`i`,`v2`,`m`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        strip_tac >> simp[]) >>
     fs[]) >>
  `C.comp L2 D1 G f1 jp = m2` by
    (simp[Abbr `jp`] >>
     `C.comp N1 D1 G f1 delta1 = C.comp N1 K0 G m v1` by fs[] >>
     `C.comp L2 D1 G f1 (C.comp L2 N1 D1 delta1 j) =
       C.comp L2 N1 G (C.comp N1 D1 G f1 delta1) j` by
       (qspecl_then [`C`,`L2`,`N1`,`D1`,`G`,`j`,`delta1`,`f1`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        strip_tac >> simp[]) >>
     `C.comp L2 N1 G (C.comp N1 K0 G m v1) j =
       C.comp L2 K0 G m (C.comp L2 N1 K0 v1 j)` by
       (qspecl_then [`C`,`L2`,`N1`,`K0`,`G`,`j`,`v1`,`m`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        strip_tac >> simp[]) >>
     fs[]) >>
  `is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)` by
    (PURE_REWRITE_TAC [fagt_5_9_par_def] >>
     rpt conj_tac >- fs[] >- fs[] >>
     qexistsl_tac [`ip`,`jp`] >> fs[]) >>
  fs[]
QED

(* aux for 6.22: Def 5.25 instantiated at two matches *)
Theorem e6_22_aux_pf:
  !(C : ('o,'m) cat) E' M' A1 A2 Cc f1 f2.
    has_pair_factorization C E' M' /\
    A1 IN C.obj /\ A2 IN C.obj /\ Cc IN C.obj /\
    f1 IN C.hom A1 Cc /\ f2 IN C.hom A2 Cc ==>
    ?K e1 e2 m.
      K IN C.obj /\ e1 IN C.hom A1 K /\ e2 IN C.hom A2 K /\
      m IN C.hom K Cc /\ (e1,e2) IN E' /\ m IN M' /\
      C.comp A1 K Cc m e1 = f1 /\ C.comp A2 K Cc m e2 = f2
Proof
  rpt strip_tac >>
  qpat_x_assum `has_pair_factorization C E' M'`
    (strip_assume_tac o REWRITE_RULE [fagt_5_25_def]) >>
  first_x_assum (qspecl_then [`A1`,`A2`,`Cc`,`f1`,`f2`] mp_tac) >>
  impl_tac >- fs[] >>
  simp[]
QED

(* Claim 6.22 p142 l24 | deps: Def 5.25, Def 5.27, Def 6.20, Assum 6.19-u1, Def 5.9, Def 5.10-u1, Def 5.2, Def 5.4, Def 6.7, Lemma A.21, Def A.17, Def A.22, Def 4.9 | proof: book *)
Theorem fagt_6_22:
  !(C : ('o,'m) cat) M P E' M'
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\
    is_ahs C M P /\
    mprime_closed_along_M C M M' /\
    has_pair_factorization C E' M' /\
    has_M_Mprime_po_pb_decomp C M M' /\
    is_parallel_dependent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 t2 u2 v2 w2 z2.
      is_critical_pair C M P E' M'
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (K0,N1,P1) (o1,t1,u1,v1,w1)
        (N2,P2) (o2,t2,u2,v2,w2) /\
      m IN C.hom K0 G /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\
      C.comp L2 K0 G m o2 = m2 /\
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
                `t1`,`u1`,`v1`,`w1`,`z1`,`t2`,`u2`,`v2`,`w2`,`z2`] >>
  fs[fagt_6_20_def]
QED
