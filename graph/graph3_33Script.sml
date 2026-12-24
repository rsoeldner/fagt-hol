Theory graph3_33

Ancestors graph3_33t graph3_32u1 graph3_20 hlr7_1c2 hlr6_22 hlr6_20 hlr6_19c1 hlr6_7 hlr6_4 hlr5_27 hlr5_25 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 agraph11_11 graph3_2 graph3_1 graph2_2 graph2_1 catA_1b catA_1 pred_set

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
          qexistsl_tac [`K'`,`e1`,`e2`,`m`] >> asm_rewrite_tac[] >>
          qpat_x_assum `mono _ _ _ _` mp_tac >>
          rewrite_tac[fagt_A_12_def] >> strip_tac)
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

(* aux for 3.33: a jointly surjective pair of graph morphisms *)
Definition gjs_def:
  gjs (A1 : ('v,'e) graph) (A2 : ('v,'e) graph) (X : ('v,'e) graph)
      (e1 : ('v,'v,'e,'e) gmor) (e2 : ('v,'v,'e,'e) gmor) <=>
    X.V = IMAGE e1.fV A1.V UNION IMAGE e2.fV A2.V /\
    X.E = IMAGE e1.fE A1.E UNION IMAGE e2.fE A2.E
End

(* aux for 3.33: the union of the images of two morphisms into G *)
Definition gimg_def:
  gimg (A1 : ('v,'e) graph) (A2 : ('v,'e) graph) (G : ('v,'e) graph)
       (f1 : ('v,'v,'e,'e) gmor) (f2 : ('v,'v,'e,'e) gmor) =
    <| V := IMAGE f1.fV A1.V UNION IMAGE f2.fV A2.V ;
       E := IMAGE f1.fE A1.E UNION IMAGE f2.fE A2.E ;
       s := G.s ; t := G.t |>
End

(* aux for 3.33: the image graph and its inclusion *)
Theorem fagt_3_33_aux_4:
  !(A1 : ('v,'e) graph) A2 G f1 f2.
    wf_graph A1 /\ wf_graph A2 /\ wf_graph G /\
    is_gmor A1 G f1 /\ is_gmor A2 G f2 ==>
    wf_graph (gimg A1 A2 G f1 f2) /\
    is_gmor A1 (gimg A1 A2 G f1 f2) f1 /\
    is_gmor A2 (gimg A1 A2 G f1 f2) f2 /\
    gjs A1 A2 (gimg A1 A2 G f1 f2) f1 f2 /\
    gmor_inj (gimg A1 A2 G f1 f2) G (gmor_id (gimg A1 A2 G f1 f2)) /\
    gmor_comp A1 (gmor_id (gimg A1 A2 G f1 f2)) f1 = f1 /\
    gmor_comp A2 (gmor_id (gimg A1 A2 G f1 f2)) f2 = f2
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_2_1_def, fagt_2_4_def, gimg_def, gjs_def, fagt_2_4_inj_def,
     gmor_id_def, gmor_comp_def, restrict_def, gmor_component_equality,
     FUN_EQ_THM] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> metis_tac[]
QED

(* aux for 3.33: pair factorization in Graphs *)
Theorem fagt_3_33_aux_5:
  !(A1 : ('v,'e) graph) A2 Cc f1 f2.
    A1 IN Graphs.obj /\ A2 IN Graphs.obj /\ Cc IN Graphs.obj /\
    f1 IN Graphs.hom A1 Cc /\ f2 IN Graphs.hom A2 Cc ==>
    ?K e1 e2 m.
      K IN Graphs.obj /\ e1 IN Graphs.hom A1 K /\ e2 IN Graphs.hom A2 K /\
      gjs A1 A2 K e1 e2 /\ mono Graphs K Cc m /\
      Graphs.comp A1 K Cc m e1 = f1 /\ Graphs.comp A2 K Cc m e2 = f2
Proof
  rpt strip_tac >>
  `wf_graph A1 /\ wf_graph A2 /\ wf_graph Cc /\ is_gmor A1 Cc f1 /\
   is_gmor A2 Cc f2` by fs[Graphs_def] >>
  qspecl_then [`A1`,`A2`,`Cc`,`f1`,`f2`] mp_tac fagt_3_33_aux_4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`gimg A1 A2 Cc f1 f2`,`f1`,`f2`,
                `gmor_id (gimg A1 A2 Cc f1 f2)`] >>
  `mono Graphs (gimg A1 A2 Cc f1 f2) Cc (gmor_id (gimg A1 A2 Cc f1 f2))`
    by metis_tac[fagt_2_15_aux_16] >>
  asm_rewrite_tac[] >> simp[Graphs_def] >> asm_rewrite_tac[]
QED

(* aux for 3.33: a jointly surjective pair is jointly epimorphic *)
Theorem fagt_3_33_aux_6:
  !(A1 : ('v,'e) graph) A2 X e1 e2.
    is_gmor A1 X e1 /\ is_gmor A2 X e2 /\ gjs A1 A2 X e1 e2 ==>
    !(Cc : ('v2,'e2) graph) g h.
      is_gmor X Cc g /\ is_gmor X Cc h /\
      gmor_comp A1 g e1 = gmor_comp A1 h e1 /\
      gmor_comp A2 g e2 = gmor_comp A2 h e2 ==> g = h
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[gmor_comp_def, restrict_def, gmor_component_equality] >>
  simp[FUN_EQ_THM] >> strip_tac >>
  fs[fagt_2_4_def, gjs_def] >>
  conj_tac >> gen_tac
  >- (Cases_on `x IN X.V` >- (gvs[] >> metis_tac[]) >> metis_tac[])
  >> Cases_on `x IN X.E` >- (gvs[] >> metis_tac[]) >> metis_tac[]
QED

(* aux for 3.33: the lemma for graphs *)
Theorem fagt_3_33_aux_7:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 (G : ('v,'e) graph)
   m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 /\
    ~parallel_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 ==>
    ?K o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 m d1 z1 d2 z2.
      critical_pair L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
        K o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 /\
      gmor_inj K G m /\
      Graphs.comp L1 K G m o1 = m1 /\ Graphs.comp L2 K G m o2 = m2 /\
      is_pushout Graphs (N1,K,D1,G) (v1,d1) (f1,m) /\
      is_pushout Graphs (N1,P1,D1,H1) (w1,d1) (g1,z1) /\
      Graphs.comp K1 N1 D1 d1 t1 = k1 /\ Graphs.comp R1 P1 H1 z1 u1 = n1 /\
      is_pushout Graphs (N2,K,D2,G) (v2,d2) (f2,m) /\
      is_pushout Graphs (N2,P2,D2,H2) (w2,d2) (g2,z2) /\
      Graphs.comp K2 N2 D2 d2 t2 = k2 /\ Graphs.comp R2 P2 H2 z2 u2 = n2 /\
      is_extension_diagram (tag_cat Graphs) (tag_mono Graphs)
        [(L1,K1,R1,(K1,(l1,L1)),(K1,(r1,R1)))]
        K G (K,(m,G)) P1 H1 (P1,(z1,H1)) /\
      is_extension_diagram (tag_cat Graphs) (tag_mono Graphs)
        [(L2,K2,R2,(K2,(l2,L2)),(K2,(r2,R2)))]
        K G (K,(m,G)) P2 H2 (P2,(z2,H2))
Proof
  strip_tac >>
  mp_tac fagt_3_20_aux_6 >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_20_aux_7 >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_20_aux_9 >> asm_rewrite_tac[] >> strip_tac >>
  rpt gen_tac >>
  qpat_assum `!L1 K1 R1 l1 r1 G m1. _` (fn th => rewrite_tac[th]) >>
  strip_tac >>
  mp_tac (ISPECL [``Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat``,
                  ``gjs : ('v,'e) graph -> ('v,'e) graph -> ('v,'e) graph ->
                          ('v,'v,'e,'e) gmor -> ('v,'v,'e,'e) gmor -> bool``]
            fagt_3_33_aux_3) >>
  impl_tac
  >- (rpt conj_tac
      >- rewrite_tac[fagt_2_12_c2]
      >- first_assum ACCEPT_TAC
      >> rpt strip_tac >> irule fagt_3_33_aux_5 >> asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,
    `G`,`D1`,`H1`,`D2`,`H2`,`m1`,`k1`,`n1`,`f1`,`g1`,
    `m2`,`k2`,`n2`,`f2`,`g2`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  qexistsl_tac [`K0`,`o1`,`N1`,`t1`,`v1`,`P1`,`u1`,`w1`,
                `o2`,`N2`,`t2`,`v2`,`P2`,`u2`,`w2`,`m`,`d1`,`z1`,`d2`,`z2`] >>
  `wf_graph K0 /\ wf_graph G`
    by (qpat_x_assum `mono Graphs K0 G m` mp_tac >>
        simp[fagt_A_12_def, Graphs_def]) >>
  `is_gmor L1 K0 o1 /\ is_gmor L2 K0 o2 /\ wf_graph L1 /\ wf_graph L2`
    by (qpat_x_assum `mono_dpo _ _ (K0,N1,P1) _` mp_tac >>
        qpat_x_assum `mono_dpo _ _ (K0,N2,P2) _` mp_tac >>
        simp[mono_dpo_def, fagt_2_16_def, Graphs_def]) >>
  `gmor_inj K0 G m` by metis_tac[] >>
  `jointly_epi Graphs L1 L2 K0 o1 o2`
    by (simp[fagt_A_16_def, Graphs_def] >> rpt strip_tac >>
        irule fagt_3_33_aux_6 >> metis_tac[]) >>
  asm_rewrite_tac[fagt_3_32_u1_def]
QED

(* aux for 3.33: the typing of the image graph *)
Definition gimgt_def:
  gimgt (A1 : ('v,'e) graph) (A2 : ('v,'e) graph) (G : ('v,'e) graph)
        (tG : ('v,'vt,'e,'et) gmor)
        (f1 : ('v,'v,'e,'e) gmor) (f2 : ('v,'v,'e,'e) gmor) =
    gmor_comp (gimg A1 A2 G f1 f2) tG (gmor_id (gimg A1 A2 G f1 f2))
End

(* aux for 3.33: the typed image graph and its inclusion *)
Theorem fagt_3_33_aux_8:
  !TG (A1 : ('v,'e) graph) t1 A2 t2 G (tG : ('v,'vt,'e,'et) gmor) f1 f2.
    is_typed_gmor TG A1 t1 G tG f1 /\ is_typed_gmor TG A2 t2 G tG f2 ==>
    is_typed_graph TG (gimg A1 A2 G f1 f2) (gimgt A1 A2 G tG f1 f2) /\
    is_typed_gmor TG A1 t1 (gimg A1 A2 G f1 f2) (gimgt A1 A2 G tG f1 f2) f1 /\
    is_typed_gmor TG A2 t2 (gimg A1 A2 G f1 f2) (gimgt A1 A2 G tG f1 f2) f2 /\
    is_typed_gmor TG (gimg A1 A2 G f1 f2) (gimgt A1 A2 G tG f1 f2) G tG
      (gmor_id (gimg A1 A2 G f1 f2))
Proof
  rpt gen_tac >> strip_tac >>
  `is_typed_graph TG (gimg A1 A2 G f1 f2) (gimgt A1 A2 G tG f1 f2)`
    by (fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, gimg_def, gimgt_def,
           gmor_id_def, gmor_comp_def, restrict_def] >>
        rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> metis_tac[]) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, gimg_def, gimgt_def,
          gmor_id_def, gmor_comp_def, restrict_def] >>
       rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> metis_tac[])
  >- (fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, gimg_def, gimgt_def,
          gmor_id_def, gmor_comp_def, restrict_def] >>
       rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> metis_tac[])
  >> fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, gimg_def, gimgt_def,
        gmor_id_def, gmor_comp_def, restrict_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> rw[] >> metis_tac[]
QED

(* aux for 3.33: a jointly surjective pair of typed graph morphisms *)
Definition tgjs_def:
  tgjs (A1 : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
       (A2 : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
       (X : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
       (e1 : ('v,'v,'e,'e) gmor) (e2 : ('v,'v,'e,'e) gmor) <=>
    gjs (FST A1) (FST A2) (FST X) e1 e2
End

(* aux for 3.33: pair factorization in GraphsTG *)
Theorem fagt_3_33_aux_9:
  !(TG : ('vt,'et) graph) (A1 : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
    A2 Cc f1 f2.
    A1 IN (GraphsTG TG).obj /\ A2 IN (GraphsTG TG).obj /\
    Cc IN (GraphsTG TG).obj /\
    f1 IN (GraphsTG TG).hom A1 Cc /\ f2 IN (GraphsTG TG).hom A2 Cc ==>
    ?K e1 e2 m.
      K IN (GraphsTG TG).obj /\ e1 IN (GraphsTG TG).hom A1 K /\
      e2 IN (GraphsTG TG).hom A2 K /\
      tgjs A1 A2 K e1 e2 /\ mono (GraphsTG TG) K Cc m /\
      (GraphsTG TG).comp A1 K Cc m e1 = f1 /\
      (GraphsTG TG).comp A2 K Cc m e2 = f2
Proof
  rpt gen_tac >>
  PairCases_on `A1` >> PairCases_on `A2` >> PairCases_on `Cc` >>
  strip_tac >>
  `wf_graph A10 /\ wf_graph A20 /\ wf_graph Cc0 /\
   is_typed_graph TG Cc0 Cc1 /\
   is_typed_gmor TG A10 A11 Cc0 Cc1 f1 /\
   is_typed_gmor TG A20 A21 Cc0 Cc1 f2` by fs[GraphsTG_def] >>
  `is_gmor A10 Cc0 f1 /\ is_gmor A20 Cc0 f2` by fs[fagt_2_6_mor_def] >>
  qspecl_then [`A10`,`A20`,`Cc0`,`f1`,`f2`] mp_tac fagt_3_33_aux_4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`TG`,`A10`,`A11`,`A20`,`A21`,`Cc0`,`Cc1`,`f1`,`f2`] mp_tac
    fagt_3_33_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `X = gimg A10 A20 Cc0 f1 f2` >>
  qabbrev_tac `tX = gimgt A10 A20 Cc0 Cc1 f1 f2` >>
  qexistsl_tac [`(X,tX)`,`f1`,`f2`,`gmor_id X`] >>
  `mono (GraphsTG TG) (X,tX) (Cc0,Cc1) (gmor_id X)`
    by metis_tac[fagt_2_15_aux_19] >>
  asm_rewrite_tac[tgjs_def] >> simp[GraphsTG_def] >> asm_rewrite_tac[]
QED

(* aux for 3.33: the lemma for typed graphs *)
Theorem fagt_3_33_aux_10:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1
   L2 tL2 K2 tK2 R2 tR2 l2 r2 (G : ('v,'e) graph) tG
   m1 D1 tD1 k1 f1 H1 tH1 n1 g1 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
    wf_graph TG /\
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    ~tparallel_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 ==>
    ?K tK o1 N1 tN1 t1 v1 P1 tP1 u1 w1 o2 N2 tN2 t2 v2 P2 tP2 u2 w2
      m d1 z1 d2 z2.
      tcritical_pair TG L1 tL1 K1 tK1 R1 tR1 l1 r1
        L2 tL2 K2 tK2 R2 tR2 l2 r2
        K tK o1 N1 tN1 t1 v1 P1 tP1 u1 w1 o2 N2 tN2 t2 v2 P2 tP2 u2 w2 /\
      is_typed_gmor TG K tK G tG m /\ gmor_inj K G m /\
      (GraphsTG TG).comp (L1,tL1) (K,tK) (G,tG) m o1 = m1 /\
      (GraphsTG TG).comp (L2,tL2) (K,tK) (G,tG) m o2 = m2 /\
      is_pushout (GraphsTG TG) ((N1,tN1),(K,tK),(D1,tD1),(G,tG)) (v1,d1) (f1,m) /\
      is_pushout (GraphsTG TG) ((N1,tN1),(P1,tP1),(D1,tD1),(H1,tH1))
        (w1,d1) (g1,z1) /\
      (GraphsTG TG).comp (K1,tK1) (N1,tN1) (D1,tD1) d1 t1 = k1 /\
      (GraphsTG TG).comp (R1,tR1) (P1,tP1) (H1,tH1) z1 u1 = n1 /\
      is_pushout (GraphsTG TG) ((N2,tN2),(K,tK),(D2,tD2),(G,tG)) (v2,d2) (f2,m) /\
      is_pushout (GraphsTG TG) ((N2,tN2),(P2,tP2),(D2,tD2),(H2,tH2))
        (w2,d2) (g2,z2) /\
      (GraphsTG TG).comp (K2,tK2) (N2,tN2) (D2,tD2) d2 t2 = k2 /\
      (GraphsTG TG).comp (R2,tR2) (P2,tP2) (H2,tH2) z2 u2 = n2 /\
      is_extension_diagram (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
        [((L1,tL1),(K1,tK1),(R1,tR1),
          ((K1,tK1),(l1,(L1,tL1))),((K1,tK1),(r1,(R1,tR1))))]
        (K,tK) (G,tG) ((K,tK),(m,(G,tG))) (P1,tP1) (H1,tH1)
        ((P1,tP1),(z1,(H1,tH1))) /\
      is_extension_diagram (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
        [((L2,tL2),(K2,tK2),(R2,tR2),
          ((K2,tK2),(l2,(L2,tL2))),((K2,tK2),(r2,(R2,tR2))))]
        (K,tK) (G,tG) ((K,tK),(m,(G,tG))) (P2,tP2) (H2,tH2)
        ((P2,tP2),(z2,(H2,tH2)))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `is_adhesive_category (GraphsTG TG : (('v,'v,'e,'e) gmor,
      ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat)`
    by (irule fagt_3_33_aux_24 >> asm_rewrite_tac[]) >>
  mp_tac fagt_3_33_aux_25 >> asm_rewrite_tac[] >>
  disch_then (qspec_then `TG` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  mp_tac fagt_3_33_aux_26 >> asm_rewrite_tac[] >>
  disch_then (qspec_then `TG` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `~tparallel_independent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_assum `!L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1. _`
    (fn th => rewrite_tac[th]) >>
  qpat_assum `!L tL Kc. _` (fn th => rewrite_tac[th]) >>
  rpt strip_tac >>
  mp_tac (ISPECL [``GraphsTG (TG : ('vt,'et) graph) :
                    (('v,'v,'e,'e) gmor,
                     ('v,'e) graph # ('v,'vt,'e,'et) gmor) cat``,
                  ``tgjs : ('v,'e) graph # ('v,'vt,'e,'et) gmor ->
                           ('v,'e) graph # ('v,'vt,'e,'et) gmor ->
                           ('v,'e) graph # ('v,'vt,'e,'et) gmor ->
                           ('v,'v,'e,'e) gmor -> ('v,'v,'e,'e) gmor -> bool``]
            fagt_3_33_aux_3) >>
  impl_tac
  >- (rpt conj_tac
      >- rewrite_tac[fagt_2_12_c3]
      >- first_assum ACCEPT_TAC
      >> rpt strip_tac >> irule fagt_3_33_aux_9 >> asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`(L1,tL1)`,`(K1,tK1)`,`(R1,tR1)`,`l1`,`r1`,
    `(L2,tL2)`,`(K2,tK2)`,`(R2,tR2)`,`l2`,`r2`,
    `(G,tG)`,`(D1,tD1)`,`(H1,tH1)`,`(D2,tD2)`,`(H2,tH2)`,
    `m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  strip_tac >>
  PairCases_on `K0` >> PairCases_on `N1` >> PairCases_on `P1` >>
  PairCases_on `N2` >> PairCases_on `P2` >>
  qexistsl_tac [`K00`,`K01`,`o1`,`N10`,`N11`,`t1`,`v1`,`P10`,`P11`,`u1`,`w1`,
                `o2`,`N20`,`N21`,`t2`,`v2`,`P20`,`P21`,`u2`,`w2`,
                `m`,`d1`,`z1`,`d2`,`z2`] >>
  `tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 K00 K01 o1 N10 N11 t1 v1
     P10 P11 u1 w1 /\
   tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 K00 K01 o2 N20 N21 t2 v2
     P20 P21 u2 w2 /\
   ~tparallel_independent TG
      L1 tL1 K1 tK1 R1 tR1 l1 r1 K00 K01 o1 N10 N11 t1 v1 P10 P11 u1 w1
      L2 tL2 K2 tK2 R2 tR2 l2 r2 o2 N20 N21 t2 v2 P20 P21 u2 w2`
    by (qpat_x_assum `!L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1. _`
          (fn th => rewrite_tac[th]) >>
        qpat_x_assum `!L tL Kc. _` (fn th => rewrite_tac[th]) >>
        asm_rewrite_tac[]) >>
  `wf_graph K00 /\ is_typed_graph TG K00 K01 /\
   wf_graph G /\ is_typed_graph TG G tG`
    by (qpat_x_assum `mono (GraphsTG TG) (K00,K01) (G,tG) m` mp_tac >>
        simp[fagt_A_12_def, GraphsTG_def]) >>
  `is_typed_gmor TG L1 tL1 K00 K01 o1 /\ is_typed_gmor TG L2 tL2 K00 K01 o2 /\
   (L1,tL1) IN (GraphsTG TG).obj /\ (L2,tL2) IN (GraphsTG TG).obj /\
   (K00,K01) IN (GraphsTG TG).obj`
    by (qpat_x_assum `mono_dpo _ _ ((K00,K01),(N10,N11),(P10,P11)) _` mp_tac >>
        qpat_x_assum `mono_dpo _ _ ((K00,K01),(N20,N21),(P20,P21)) _` mp_tac >>
        simp[mono_dpo_def, fagt_2_16_def, GraphsTG_def]) >>
  `is_typed_gmor TG K00 K01 G tG m /\ gmor_inj K00 G m`
    by metis_tac[fagt_2_15_aux_19] >>
  `jointly_epi (GraphsTG TG) (L1,tL1) (L2,tL2) (K00,K01) o1 o2`
    by (asm_rewrite_tac[fagt_A_16_def] >>
        simp[GraphsTG_def] >> asm_rewrite_tac[] >> rpt strip_tac >>
        irule fagt_3_33_aux_6 >>
        qexistsl_tac [`L1`,`L2`,`FST Cc`,`K00`,`o1`,`o2`] >>
        fs[fagt_2_6_mor_def, tgjs_def]) >>
  asm_rewrite_tac[fagt_3_32_u1_t_def]
QED

(* Lem 3.33 p60 l36 | deps: Def 3.32-u1, Def 3.2, Def 3.15, Thm 4.6, Def 6.7, Def 6.20, Lem 6.22 | proof: book *)
Theorem fagt_3_33:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 (G : ('v,'e) graph)
   m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 /\
    ~parallel_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 ==>
    ?K o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 m d1 z1 d2 z2.
      critical_pair L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
        K o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 /\
      gmor_inj K G m /\
      Graphs.comp L1 K G m o1 = m1 /\ Graphs.comp L2 K G m o2 = m2 /\
      is_pushout Graphs (N1,K,D1,G) (v1,d1) (f1,m) /\
      is_pushout Graphs (N1,P1,D1,H1) (w1,d1) (g1,z1) /\
      Graphs.comp K1 N1 D1 d1 t1 = k1 /\ Graphs.comp R1 P1 H1 z1 u1 = n1 /\
      is_pushout Graphs (N2,K,D2,G) (v2,d2) (f2,m) /\
      is_pushout Graphs (N2,P2,D2,H2) (w2,d2) (g2,z2) /\
      Graphs.comp K2 N2 D2 d2 t2 = k2 /\ Graphs.comp R2 P2 H2 z2 u2 = n2 /\
      is_extension_diagram (tag_cat Graphs) (tag_mono Graphs)
        [(L1,K1,R1,(K1,(l1,L1)),(K1,(r1,R1)))]
        K G (K,(m,G)) P1 H1 (P1,(z1,H1)) /\
      is_extension_diagram (tag_cat Graphs) (tag_mono Graphs)
        [(L2,K2,R2,(K2,(l2,L2)),(K2,(r2,R2)))]
        K G (K,(m,G)) P2 H2 (P2,(z2,H2))) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1
   L2 tL2 K2 tK2 R2 tR2 l2 r2 (G : ('v,'e) graph) tG
   m1 D1 tD1 k1 f1 H1 tH1 n1 g1 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
    wf_graph TG /\
    tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
    tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
    ~tparallel_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 ==>
    ?K tK o1 N1 tN1 t1 v1 P1 tP1 u1 w1 o2 N2 tN2 t2 v2 P2 tP2 u2 w2
      m d1 z1 d2 z2.
      tcritical_pair TG L1 tL1 K1 tK1 R1 tR1 l1 r1
        L2 tL2 K2 tK2 R2 tR2 l2 r2
        K tK o1 N1 tN1 t1 v1 P1 tP1 u1 w1 o2 N2 tN2 t2 v2 P2 tP2 u2 w2 /\
      is_typed_gmor TG K tK G tG m /\ gmor_inj K G m /\
      (GraphsTG TG).comp (L1,tL1) (K,tK) (G,tG) m o1 = m1 /\
      (GraphsTG TG).comp (L2,tL2) (K,tK) (G,tG) m o2 = m2 /\
      is_pushout (GraphsTG TG) ((N1,tN1),(K,tK),(D1,tD1),(G,tG)) (v1,d1) (f1,m) /\
      is_pushout (GraphsTG TG) ((N1,tN1),(P1,tP1),(D1,tD1),(H1,tH1))
        (w1,d1) (g1,z1) /\
      (GraphsTG TG).comp (K1,tK1) (N1,tN1) (D1,tD1) d1 t1 = k1 /\
      (GraphsTG TG).comp (R1,tR1) (P1,tP1) (H1,tH1) z1 u1 = n1 /\
      is_pushout (GraphsTG TG) ((N2,tN2),(K,tK),(D2,tD2),(G,tG)) (v2,d2) (f2,m) /\
      is_pushout (GraphsTG TG) ((N2,tN2),(P2,tP2),(D2,tD2),(H2,tH2))
        (w2,d2) (g2,z2) /\
      (GraphsTG TG).comp (K2,tK2) (N2,tN2) (D2,tD2) d2 t2 = k2 /\
      (GraphsTG TG).comp (R2,tR2) (P2,tP2) (H2,tH2) z2 u2 = n2 /\
      is_extension_diagram (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
        [((L1,tL1),(K1,tK1),(R1,tR1),
          ((K1,tK1),(l1,(L1,tL1))),((K1,tK1),(r1,(R1,tR1))))]
        (K,tK) (G,tG) ((K,tK),(m,(G,tG))) (P1,tP1) (H1,tH1)
        ((P1,tP1),(z1,(H1,tH1))) /\
      is_extension_diagram (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
        [((L2,tL2),(K2,tK2),(R2,tR2),
          ((K2,tK2),(l2,(L2,tL2))),((K2,tK2),(r2,(R2,tR2))))]
        (K,tK) (G,tG) ((K,tK),(m,(G,tG))) (P2,tP2) (H2,tH2)
        ((P2,tP2),(z2,(H2,tH2))))
Proof
  rewrite_tac[fagt_3_33_aux_7, fagt_3_33_aux_10]
QED
