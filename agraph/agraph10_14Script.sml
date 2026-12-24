Theory agraph10_14

Ancestors agraph11_11 agraph11_3 agraph10_13 agraph10_1 agraph9_20 agraph9_12 agraph9_2 agraph9_1 agraph4_11c8 agraph8_10 agraph8_8 hlr6_22 hlr6_19c1 hlr6_7 hlr5_27 hlr5_25 hlr5_9 hlr5_2 hlr5_1 hlr4_4 catA_1b catA_1 pred_set

(* aux for 10.14: a typed attributed DPO step is a direct transformation of AGraphs_ATG with atg_M *)
Theorem fagt_10_14_aux_step:
  !SIG Sd zc TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    is_direct_trans (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
      (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
       (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
      (G,D,H)
      ((((GL,Alg),tL),(m,G)), k, (((GR,Alg),tR),(n,H)), f, g)
Proof
  rw[fagt_9_2_def, fagt_5_2_def, fagt_5_1_def, fagt_9_1_def,
     fagt_4_11_c8_aux_memM] >>
  fs[fagt_A_17_def, fagt_4_11_c8_aux_hom, fagt_8_10_def] >> metis_tac[]
QED

(* aux for 10.14: Lemma 6.22 with the squares of its extension diagrams kept *)
Theorem fagt_10_14_aux_gen:
  !(C : ('o,'m) cat) M E' M'
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\
    is_adhesive_hlr_category C M /\
    has_pair_factorization C E' M' /\
    has_M_Mprime_po_pb_decomp C M M' /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
    ~is_parallel_independent C M
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 d1 t2 u2 v2 w2 z2 d2.
      K0 IN C.obj /\ o1 IN C.hom L1 K0 /\ o2 IN C.hom L2 K0 /\
      (o1,o2) IN E' /\
      m IN C.hom K0 G /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\
      C.comp L2 K0 G m o2 = m2 /\
      is_direct_trans C M (L1,K1,R1,l1,r1) (K0,N1,P1) (o1,t1,u1,v1,w1) /\
      is_direct_trans C M (L2,K2,R2,l2,r2) (K0,N2,P2) (o2,t2,u2,v2,w2) /\
      ~is_parallel_independent C M
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (K0,N1,P1) (o1,t1,u1,v1,w1) (N2,P2) (o2,t2,u2,v2,w2) /\
      is_pushout C (N1,K0,D1,G) (v1,d1) (f1,m) /\
      is_pushout C (N1,P1,D1,H1) (w1,d1) (g1,z1) /\
      C.comp K1 N1 D1 d1 t1 = k1 /\
      C.comp R1 P1 H1 z1 u1 = n1 /\
      is_pushout C (N2,K0,D2,G) (v2,d2) (f2,m) /\
      is_pushout C (N2,P2,D2,H2) (w2,d2) (g2,z2) /\
      C.comp K2 N2 D2 d2 t2 = k2 /\
      C.comp R2 P2 H2 z2 u2 = n2
Proof
  rpt strip_tac >>
  `L1 IN C.obj /\ L2 IN C.obj /\ G IN C.obj /\
   m1 IN C.hom L1 G /\ m2 IN C.hom L2 G` by
    fs[fagt_5_2_def, fagt_5_1_def] >>
  `?K0 o1 o2 m.
      K0 IN C.obj /\ o1 IN C.hom L1 K0 /\ o2 IN C.hom L2 K0 /\
      m IN C.hom K0 G /\ (o1,o2) IN E' /\ m IN M' /\
      C.comp L1 K0 G m o1 = m1 /\ C.comp L2 K0 G m o2 = m2` by
    (qpat_x_assum `has_pair_factorization C E' M'`
       (strip_assume_tac o REWRITE_RULE [fagt_5_25_def]) >>
     first_x_assum irule >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`M`,`M'`,
       `L1`,`K1`,`R1`,`l1`,`r1`,
       `G`,`D1`,`H1`,`m1`,`k1`,`n1`,`f1`,`g1`,
       `m`,`K0`,`o1`] mp_tac fagt_6_19_c1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then
    [`P1`,`N1`,`t1`,`u1`,`v1`,`w1`,`d1`,`z1`] strip_assume_tac) >>
  qspecl_then [`C`,`M`,`M'`,
       `L2`,`K2`,`R2`,`l2`,`r2`,
       `G`,`D2`,`H2`,`m2`,`k2`,`n2`,`f2`,`g2`,
       `m`,`K0`,`o2`] mp_tac fagt_6_19_c1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then
    [`P2`,`N2`,`t2`,`u2`,`v2`,`w2`,`d2`,`z2`] strip_assume_tac) >>
  qspecl_then [`C`,`M`,
       `L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,
       `K0`,`N1`,`P1`,`N2`,`P2`,`G`,`D1`,`H1`,`D2`,`H2`,
       `o1`,`t1`,`u1`,`v1`,`w1`,`o2`,`t2`,`u2`,`v2`,`w2`,
       `m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`,
       `m`,`d1`,`d2`] mp_tac e6_22_aux_par >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  qexistsl_tac [`K0`,`o1`,`o2`,`m`,`N1`,`P1`,`N2`,`P2`,
                `t1`,`u1`,`v1`,`w1`,`z1`,`d1`,`t2`,`u2`,`v2`,`w2`,`z2`,`d2`] >>
  asm_rewrite_tac[]
QED

(* aux for 10.14: a morphism of AGraphs_ATG carries its endpoints *)
Theorem fagt_10_14_aux_tag:
  !SIG Sd zc TG A B f.
    f IN (AGraphs_ATG SIG Sd zc TG).hom A B ==> f = (A,(FST (SND f),B))
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[]
QED

(* aux for 10.14: a direct transformation of AGraphs_ATG by a typed attributed production is a DPO step *)
Theorem fagt_10_14_aux_back:
  !SIG Sd zc TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    is_direct_trans (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
      (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
       (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
      (G,D,H) (m,k,n,f,g) ==>
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      G (FST (SND m)) D k f H (FST (SND n)) g
Proof
  rw[fagt_9_2_def, fagt_5_2_def] >>
  imp_res_tac fagt_10_14_aux_tag >>
  metis_tac[]
QED

(* aux for 10.14: a one-step extension diagram from its two pushouts *)
Theorem fagt_10_14_aux_ext:
  !SIG Sd zc TG Alg GL tL GK tK GR tR l r K0 o1 N t v P u w G m1 D k f H n1 g m d z.
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      K0 (FST (SND o1)) N t v P (FST (SND u)) w /\
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      G m1 D k f H n1 g /\
    o1 IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Alg),tL) K0 /\
    u IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,Alg),tR) P /\
    (AGraphs_ATG SIG Sd zc TG).comp ((GL,Alg),tL) K0 G m o1 =
      (((GL,Alg),tL),(m1,G)) /\
    (AGraphs_ATG SIG Sd zc TG).comp ((GR,Alg),tR) P H z u =
      (((GR,Alg),tR),(n1,H)) /\
    (AGraphs_ATG SIG Sd zc TG).comp ((GK,Alg),tK) N D d t = k /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (N,K0,D,G) (v,d) (f,m) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (N,P,D,H) (w,d) (g,z) ==>
    attr_ext_diagram SIG Sd zc TG [(Alg,(GL,tL),(GK,tK),(GR,tR),l,r)] K0 G m P H z
Proof
  rpt strip_tac >>
  imp_res_tac fagt_10_14_aux_tag >>
  `m IN (AGraphs_ATG SIG Sd zc TG).hom K0 G /\
   z IN (AGraphs_ATG SIG Sd zc TG).hom P H /\
   d IN (AGraphs_ATG SIG Sd zc TG).hom N D /\
   P IN (AGraphs_ATG SIG Sd zc TG).obj /\ H IN (AGraphs_ATG SIG Sd zc TG).obj` by
    fs[fagt_A_17_def] >>
  `attr_ext_diagram SIG Sd zc TG [] P H z P H z` by
    (irule (CONJUNCT1 fagt_10_1_rules) >> asm_rewrite_tac[]) >>
  irule (CONJUNCT2 fagt_10_1_rules) >>
  asm_rewrite_tac[] >>
  qexistsl_tac [`N`,`D`,`P`,`H`,`d`,`v`,`f`,`w`,`g`,`t`,`z`,
                `FST (SND o1)`,`FST (SND u)`] >>
  qpat_x_assum `o1 = _` (assume_tac o GSYM) >>
  qpat_x_assum `u = _` (assume_tac o GSYM) >>
  asm_rewrite_tac[]
QED

(* Lem 10.14 p215 l21 | deps: Thm 11.11, Lem 6.22, Def 5.27, Def 9.20, Def 10.13, Def 10.1, Def 9.12, Def 6.20, Def 6.7 | proof: own *)
Theorem fagt_10_14:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) E' M'
    Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
    Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    fagt_9_20 SIG Sd zc TG E' M' /\
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M' /\
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      G m1 D1 k1 f1 H1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      G m2 D2 k2 f2 H2 n2 g2 /\
    ~attr_par_indep SIG Sd zc TG
       (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
       (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
       G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) ==>
    ?K0 o1 N1 t1 v1 P1 u1 w1 o2 N2 t2 v2 P2 u2 w2 m z1 z2.
      attr_critical_pair SIG Sd zc TG E' M'
        (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
        (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
        K0 (o1,N1,t1,v1,P1,u1,w1) (o2,N2,t2,v2,P2,u2,w2) /\
      m IN (AGraphs_ATG SIG Sd zc TG).hom K0 G /\ m IN M' /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL1,Alg1),tL1) K0 G m
        (((GL1,Alg1),tL1),(o1,K0)) = (((GL1,Alg1),tL1),(m1,G)) /\
      (AGraphs_ATG SIG Sd zc TG).comp ((GL2,Alg2),tL2) K0 G m
        (((GL2,Alg2),tL2),(o2,K0)) = (((GL2,Alg2),tL2),(m2,G)) /\
      attr_ext_diagram SIG Sd zc TG [(Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)]
        K0 G m P1 H1 z1 /\
      attr_ext_diagram SIG Sd zc TG [(Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)]
        K0 G m P2 H2 z2
Proof
  rpt strip_tac >>
  (* 2 *)
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  full_simp_tac bool_ss [fagt_11_11_aux_33, fagt_9_20_def] >>
  (* 3 *)
  imp_res_tac fagt_10_14_aux_step >>
  `is_typed_attr_production SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
   is_typed_attr_production SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2` by
    fs[fagt_9_2_def] >>
  `~is_parallel_independent (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
      (((GL1,Alg1),tL1),((GK1,Alg1),tK1),((GR1,Alg1),tR1),
       (((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1))),
       (((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1))))
      (((GL2,Alg2),tL2),((GK2,Alg2),tK2),((GR2,Alg2),tR2),
       (((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2))),
       (((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2))))
      (G,D1,H1)
      ((((GL1,Alg1),tL1),(m1,G)), k1, (((GR1,Alg1),tR1),(n1,H1)), f1, g1)
      (D2,H2)
      ((((GL2,Alg2),tL2),(m2,G)), k2, (((GR2,Alg2),tR2),(n2,H2)), f2, g2)` by
    (qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
     asm_rewrite_tac[fagt_9_12_def, fagt_5_9_par_def]) >>
  (* 4 *)
  drule_all fagt_10_14_aux_gen >>
  disch_then (qx_choosel_then
    [`K0`,`o1`,`o2`,`m`,`N1`,`P1`,`N2`,`P2`,
     `t1`,`u1`,`v1`,`w1`,`z1`,`d1`,`t2`,`u2`,`v2`,`w2`,`z2`,`d2`]
    strip_assume_tac) >>
  (* 5 *)
  `attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
     K0 (FST (SND o1)) N1 t1 v1 P1 (FST (SND u1)) w1 /\
   attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
     K0 (FST (SND o2)) N2 t2 v2 P2 (FST (SND u2)) w2` by
    (conj_tac >> irule fagt_10_14_aux_back >> asm_rewrite_tac[]) >>
  `u1 IN (AGraphs_ATG SIG Sd zc TG).hom ((GR1,Alg1),tR1) P1 /\
   u2 IN (AGraphs_ATG SIG Sd zc TG).hom ((GR2,Alg2),tR2) P2` by
    fs[fagt_5_2_def] >>
  `(((GL1,Alg1),tL1),(FST (SND o1),K0)) = o1 /\
   (((GL2,Alg2),tL2),(FST (SND o2),K0)) = o2 /\
   (((GR1,Alg1),tR1),(FST (SND u1),P1)) = u1 /\
   (((GR2,Alg2),tR2),(FST (SND u2),P2)) = u2` by
    metis_tac[fagt_10_14_aux_tag] >>
  qexistsl_tac [`K0`,`FST (SND o1)`,`N1`,`t1`,`v1`,`P1`,`FST (SND u1)`,`w1`,
                `FST (SND o2)`,`N2`,`t2`,`v2`,`P2`,`FST (SND u2)`,`w2`,
                `m`,`z1`,`z2`] >>
  asm_rewrite_tac[fagt_10_13_def, fagt_9_20_def] >>
  rpt conj_tac
  >- (qpat_x_assum `~is_parallel_independent _ _ _ _ (K0,_,_) _ _ _` mp_tac >>
      asm_rewrite_tac[fagt_9_12_def, fagt_5_9_par_def])
  >- (irule fagt_10_14_aux_ext >> metis_tac[])
  >- (irule fagt_10_14_aux_ext >> metis_tac[])
QED
