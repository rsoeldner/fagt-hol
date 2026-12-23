Theory agraph10_14

Ancestors agraph11_11 agraph11_3 agraph10_13 agraph10_1 agraph9_20 agraph9_12 agraph9_2 agraph9_1 agraph4_11c8 agraph8_10 agraph8_8 hlr6_22 hlr6_19c1 hlr6_7 hlr5_27 hlr5_25 hlr5_9 hlr5_2 hlr5_1 hlr4_4 catA_1b catA_1 pred_set

(* aux for 10.14: a typed attributed DPO step is a direct transformation of AGraphs_ATG with atg_M *)
Theorem fagt_10_14_aux_step:
  !SIG Sd TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    is_direct_trans (AGraphs_ATG SIG Sd TG) (atg_M SIG Sd TG)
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
  !SIG Sd TG A B f.
    f IN (AGraphs_ATG SIG Sd TG).hom A B ==> f = (A,(FST (SND f),B))
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[]
QED

(* aux for 10.14: a direct transformation of AGraphs_ATG by a typed attributed production is a DPO step *)
Theorem fagt_10_14_aux_back:
  !SIG Sd TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    is_typed_attr_production SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    is_direct_trans (AGraphs_ATG SIG Sd TG) (atg_M SIG Sd TG)
      (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
       (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
      (G,D,H) (m,k,n,f,g) ==>
    attr_dpo_step SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      G (FST (SND m)) D k f H (FST (SND n)) g
Proof
  rw[fagt_9_2_def, fagt_5_2_def] >>
  imp_res_tac fagt_10_14_aux_tag >>
  metis_tac[]
QED
