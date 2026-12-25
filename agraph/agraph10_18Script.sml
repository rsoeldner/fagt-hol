Theory agraph10_18

Ancestors agraph11_17 agraph11_11 agraph11_5 agraph11_3 agraph10_17 agraph10_14 agraph10_13 agraph10_10 agraph10_2 agraph9_5c1 agraph9_19u1 agraph9_20 agraph9_12 agraph9_4 agraph9_2 agraph9_1 agraph4_11c8 agraph8_8 hlr6_28 hlr6_26 hlr6_25c1 hlr6_24 hlr6_20 hlr6_9 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 catA_1b catA_1 pred_set pair list relation

(* aux for 10.18: the productions of c95_prods are the translations of those of P *)
Theorem fagt_10_18_aux_mem:
  !SIG Sd zc TG P p.
    p IN c95_prods SIG Sd zc TG P <=> ?q. q IN P /\ p = ag1010_prod q
Proof
  simp[c95_prods_def, EXISTS_PROD, ag1010_prod_def] >> metis_tac[]
QED

(* aux for 10.18: the production of a translated step *)
Theorem fagt_10_18_aux_fst:
  !y. FST (ag1010_step y) = ag1010_prod (FST y)
Proof
  simp[FORALL_PROD, ag1010_step_def]
QED

(* aux for 10.18: one direct transformation by a production of P is a transformation over P *)
Theorem fagt_10_18_aux_one:
  !C M P p G D H d.
    is_category C /\ p IN P /\ is_direct_trans C M p (G,D,H) d ==>
    is_transformation_P C M P G H
Proof
  rpt gen_tac >> PairCases_on `p` >> PairCases_on `d` >> strip_tac >>
  `H IN C.obj` by fs[fagt_5_2_def] >>
  metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl]
QED

(* aux for 10.18: a derived span whose steps use productions of P gives a transformation over P *)
Theorem fagt_10_18_aux_trans:
  !C M ts G0 D Gn d0 dn.
    derived_span C M ts G0 D Gn d0 dn ==>
    !P. is_category C /\ is_ahs C M P /\ (!x. MEM x ts ==> FST x IN P) ==>
        is_transformation_P C M P G0 Gn
Proof
  ho_match_mp_tac fagt_6_9_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  gen_tac >> strip_tac
  >- metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl]
  >- (irule (CONJUNCT1 is_transformation_P_rules) >> simp[fagt_5_2_iso_def] >>
      metis_tac[])
  >- (fs[] >> metis_tac[fagt_10_18_aux_one])
  >> fs[MEM_SNOC, DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac[fagt_10_18_aux_one, fagt_6_25_c1]
QED

(* aux for 10.18: a direct transformation by a translated production of P is a step of Def 9.2 *)
Theorem fagt_10_18_aux_direct:
  !SIG Sd zc TG P q G D H d.
    is_typed_attr_gts SIG Sd zc TG P /\ q IN P /\
    is_direct_trans (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (ag1010_prod q) (G,D,H) d ==>
    attr_gt_direct SIG Sd zc TG P G H
Proof
  rpt gen_tac >>
  `?A0 GL tL GK tK GR tR l r. q = (A0,(GL,tL),(GK,tK),(GR,tR),l,r)` by
    metis_tac[pair_CASES] >>
  `?m k n f g. d = (m,k,n,f,g)` by metis_tac[pair_CASES] >>
  rw[] >> rw[attr_gt_direct_def] >>
  `is_typed_attr_production SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r` by
    (fs[fagt_9_4_def] >> metis_tac[]) >>
  fs[ag1010_prod_def, fagt_11_11_aux_33] >>
  metis_tac[fagt_10_14_aux_back]
QED

(* aux for 10.18: a transformation over c95_prods P is one of Def 9.2 over P *)
Theorem fagt_10_18_aux_star:
  !C M Q G H.
    is_transformation_P C M Q G H ==>
    !SIG Sd zc TG P.
      C = AGraphs_ATG SIG Sd zc TG /\ M = agraphs_atg_M SIG Sd zc TG /\
      Q = c95_prods SIG Sd zc TG P /\ is_typed_attr_gts SIG Sd zc TG P ==>
      attr_gt_star SIG Sd zc TG P G H
Proof
  ho_match_mp_tac is_transformation_P_ind >> rpt conj_tac >> rpt gen_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >> rw[attr_gt_star_def] >>
      irule RTC_SINGLE >> BETA_TAC >> disj2_tac >> fs[fagt_5_2_iso_def, fagt_A_9_def] >>
      metis_tac[])
  >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `is_direct_trans C M p (G,D,G1) d` >>
  `attr_gt_star SIG Sd zc TG P G1 H` by metis_tac[] >>
  `?q. q IN P /\ p = ag1010_prod q` by metis_tac[fagt_10_18_aux_mem] >>
  `attr_gt_direct SIG Sd zc TG P G G1` by metis_tac[fagt_10_18_aux_direct] >>
  fs[attr_gt_star_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `G1` >> simp[]
QED

(* aux for 10.18: a critical pair of Def 6.20 over c95_prods P is one of Def 10.13 *)
Theorem fagt_10_18_aux_cp:
  !SIG Sd zc TG P E' M' A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
    A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    K0 D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
    is_typed_attr_gts SIG Sd zc TG P /\
    (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) IN P /\
    (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) IN P /\
    is_critical_pair (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (c95_prods SIG Sd zc TG P) E' M'
      (ag1010_prod (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1))
      (ag1010_prod (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
      (K0,D1,P1) (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) ==>
    o1 = (((GL1,A1),tL1),(FST (SND o1),K0)) /\
    n1 = (((GR1,A1),tR1),(FST (SND n1),P1)) /\
    o2 = (((GL2,A2),tL2),(FST (SND o2),K0)) /\
    n2 = (((GR2,A2),tR2),(FST (SND n2),P2)) /\
    attr_critical_pair SIG Sd zc TG E' M'
      (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      K0 (FST (SND o1),D1,k1,f1,P1,FST (SND n1),g1)
        (FST (SND o2),D2,k2,f2,P2,FST (SND n2),g2)
Proof
  rpt gen_tac >> strip_tac >>
  `is_typed_attr_production SIG Sd zc TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
   is_typed_attr_production SIG Sd zc TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2` by
    (fs[fagt_9_4_def] >> metis_tac[]) >>
  fs[fagt_6_20_def, fagt_5_10_u1_par_def, ag1010_prod_def, fagt_11_11_aux_33] >>
  `?mo1 mn1 mo2 mn2.
     o1 = (((GL1,A1),tL1),(mo1,K0)) /\ n1 = (((GR1,A1),tR1),(mn1,P1)) /\
     o2 = (((GL2,A2),tL2),(mo2,K0)) /\ n2 = (((GR2,A2),tR2),(mn2,P2))` by
    (fs[fagt_5_2_def] >> metis_tac[fagt_10_14_aux_tag]) >>
  rpt BasicProvers.VAR_EQ_TAC >> simp[] >>
  `attr_dpo_step SIG Sd zc TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
     K0 mo1 D1 k1 f1 P1 mn1 g1 /\
   attr_dpo_step SIG Sd zc TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
     K0 mo2 D2 k2 f2 P2 mn2 g2` by
    (imp_res_tac fagt_10_14_aux_back >> fs[]) >>
  rewrite_tac[fagt_10_13_def, fagt_9_20_def] >> asm_rewrite_tac[] >>
  qpat_x_assum `~is_parallel_independent _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[fagt_9_12_def, fagt_5_9_par_def] >> asm_rewrite_tac[]
QED

(* aux for 10.18: steps over P translate to steps over c95_prods P *)
Theorem fagt_10_18_aux_memts:
  !SIG Sd zc TG P ts.
    (!x. MEM x ts ==> FST x IN P) ==>
    !x. MEM x (MAP ag1010_step ts) ==> FST x IN c95_prods SIG Sd zc TG P
Proof
  rw[MEM_MAP] >> simp[fagt_10_18_aux_fst, fagt_10_18_aux_mem] >> metis_tac[]
QED

(* aux for 10.18: Def 10.17 over P gives Def 6.26 over c95_prods P *)
Theorem fagt_10_18_aux_strict:
  !SIG Sd zc TG P E' M' A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
    A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    K0 D1 P1 mo1 k1 mn1 f1 g1 D2 P2 mo2 k2 mn2 f2 g2.
    is_category (AGraphs_ATG SIG Sd zc TG) /\
    is_typed_attr_gts SIG Sd zc TG P /\
    (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) IN P /\
    (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) IN P /\
    is_critical_pair (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (c95_prods SIG Sd zc TG P) E' M'
      (ag1010_prod (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1))
      (ag1010_prod (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
      (K0,D1,P1) ((((GL1,A1),tL1),(mo1,K0)),k1,(((GR1,A1),tR1),(mn1,P1)),f1,g1)
      (D2,P2) ((((GL2,A2),tL2),(mo2,K0)),k2,(((GR2,A2),tR2),(mn2,P2)),f2,g2) /\
    attr_strictly_confluent_pair SIG Sd zc TG P E' M'
      (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      K0 (mo1,D1,k1,f1,P1,mn1,g1) (mo2,D2,k2,f2,P2,mn2,g2) ==>
    is_strictly_confluent_pair (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (c95_prods SIG Sd zc TG P) E' M'
      (ag1010_prod (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1))
      (ag1010_prod (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
      (K0,D1,P1) ((((GL1,A1),tL1),(mo1,K0)),k1,(((GR1,A1),tR1),(mn1,P1)),f1,g1)
      (D2,P2) ((((GL2,A2),tL2),(mo2,K0)),k2,(((GR2,A2),tR2),(mn2,P2)),f2,g2)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ahs (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) (c95_prods SIG Sd zc TG P)`
    by fs[fagt_6_20_def] >>
  `ag1010_prod (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) IN c95_prods SIG Sd zc TG P /\
   ag1010_prod (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) IN c95_prods SIG Sd zc TG P`
    by metis_tac[fagt_10_18_aux_mem] >>
  `is_direct_trans (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (ag1010_prod (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (K0,D1,P1)
     ((((GL1,A1),tL1),(mo1,K0)),k1,(((GR1,A1),tR1),(mn1,P1)),f1,g1) /\
   is_direct_trans (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (ag1010_prod (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)) (K0,D2,P2)
     ((((GL2,A2),tL2),(mo2,K0)),k2,(((GR2,A2),tR2),(mn2,P2)),f2,g2)`
    by fs[fagt_6_20_def, fagt_5_10_u1_par_def] >>
  fs[fagt_10_17_def] >>
  imp_res_tac fagt_10_10_aux_span >>
  `!x. MEM x (MAP ag1010_step ts1) ==> FST x IN c95_prods SIG Sd zc TG P` by
    metis_tac[fagt_10_18_aux_memts] >>
  `!x. MEM x (MAP ag1010_step ts2) ==> FST x IN c95_prods SIG Sd zc TG P` by
    metis_tac[fagt_10_18_aux_memts] >>
  `is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (c95_prods SIG Sd zc TG P) P1 K' /\
   is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (c95_prods SIG Sd zc TG P) P2 K'` by metis_tac[fagt_10_18_aux_trans] >>
  `is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (c95_prods SIG Sd zc TG P) K0 P1 /\
   is_transformation_P (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
     (c95_prods SIG Sd zc TG P) K0 P2` by metis_tac[fagt_10_18_aux_one] >>
  rewrite_tac[fagt_6_26_def, fagt_6_24_def] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  qexistsl_tac [`K'`,`MAP ag1010_step ts1`,`MAP ag1010_step ts2`,`N3`,`N4`,
                `v3`,`w3`,`v4`,`w4`,`N`,`z1`,`z2`,`z3`,`z4`] >>
  asm_rewrite_tac[]
QED

(* aux for 10.18: the theorem in the form of Thm 11.14 item 8, local confluence of Def 6.24 *)
Theorem fagt_10_18_aux_hlr:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P E' M'.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_gts SIG Sd zc TG P /\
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
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) ==>
       attr_strictly_confluent_pair SIG Sd zc TG P E' M'
         (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)) ==>
    is_locally_confluent (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (c95_prods SIG Sd zc TG P)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_ahs (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) (c95_prods SIG Sd zc TG P)` by
    (mp_tac (Q.SPECL [`SIG`,`Sd`,`zc`,`TG`,`P`] fagt_9_5_c1) >>
     asm_rewrite_tac[fagt_11_5_ag_def] >> strip_tac) >>
  `!X Y f. X IN (AGraphs_ATG SIG Sd zc TG).obj /\ Y IN (AGraphs_ATG SIG Sd zc TG).obj /\
           f IN (AGraphs_ATG SIG Sd zc TG).hom X Y ==>
           ?B0 C0 b0 u0 c0. is_initial_pushout (AGraphs_ATG SIG Sd zc TG)
             (agraphs_atg_M SIG Sd zc TG) X Y f B0 C0 b0 u0 c0` by
    (rpt strip_tac >> irule (CONJUNCT2 fagt_11_17) >> asm_rewrite_tac[]) >>
  irule fagt_6_28 >> asm_rewrite_tac[] >>
  qexistsl_tac [`E'`,`M'`] >> fs[fagt_9_20_def] >>
  rpt gen_tac >> strip_tac >>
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
  irule fagt_10_18_aux_strict >> asm_rewrite_tac[] >> fs[] >> metis_tac[]
QED

(* Thm 10.18 p219 l36 | deps: Thm 11.14, Thm 11.11, Thm 6.28, Lem 11.17, Fact 10.7, Def 5.27, Def 9.20, Def 9.4, Def 9.2, Def 10.13, Def 10.17, Lem 10.14, Thm 10.11 | proof: book *)
Theorem fagt_10_18:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P E' M'.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_gts SIG Sd zc TG P /\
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
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) ==>
       attr_strictly_confluent_pair SIG Sd zc TG P E' M'
         (A1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (A2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         K0 (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)) ==>
    !G H1 H2.
      attr_gt_direct SIG Sd zc TG P G H1 /\
      attr_gt_direct SIG Sd zc TG P G H2 ==>
      ?X. attr_gt_star SIG Sd zc TG P H1 X /\ attr_gt_star SIG Sd zc TG P H2 X
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_18_aux_hlr >> rewrite_tac[fagt_6_24_local_def] >> strip_tac >>
  rpt gen_tac >> rewrite_tac[attr_gt_direct_def] >> strip_tac >>
  imp_res_tac fagt_10_14_aux_step >>
  fs[GSYM fagt_11_11_aux_33] >>
  qmatch_asmsub_abbrev_tac `is_direct_trans _ _ pp1 (G,D,H1) dd1` >>
  qmatch_asmsub_abbrev_tac `is_direct_trans _ _ pp2 (G,D',H2) dd2` >>
  first_x_assum (qspecl_then [`G`,`H1`,`H2`,`pp1`,`pp2`,`D`,`D'`,`dd1`,`dd2`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[fagt_10_18_aux_mem] >> conj_tac
               >- (qexists_tac `(Alg',(GL,tL),(GK,tK),(GR,tR),l,r)` >>
                   simp[Abbr`pp1`, ag1010_prod_def])
               >> qexists_tac `(Alg'',(GL',tL'),(GK',tK'),(GR',tR'),l',r')` >>
                  simp[Abbr`pp2`, ag1010_prod_def]) >>
  metis_tac[fagt_10_18_aux_star]
QED
