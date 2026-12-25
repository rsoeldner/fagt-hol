Theory agraph9_27

Ancestors agraph11_16 agraph11_11 agraph11_5 agraph11_3 agraph10_14 agraph9_25 agraph9_24 agraph9_22u1 agraph9_21c4 agraph9_20 agraph9_19u1 agraph9_2 agraph9_1 agraph4_11c8 hlr5_29 hlr5_27 hlr5_25 hlr5_21 hlr5_20 hlr5_12 hlr5_2 catA_1b catA_1 pred_set

(* Fact 9.27 p203 l49 | deps: Thm 11.14, Thm 11.11, Fact 5.29, Lem 11.16, Def 5.25, Def 5.27, Def 9.20, Ex 9.22, Def 9.24, Def 9.25, Def 9.2 | proof: book *)
Theorem fagt_9_27:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) E' M'
    Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 G' n2 g2.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    fagt_9_20 SIG Sd zc TG E' M' /\
    (M' = agM0 SIG Sd zc TG \/ M' = agM2 SIG Sd zc TG) /\
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      G m1 D1 k1 f1 H1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      H1 m2 D2 k2 f2 G' n2 g2 ==>
    ?E e1 e2.
      is_E_dependency_AGraphs_ATG SIG Sd zc TG E'
        (((GL1,Alg1),tL1),((GK1,Alg1),tK1),((GR1,Alg1),tR1),
         (((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1))), (((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1))))
        (((GL2,Alg2),tL2),((GK2,Alg2),tK2),((GR2,Alg2),tR2),
         (((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2))), (((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2))))
        E e1 e2 /\
      is_E_related_AGraphs_ATG SIG Sd zc TG E'
        (((GL1,Alg1),tL1),((GK1,Alg1),tK1),((GR1,Alg1),tR1),
         (((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1))), (((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1))))
        (((GL2,Alg2),tL2),((GK2,Alg2),tK2),((GR2,Alg2),tR2),
         (((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2))), (((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2))))
        E e1 e2
        (G,D1,H1) ((((GL1,Alg1),tL1),(m1,G)),k1,(((GR1,Alg1),tR1),(n1,H1)),f1,g1)
        (D2,G') ((((GL2,Alg2),tL2),(m2,H1)),k2,(((GR2,Alg2),tR2),(n2,G')),f2,g2)
Proof
  rpt gen_tac >> strip_tac >>
  `has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) M'` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`M'`] mp_tac (CONJUNCT2 fagt_11_16) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  imp_res_tac fagt_10_14_aux_step >>
  fs[fagt_9_24_def, fagt_9_25_related_def, fagt_9_20_def,
     GSYM fagt_11_5_ag_def, GSYM fagt_11_11_aux_33] >>
  irule fagt_5_29 >> asm_rewrite_tac[] >> metis_tac[]
QED
