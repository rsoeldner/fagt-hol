Theory agraph9_14

Ancestors agraph11_11 agraph11_5 agraph11_3 agraph10_14 agraph9_12 agraph9_2 agraph9_1 agraph4_11c8 agraph8_10 agraph8_8 hlr5_12 hlr5_9 hlr5_2 hlr5_1 hlr4_4 catA_1b catA_1 pred_set

(* aux for 9.14: AGraphs_ATG with atg_M is an adhesive HLR category *)
Theorem fagt_9_14_aux_adh:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph).
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    is_category (AGraphs_ATG SIG Sd zc TG) /\
    is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
Proof
  rpt strip_tac
  >- metis_tac[fagt_11_3_aux_cat]
  >> REWRITE_TAC [GSYM fagt_11_11_aux_33] >>
  irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]
QED

(* aux for 9.14: a direct transformation of AGraphs_ATG by a typed attributed production, read back with its tagged matches *)
Theorem fagt_9_14_aux_back:
  !SIG Sd zc TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    is_typed_attr_production SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r /\
    is_direct_trans (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
      (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
       (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
      (G,D,H) (m,k,n,f,g) ==>
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
      G (FST (SND m)) D k f H (FST (SND n)) g /\
    m = (((GL,Alg),tL),(FST (SND m),G)) /\
    n = (((GR,Alg),tR),(FST (SND n),H))
Proof
  rpt strip_tac
  >- (irule fagt_10_14_aux_back >> asm_rewrite_tac[])
  >> fs[fagt_5_2_def] >> imp_res_tac fagt_10_14_aux_tag
QED

(* Thm 9.14 p192 l3 | deps: Def 9.2, Def 9.12, Thm 11.14, Thm 5.12, Thm 11.11 | proof: book *)
Theorem fagt_9_14:
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph)
     Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
     Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
     G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2.
     INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
     (!s. s IN SIG.sorts ==> zc s = s) /\
     DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
     attr_par_indep SIG Sd zc TG
       (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
       (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
       G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2) ==>
     ?G' m2' D2' k2' f2' n2' g2' m1' D1' k1' f1' n1' g1'.
       attr_seq_indep SIG Sd zc TG
         (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         G (m1,D1,k1,f1,H1,n1,g1) (m2',D2',k2',f2',G',n2',g2') /\
       attr_seq_indep SIG Sd zc TG
         (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         G (m2,D2,k2,f2,H2,n2,g2) (m1',D1',k1',f1',G',n1',g1')) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph)
     Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
     Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
     G m1 D1 k1 f1 H1 n1 g1 m2' D2' k2' f2' G' n2' g2'.
     INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
     (!s. s IN SIG.sorts ==> zc s = s) /\
     DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
     attr_seq_indep SIG Sd zc TG
       (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
       (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
       G (m1,D1,k1,f1,H1,n1,g1) (m2',D2',k2',f2',G',n2',g2') ==>
     ?H2 m2 D2 k2 f2 n2 g2 m1' D1' k1' f1' n1' g1'.
       attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
         H2 m1' D1' k1' f1' G' n1' g1' /\
       attr_par_indep SIG Sd zc TG
         (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
         (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
         G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2))
Proof
  conj_tac >> rpt gen_tac >> strip_tac >>
  drule_all fagt_9_14_aux_adh >> strip_tac
  >- (fs[fagt_9_12_def] >>
      `is_typed_attr_production SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
       is_typed_attr_production SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2` by
        fs[fagt_9_2_def] >>
      imp_res_tac fagt_10_14_aux_step >>
      qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`atg_M SIG Sd zc TG`,
                   `((GL1,Alg1),tL1)`,`((GK1,Alg1),tK1)`,`((GR1,Alg1),tR1)`,
                   `(((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1)))`,`(((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1)))`,
                   `((GL2,Alg2),tL2)`,`((GK2,Alg2),tK2)`,`((GR2,Alg2),tR2)`,
                   `(((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2)))`,`(((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2)))`,
                   `G`,`D1`,`H1`,`D2`,`H2`,
                   `(((GL1,Alg1),tL1),(m1,G))`,`k1`,`(((GR1,Alg1),tR1),(n1,H1))`,`f1`,`g1`,
                   `(((GL2,Alg2),tL2),(m2,G))`,`k2`,`(((GR2,Alg2),tR2),(n2,H2))`,`f2`,`g2`]
        mp_tac (CONJUNCT1 fagt_5_12) >>
      impl_tac >- (asm_rewrite_tac[fagt_5_9_par_def] >> metis_tac[]) >>
      strip_tac >>
      fs[fagt_5_9_def] >>
      imp_res_tac fagt_9_14_aux_back >>
      qexistsl_tac [`G'`,`FST (SND m2')`,`D2'`,`k2'`,`f2'`,`FST (SND n2')`,`g2'`,
                    `FST (SND m1')`,`D1'`,`k1'`,`f1'`,`FST (SND n1')`,`g1'`] >>
      fs[fagt_9_12_seq_def] >>
      qpat_x_assum `m2' = _` (assume_tac o GSYM) >>
      qpat_x_assum `m1' = _` (assume_tac o GSYM) >>
      qpat_x_assum `n2' = _` (assume_tac o GSYM) >>
      qpat_x_assum `n1' = _` (assume_tac o GSYM) >>
      asm_rewrite_tac[] >> metis_tac[])
  >> fs[fagt_9_12_seq_def] >>
  `is_typed_attr_production SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
   is_typed_attr_production SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2` by
    fs[fagt_9_2_def] >>
  imp_res_tac fagt_10_14_aux_step >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`atg_M SIG Sd zc TG`,
               `((GL1,Alg1),tL1)`,`((GK1,Alg1),tK1)`,`((GR1,Alg1),tR1)`,
               `(((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1)))`,`(((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1)))`,
               `((GL2,Alg2),tL2)`,`((GK2,Alg2),tK2)`,`((GR2,Alg2),tR2)`,
               `(((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2)))`,`(((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2)))`,
               `G`,`D1`,`H1`,`D2'`,`G'`,
               `(((GL1,Alg1),tL1),(m1,G))`,`k1`,`(((GR1,Alg1),tR1),(n1,H1))`,`f1`,`g1`,
               `(((GL2,Alg2),tL2),(m2',H1))`,`k2'`,`(((GR2,Alg2),tR2),(n2',G'))`,`f2'`,`g2'`]
    mp_tac (CONJUNCT2 fagt_5_12) >>
  impl_tac >- (asm_rewrite_tac[fagt_5_9_def] >> metis_tac[]) >>
  strip_tac >>
  fs[fagt_5_9_par_def] >>
  imp_res_tac fagt_9_14_aux_back >>
  qexistsl_tac [`H2`,`FST (SND m2)`,`D2`,`k2`,`f2`,`FST (SND n2)`,`g2`,
                `FST (SND m1')`,`D1'`,`k1'`,`f1'`,`FST (SND n1')`,`g1'`] >>
  fs[fagt_9_12_def] >>
  qpat_x_assum `m2 = _` (assume_tac o GSYM) >>
  qpat_x_assum `n2 = _` (assume_tac o GSYM) >>
  asm_rewrite_tac[] >> metis_tac[]
QED
