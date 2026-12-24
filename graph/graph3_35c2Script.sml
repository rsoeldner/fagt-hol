Theory graph3_35c2

Ancestors graph3_35c2n graph3_35c2m graph3_35c2l graph3_35c2e graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_34e graph3_34c graph3_33u1 graph3_32u1 graph3_32 graph3_31 graph3_31u1 graph3_30u1 graph3_6u1 graph3_2 graph2_2 graph2_1 pred_set relation

(* aux for 3.35-c2: no production applies to H1 or to H2 *)
Theorem fagt_3_35_c2_aux_dead:
  ~tgt_direct ME_TG ME_prods (c2_H1,c2_tH1) HH /\
  ~tgt_direct ME_TG ME_prods (c2_H2,c2_tH2) HH
Proof
  PairCases_on `HH` >>
  simp[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def,
       ME_enter_def, ME_exit_def, tdpo_step_def, GraphsTG_def] >>
  conj_tac >> rpt gen_tac >> CCONTR_TAC >> fs[] >> rpt BasicProvers.VAR_EQ_TAC >>
  imp_res_tac fagt_3_35_c2_aux_en_9_sf >> imp_res_tac fagt_3_35_c2_aux_en_9_st1 >>
  imp_res_tac fagt_3_35_c2_aux_en_9_st2 >> imp_res_tac fagt_3_35_c2_aux_en_9_en >>
  imp_res_tac fagt_3_35_c2_aux_en_9_ex >> imp_res_tac fagt_3_35_c2_aux_en_10_sf >>
  imp_res_tac fagt_3_35_c2_aux_en_10_st1 >> imp_res_tac fagt_3_35_c2_aux_en_10_st2 >>
  imp_res_tac fagt_3_35_c2_aux_en_10_en >> imp_res_tac fagt_3_35_c2_aux_en_10_ex
QED

(* aux for 3.35-c2: everything derivable from H1 or H2 is isomorphic to it *)
Theorem fagt_3_35_c2_aux_stuck:
  (tgt_star ME_TG ME_prods (c2_H1,c2_tH1) YY ==>
   ?i. iso (GraphsTG ME_TG) (c2_H1,c2_tH1) YY i) /\
  (tgt_star ME_TG ME_prods (c2_H2,c2_tH2) YY ==>
   ?i. iso (GraphsTG ME_TG) (c2_H2,c2_tH2) YY i)
Proof
  rw[tgt_star_def] >> irule fagt_3_31_aux_path >> simp[fagt_2_12_c3] >>
  (conj_tac >- simp[GraphsTG_def, fagt_3_35_c2_aux_s14_wf, fagt_3_35_c2_aux_s15_wf,
                    fagt_3_35_c2_aux_s14_T1, fagt_3_35_c2_aux_s15_T1]) >>
  qexists_tac `tgt_direct ME_TG ME_prods` >>
  asm_simp_tac bool_ss [fagt_3_35_c2_aux_dead] >>
  metis_tac[fagt_3_32_aux_tiso_step]
QED

(* aux for 3.35-c2: H1 and H2 are not isomorphic *)
Theorem fagt_3_35_c2_aux_niso:
  ~iso (GraphsTG ME_TG) (c2_H1,c2_tH1) (c2_H2,c2_tH2) i
Proof
  simp[fagt_2_15_aux_21, fagt_3_35_c2_aux_s14_wf, fagt_3_35_c2_aux_s15_wf,
       fagt_3_35_c2_aux_s14_T1, fagt_3_35_c2_aux_s15_T1] >>
  disj1_tac >> strip_tac >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss())
    [fagt_2_6_mor_def, fagt_2_4_def, c2_H1_def, c2_tH1_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `i.fE 2 = 2` by (qpat_assum `i.fE 2 IN _` mp_tac >> qpat_assum `c2_tH2.fE (i.fE 2) = _` mp_tac >>
     rpt (pop_assum kall_tac) >> qspec_tac (`i.fE 2`,`y`) >> gen_tac >> strip_tac >>
     simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `i.fE 6 = 6` by (qpat_assum `i.fE 6 IN _` mp_tac >> qpat_assum `c2_tH2.fE (i.fE 6) = _` mp_tac >>
     rpt (pop_assum kall_tac) >> qspec_tac (`i.fE 6`,`y`) >> gen_tac >> strip_tac >>
     simp[c2_H2_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
     rpt (pop_assum mp_tac) >> EVAL_TAC) >>
  `i.fV 1 = c2_H2.t 2 /\ i.fV 1 = c2_H2.t 6` by metis_tac[] >>
  `c2_H2.t 2 = c2_H2.t 6` by metis_tac[] >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> EVAL_TAC
QED

(* aux for 3.35-c2: X =setFlag=> H1 and X =setFlag=> H2 cannot be joined *)
Theorem fagt_3_35_c2_aux_nlc:
  ~is_tlocally_confluent_gts ME_TG ME_prods
Proof
  rw[fagt_3_30_u1_tlocal_def] >>
  qexistsl_tac [`(c2_X,c2_tX)`,`(c2_H1,c2_tH1)`,`(c2_H2,c2_tH2)`] >>
  `ME_setFlag IN ME_prods` by simp[ME_prods_def] >> fs[ME_setFlag_def] >>
  rpt conj_tac
  >- (rw[tgt_direct_def] >> metis_tac[fagt_3_35_c2_aux_s14_step])
  >- (rw[tgt_direct_def] >> metis_tac[fagt_3_35_c2_aux_s15_step]) >>
  rpt strip_tac >> CCONTR_TAC >> fs[] >>
  imp_res_tac fagt_3_35_c2_aux_stuck >>
  metis_tac[fagt_3_35_c2_aux_niso, fagt_3_32_aux_iso_sym, fagt_3_31_aux_iso_trans,
            fagt_2_12_c3]
QED

(* aux for 3.35-c2: by Thm 3.34, not every critical pair of MutualExclusion is strictly confluent *)
Theorem fagt_3_35_c2_aux_ncp:
  ~(!L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2 (K0 : (num,num) graph) tK
      o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
       ((L1,tL1),(K1,tK1),(R1,tR1),l1,r1) IN ME_prods /\
       ((L2,tL2),(K2,tK2),(R2,tR2),l2,r2) IN ME_prods /\
       tcritical_pair ME_TG L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2
         K0 tK o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2 ==>
       fagt_3_33_u1_typed ME_TG (ptag ME_prods)
         ((L1,tL1),(K1,tK1),(R1,tR1),((K1,tK1),(l1,(L1,tL1))),((K1,tK1),(r1,(R1,tR1))))
         ((L2,tL2),(K2,tK2),(R2,tR2),((K2,tK2),(l2,(L2,tL2))),((K2,tK2),(r2,(R2,tR2))))
         ((K0,tK),(D1,tD1),(P1,tP1))
         (((L1,tL1),(o1,(K0,tK))),((K1,tK1),(k1,(D1,tD1))),((R1,tR1),(n1,(P1,tP1))),
          ((D1,tD1),(f1,(K0,tK))),((D1,tD1),(g1,(P1,tP1))))
         ((D2,tD2),(P2,tP2))
         (((L2,tL2),(o2,(K0,tK))),((K2,tK2),(k2,(D2,tD2))),((R2,tR2),(n2,(P2,tP2))),
          ((D2,tD2),(f2,(K0,tK))),((D2,tD2),(g2,(P2,tP2)))))
Proof
  strip_tac >>
  `is_tlocally_confluent_gts ME_TG ME_prods` suffices_by simp[fagt_3_35_c2_aux_nlc] >>
  match_mp_tac (MATCH_MP (Q.INST_TYPE [`:'v` |-> `:num`, `:'e` |-> `:num`] fagt_3_34_typed)
                 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)) >>
  conj_tac >- ACCEPT_TAC fagt_3_6_u1_aux_is_tgts >>
  first_assum ACCEPT_TAC
QED

(* Claim 3.35-c2 p62 l3 | deps: Thm 3.34, Constr 3.6-u1, 3.30-u1, 3.31-u1, 3.33-u1 | proof: own *)
Theorem fagt_3_35_c2:
  (* (a) the cycle, and nontermination *)
  (?AA EE GG.
     tgt_direct ME_TG {ME_setFlag} (sf_S,sf_tS) AA /\
     tgt_direct ME_TG {ME_setTurn2} AA EE /\
     tgt_direct ME_TG {ME_enter} EE GG /\
     tgt_direct ME_TG {ME_exit} GG (sf_S,sf_tS)) /\
  (?GGs. GGs 0 = (sf_S,sf_tS) /\
         !n. tgt_direct ME_TG ME_prods (GGs n) (GGs (SUC n))) /\
  ~tgts_terminating ME_TG ME_prods /\
  (* (b) confluent and locally confluent on the graphs derivable from S *)
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_star ME_TG ME_prods XX HH1 /\ tgt_star ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY) /\
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_direct ME_TG ME_prods XX HH1 /\ tgt_direct ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY) /\
  (* (c) negated: not locally confluent on all typed graphs, so not all critical pairs strictly confluent *)
  ~is_tlocally_confluent_gts ME_TG ME_prods /\
  ~(!L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2 (K0 : (num,num) graph) tK
      o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2.
       ((L1,tL1),(K1,tK1),(R1,tR1),l1,r1) IN ME_prods /\
       ((L2,tL2),(K2,tK2),(R2,tR2),l2,r2) IN ME_prods /\
       tcritical_pair ME_TG L1 tL1 K1 tK1 R1 tR1 l1 r1 L2 tL2 K2 tK2 R2 tR2 l2 r2
         K0 tK o1 D1 tD1 k1 f1 P1 tP1 n1 g1 o2 D2 tD2 k2 f2 P2 tP2 n2 g2 ==>
       fagt_3_33_u1_typed ME_TG (ptag ME_prods)
         ((L1,tL1),(K1,tK1),(R1,tR1),((K1,tK1),(l1,(L1,tL1))),((K1,tK1),(r1,(R1,tR1))))
         ((L2,tL2),(K2,tK2),(R2,tR2),((K2,tK2),(l2,(L2,tL2))),((K2,tK2),(r2,(R2,tR2))))
         ((K0,tK),(D1,tD1),(P1,tP1))
         (((L1,tL1),(o1,(K0,tK))),((K1,tK1),(k1,(D1,tD1))),((R1,tR1),(n1,(P1,tP1))),
          ((D1,tD1),(f1,(K0,tK))),((D1,tD1),(g1,(P1,tP1))))
         ((D2,tD2),(P2,tP2))
         (((L2,tL2),(o2,(K0,tK))),((K2,tK2),(k2,(D2,tD2))),((R2,tR2),(n2,(P2,tP2))),
          ((D2,tD2),(f2,(K0,tK))),((D2,tD2),(g2,(P2,tP2)))))
Proof
  rpt conj_tac
  >- (qexistsl_tac [`(c2_A,c2_tA)`,`(c2_A,c2_tE)`,`(c2_A,c2_tG)`] >>
      rw[tgt_direct_def, ME_setFlag_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
      metis_tac[fagt_3_35_c2_aux_s1_step, fagt_3_35_c2_aux_s2_step,
                fagt_3_35_c2_aux_s3_step, fagt_3_35_c2_aux_s4_step])
  >- (qexists_tac `c2_seq` >> simp[fagt_3_35_c2_aux_inf])
  >- ACCEPT_TAC fagt_3_35_c2_aux_nonterm
  >- ACCEPT_TAC (CONJUNCT1 fagt_3_35_c2_aux_conf)
  >- ACCEPT_TAC (CONJUNCT2 fagt_3_35_c2_aux_conf)
  >- ACCEPT_TAC fagt_3_35_c2_aux_nlc
  >- ACCEPT_TAC fagt_3_35_c2_aux_ncp
QED
