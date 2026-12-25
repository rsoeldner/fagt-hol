Theory graph3_26c1

Ancestors graph3_26 graph3_25u1 graph3_34e graph3_34 graph3_33u1 graph3_33 hlr6_2c1 hlr7_1c2 hlr5_29 hlr5_27 hlr5_25 hlr5_23 hlr5_23a hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_18 hlr4_13 hlr4_4 graph3_20 agraph11_11 graph2_2 graph2_1 catA_1b catA_1 pred_set list

(* aux for 3.26-c1 *)
Inductive c326_seq:
  (!C M p G D H d.
     is_direct_trans C M p (G,D,H) d ==> c326_seq C M [p] G H) /\
  (!C M ps p G H D H' d.
     c326_seq C M ps G H /\ is_direct_trans C M p (H,D,H') d ==>
     c326_seq C M (ps ++ [p]) G H')
End

(* aux for 3.26-c1 *)
Inductive c326_iter:
  (!C M E' p. c326_iter C M E' [p] [] p) /\
  (!C M E' ps Es L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2 L K R l r.
     c326_iter C M E' ps Es (L1,K1,R1,l1,r1) /\
     is_E_concurrent_production C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
       E e1 e2 (L,K,R,l,r) ==>
     c326_iter C M E' (ps ++ [(L2,K2,R2,l2,r2)]) (Es ++ [(E,e1,e2)]) (L,K,R,l,r))
End

(* aux for 3.26-c1 *)
Theorem fagt_3_26_c1_aux_1:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 ==>
    ?L K R l r. is_E_concurrent_production C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 (L,K,R,l,r)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_E_dependency _ _ _ _ _ _ _ _` (fn th =>
    assume_tac th >> strip_assume_tac (REWRITE_RULE [fagt_5_20_def] th)) >>
  qpat_x_assum `is_production _ _ L1 _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_1_def]) >>
  qpat_x_assum `is_production _ _ L2 _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_1_def]) >>
  qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  rename1 `is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1)` >>
  rename1 `is_pushout C (K2,L2,C2,E) (l2,s2) (ef2,e2)` >>
  `?L lC q1. is_pushout C (K1,L1,C1,L) (l1,s1) (lC,q1)` by metis_tac[] >>
  `?R rC q2. is_pushout C (K2,R2,C2,R) (r2,s2) (rC,q2)` by metis_tac[] >>
  `ef1 IN M /\ ef2 IN M /\ lC IN M /\ rC IN M` by metis_tac[] >>
  `?K0 kk1 kk2. is_pullback C (K0,C1,C2,E) (ef2,ef1) (kk1,kk2)` by metis_tac[] >>
  `kk1 IN M /\ kk2 IN M` by metis_tac[] >>
  `L IN C.obj /\ lC IN C.hom C1 L /\ q1 IN C.hom L1 L` by
    (qpat_x_assum `is_pushout C (K1,L1,C1,L) _ _` mp_tac >>
     PURE_REWRITE_TAC [fagt_A_17_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `R IN C.obj /\ rC IN C.hom C2 R /\ q2 IN C.hom R2 R` by
    (qpat_x_assum `is_pushout C (K2,R2,C2,R) _ _` mp_tac >>
     PURE_REWRITE_TAC [fagt_A_17_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `K0 IN C.obj /\ kk1 IN C.hom K0 C1 /\ kk2 IN C.hom K0 C2` by
    (qpat_x_assum `is_pullback C (K0,C1,C2,E) _ _` mp_tac >>
     PURE_REWRITE_TAC [fagt_A_22_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`L`,`K0`,`R`,`C.comp K0 C1 L lC kk1`,`C.comp K0 C2 R rC kk2`] >>
  simp[fagt_5_21_def] >>
  qexistsl_tac [`C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`kk1`,`kk2`,`lC`,`rC`,`q1`,`q2`] >>
  simp[fagt_5_1_def] >>
  metis_tac[fagt_5_29_aux_comp_hom]
QED

(* aux for 3.26-c1 *)
Theorem fagt_3_26_c1_aux_2:
  !C M ps G G'. c326_seq C M ps G G' ==>
    !E' Mp.
      is_category (C : ('o,'m) cat) /\ is_adhesive_hlr_category C M /\
      has_pair_factorization C E' Mp /\ has_M_Mprime_po_pb_decomp C M Mp ==>
      ?Es q D d. c326_iter C M E' ps Es q /\ is_direct_trans C M q (G,D,G') d
Proof
  ho_match_mp_tac c326_seq_ind >> rpt strip_tac
  >- (qexistsl_tac [`[]`,`p`,`D`,`d`] >> simp[c326_iter_rules])
  >> first_x_assum (qspecl_then [`E'`,`Mp`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `is_direct_trans C M q (G,D1,H) d1` >>
  rename1 `is_direct_trans C M p (H,D2,H') d2` >>
  PairCases_on `q` >> PairCases_on `p` >> PairCases_on `d1` >> PairCases_on `d2` >>
  qspecl_then [`C`,`M`,`E'`,`Mp`,`q0`,`q1`,`q2`,`q3`,`q4`,`p0`,`p1`,`p2`,`p3`,`p4`,
               `G`,`D1`,`H`,`D2`,`H'`,`d10`,`d11`,`d12`,`d13`,`d14`,
               `d20`,`d21`,`d22`,`d23`,`d24`] mp_tac fagt_5_29 >>
  impl_tac >- simp[] >> strip_tac >>
  `is_weak_adhesive_hlr_category C M` by metis_tac[fagt_5_29_aux_adh_weak] >>
  qspecl_then [`C`,`M`,`E'`,`q0`,`q1`,`q2`,`q3`,`q4`,`p0`,`p1`,`p2`,`p3`,`p4`,
               `E`,`e1`,`e2`] mp_tac fagt_3_26_c1_aux_1 >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `is_E_concurrent_production _ _ _ _ _ _ _ _ (L0,K0,R0,l0,r0)` >>
  `?cC1 cC2 cs1 cs2 cf1 cf2 ck1 ck2 clC crC cq1 cq2.
     is_E_concurrent_constr C M E' (q0,q1,q2,q3,q4) (p0,p1,p2,p3,p4) E e1 e2
       (cC1,cC2,cs1,cs2,cf1,cf2) (ck1,ck2,clC,crC,cq1,cq2) (L0,K0,R0,l0,r0)`
    by metis_tac[fagt_5_23_aux_1] >>
  `is_ahs C M {(q0,q1,q2,q3,q4); (p0,p1,p2,p3,p4)}` by
    (simp[fagt_5_4_ahs_def, fagt_5_29_aux_adh_weak] >> fs[fagt_5_2_def] >>
     rw[] >> simp[]) >>
  qspecl_then [`C`,`M`,`{(q0,q1,q2,q3,q4); (p0,p1,p2,p3,p4)}`,`E'`,
               `q0`,`q1`,`q2`,`q3`,`q4`,`p0`,`p1`,`p2`,`p3`,`p4`,`E`,`e1`,`e2`,
               `cC1`,`cC2`,`cs1`,`cs2`,`cf1`,`cf2`,`ck1`,`ck2`,`clC`,`crC`,`cq1`,`cq2`,
               `L0`,`K0`,`R0`,`l0`,`r0`] mp_tac fagt_5_23 >>
  impl_tac >- simp[] >>
  disch_then (drule o CONJUNCT1) >> strip_tac >>
  qexistsl_tac [`Es ++ [(E,e1,e2)]`,`(L0,K0,R0,l0,r0)`,`D`,`(m,k,n,f,g)`] >>
  asm_rewrite_tac[] >> metis_tac[c326_iter_rules]
QED

(* aux for 3.26-c1 *)
Theorem fagt_3_26_c1_aux_3:
  !(TG : ('vt,'et) graph).
    (trgtg_M TG : ((('v,'e) graph # ('v,'vt,'e,'et) gmor) #
                   ('v,'v,'e,'e) gmor #
                   (('v,'e) graph # ('v,'vt,'e,'et) gmor)) set) =
    tag_mono (GraphsTG TG)
Proof
  gen_tac >> simp[EXTENSION, trgtg_M_def, tag_mono_def] >> rpt gen_tac >>
  eq_tac >> rpt strip_tac >> gvs[]
  >- (PairCases_on `A` >> PairCases_on `B` >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [GraphsTG_def]) >>
      metis_tac[fagt_2_15_aux_19])
  >> PairCases_on `A` >> PairCases_on `B` >>
  `(A0,A1) IN (GraphsTG TG).obj /\ (B0,B1) IN (GraphsTG TG).obj` by fs[fagt_A_12_def] >>
  `wf_graph A0 /\ is_typed_graph TG A0 A1 /\ wf_graph B0 /\ is_typed_graph TG B0 B1`
    by fs[GraphsTG_def] >>
  qspecl_then [`TG`,`A0`,`B0`,`A1`,`B1`,`f`] mp_tac fagt_2_15_aux_19 >>
  asm_rewrite_tac[]
QED

(* over tag_cat C (ENCODING difference 10) *)
(* Claim 3.26-c1 p55 l18 | deps: Thm 3.26, Constr 3.25-u1, Thm 5.23, Fact 5.29 | proof: own *)
Theorem fagt_3_26_c1:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !ps (G : ('e,'v) graph) G'.
     c326_seq (tag_cat Graphs) trg_M ps G G' ==>
     ?Es q D d.
       c326_iter (tag_cat Graphs) trg_M gcrit_E ps Es q /\
       is_direct_trans (tag_cat Graphs) trg_M q (G,D,G') d) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph) ps (G : ('e,'v) graph # ('e,'e,'v,'v) gmor) G'.
     wf_graph TG /\
     c326_seq (tag_cat (GraphsTG TG)) (trgtg_M TG) ps G G' ==>
     ?Es q D d.
       c326_iter (tag_cat (GraphsTG TG)) (trgtg_M TG) tgcrit_E ps Es q /\
       is_direct_trans (tag_cat (GraphsTG TG)) (trgtg_M TG) q (G,D,G') d)
Proof
  conj_tac >> rpt strip_tac
  >- (`is_category (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat))` by metis_tac[fagt_11_11_aux_3, fagt_2_12_c2] >>
      `is_adhesive_hlr_category (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M` by metis_tac[fagt_4_18_aux_G] >>
      `has_M_Mprime_po_pb_decomp (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M trg_M`
        by metis_tac[e71_aux_decomp, fagt_5_29_aux_adh_weak] >>
      drule fagt_3_26_c1_aux_2 >> disch_then irule >>
      asm_rewrite_tac[] >> qexists_tac `trg_M` >> asm_rewrite_tac[] >>
      REWRITE_TAC [fagt_6_2_c1_aux_1, fagt_3_34_aux_1])
  >> `is_category (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat))` by metis_tac[fagt_11_11_aux_3, fagt_2_12_c3] >>
  `is_adhesive_hlr_category (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG)` by metis_tac[fagt_4_18_aux_TG] >>
  `has_M_Mprime_po_pb_decomp (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (trgtg_M TG)`
    by metis_tac[e71_aux_decomp, fagt_5_29_aux_adh_weak] >>
  drule fagt_3_26_c1_aux_2 >> disch_then irule >>
  asm_rewrite_tac[] >> qexists_tac `trgtg_M TG` >> asm_rewrite_tac[] >>
  REWRITE_TAC [fagt_3_26_c1_aux_3, fagt_3_34_aux_18]
QED
