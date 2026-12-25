Theory agraph10_20c2a

Ancestors agraph10_20c1a agraph10_19c1 agraph10_19c2 agraph10_18 agraph10_17 agraph10_16c2d agraph10_16c2a agraph10_16c3a agraph10_13 agraph9_4 agraph9_2 agraph9_6u1 agraph9_6u1a agraph12_2c3 agraph8_8 catA_1 pred_set list pair

(* aux for 10.20-c2: a critical pair of 10.20-c1 is a critical pair in the language of 10.16-c2 *)
Theorem fagt_10_20_c2_aux_lcp:
  !p1 p2 K c1 c2. c1020_cp p1 p2 K c1 c2 ==> c1016_lcp p1 p2 K (FST c1) (FST c2)
Proof
  rpt gen_tac >> PairCases_on `c1` >> PairCases_on `c2` >>
  rewrite_tac[c1020_cp_def, c1016_lcp_def, FST] >> metis_tac[]
QED

(* aux for 10.20-c2: productions with count 0 in 10.16-c2 have no critical pair in the language *)
Theorem fagt_10_20_c2_aux_none:
  !p1 p2 K c1 c2. c1016_cpn p1 p2 0 ==> ~c1020_cp p1 p2 K c1 c2
Proof
  rpt strip_tac >> drule fagt_10_20_c2_aux_lcp >>
  fs[c1016_cpn_def]
QED

(* aux for 10.20-c2: a critical pair of MethodModeling in the language is one of the seven ordered pairs of 10.20-c1 *)
Theorem fagt_10_20_c2_aux_pairs:
  !p1 p2 K c1 c2.
    p1 IN mm_P /\ p2 IN mm_P /\ c1020_cp p1 p2 K c1 c2 ==>
    p1 = mm_addParameter /\ p2 = mm_addParameter \/
    p1 = mm_addParameter /\ p2 = mm_checkNewParameter \/
    p1 = mm_checkNewParameter /\ p2 = mm_addParameter \/
    p1 = mm_checkNewParameter /\ p2 = mm_checkNewParameter \/
    p1 = mm_checkNewParameter /\ p2 = mm_exchangeParameter \/
    p1 = mm_exchangeParameter /\ p2 = mm_checkNewParameter \/
    p1 = mm_exchangeParameter /\ p2 = mm_exchangeParameter
Proof
  rpt strip_tac >>
  `~c1016_cpn p1 p2 0` by metis_tac[fagt_10_20_c2_aux_none] >>
  `p1 <> mm_addMethod /\ p2 <> mm_addMethod /\ p1 <> mm_addClass /\ p2 <> mm_addClass` by
    metis_tac[fagt_10_16_c2_aux_zeros] >>
  `~(p1 = mm_addParameter /\ p2 = mm_exchangeParameter) /\
   ~(p1 = mm_exchangeParameter /\ p2 = mm_addParameter)` by
    metis_tac[fagt_10_16_c2_aux_zeros] >>
  qpat_x_assum `p1 IN mm_P` (strip_assume_tac o REWRITE_RULE [mm_P_def, IN_INSERT, NOT_IN_EMPTY]) >>
  qpat_x_assum `p2 IN mm_P` (strip_assume_tac o REWRITE_RULE [mm_P_def, IN_INSERT, NOT_IN_EMPTY]) >>
  metis_tac[]
QED

(* aux for 10.20-c2: every critical pair of MethodModeling in the language is strictly confluent, given the joins of 10.20-c1 *)
Theorem fagt_10_20_c2_aux_scp:
  c1020_c1 /\ c1020_c2 /\ c1020_c3 /\ c1020_c4 /\ c1020_c5 ==>
  !p1 p2 K c1 c2.
    p1 IN mm_P /\ p2 IN mm_P /\ c1020_cp p1 p2 K c1 c2 ==>
    attr_strictly_confluent_pair mm_sig mm_SD I mm_TG mm_P
      (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG) p1 p2 K c1 c2
Proof
  strip_tac >> rpt strip_tac >>
  `mm_addParameter IN mm_P /\ mm_exchangeParameter IN mm_P /\ mm_checkNewParameter IN mm_P` by
    rewrite_tac[mm_P_def, IN_INSERT] >>
  `?r1 r2. c1020_sj K c1 c2 r1 r2 /\ (!x. MEM x r1 ==> x IN mm_P) /\ (!x. MEM x r2 ==> x IN mm_P)`
    suffices_by metis_tac[fagt_10_20_c1_aux_sj] >>
  `!a b. a IN mm_P /\ b IN mm_P ==> (!x. MEM x [a; b] ==> x IN mm_P)` by
    (rewrite_tac[MEM] >> metis_tac[]) >>
  `!a. a IN mm_P ==> (!x. MEM x [a] ==> x IN mm_P)` by
    (rewrite_tac[MEM] >> metis_tac[]) >>
  `!x. MEM x [] ==> x IN mm_P` by rewrite_tac[MEM] >>
  drule_all fagt_10_20_c2_aux_pairs >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
  >- metis_tac[c1020_c1_def]
  >- metis_tac[c1020_c2_def]
  >- metis_tac[c1020_c2_def]
  >- (`?o1 D1 k1 f1 P1 n1 g1. c1 = (o1,D1,k1,f1,P1,n1,g1)` by metis_tac[pair_CASES] >>
      `?o2 D2 k2 f2 P2 n2 g2. c2 = (o2,D2,k2,f2,P2,n2,g2)` by metis_tac[pair_CASES] >>
      metis_tac[c1020_c3_def])
  >- metis_tac[c1020_c4_def]
  >- metis_tac[c1020_c4_def]
  >> metis_tac[c1020_c5_def]
QED

(* aux for 10.20-c2: MethodModeling is locally confluent on its language, given the joins of 10.20-c1 *)
Theorem fagt_10_20_c2_aux_lc:
  c1020_c1 /\ c1020_c2 /\ c1020_c3 /\ c1020_c4 /\ c1020_c5 ==>
  !G H1 H2.
    G IN typed_attr_language fagt_9_6_u1 /\
    attr_gt_direct mm_sig mm_SD I mm_TG mm_P G H1 /\
    attr_gt_direct mm_sig mm_SD I mm_TG mm_P G H2 ==>
    ?X. attr_gt_star mm_sig mm_SD I mm_TG mm_P H1 X /\
        attr_gt_star mm_sig mm_SD I mm_TG mm_P H2 X
Proof
  disch_then (assume_tac o MATCH_MP fagt_10_20_c2_aux_scp) >>
  strip_assume_tac fagt_9_6_u1_aux_norm >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`agM2 mm_sig mm_SD I mm_TG`]
    mp_tac fagt_10_19_c2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rewrite_tac[fagt_9_6_u1_def] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_P`,`mm_S`,
               `agE2p mm_sig mm_SD I mm_TG`,`agM2 mm_sig mm_SD I mm_TG`]
    mp_tac fagt_10_19_c1 >>
  impl_tac >- (
    asm_rewrite_tac[fagt_10_16_c3_aux_pf,
                    REWRITE_RULE [fagt_9_6_u1_def] (CONJUNCT1 fagt_9_6_u1_aux_grammar)] >>
    rpt strip_tac >> first_x_assum irule >>
    asm_rewrite_tac[c1020_cp_def, fagt_9_6_u1_def] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
