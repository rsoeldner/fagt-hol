Theory agraph10_16c2a

Ancestors agraph10_16c3a agraph9_12 agraph9_23 agraph10_13 agraph9_4 agraph9_2 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph8_8 agraph8_6 agraph8_4 agraph8_1 catA_1 pred_set pair

(* aux for 10.16-c2: a critical pair for E'_2-M'_2 whose overlap is an M'_2-subgraph of a graph of the language *)
Definition c1016_lcp_def:
  c1016_lcp p1 p2 Q o1 o2 <=>
    ?D1 k1 f1 P1 n1 g1 D2 k2 f2 P2 n2 g2 G m.
      attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
        p1 p2 Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2) /\
      G IN typed_attr_language fagt_9_6_u1 /\
      m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom Q G /\ m IN agM2 mm_sig mm_SD I mm_TG
End

(* aux for 10.16-c2: facts of graphs derivable from the empty graph: one param edge into and one type edge out of a Parameter, one attribute of each kind per owner, one order per param edge, distinct orders per Method *)
Definition c1016_inv_def:
  c1016_inv (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    (!e1 e2. e1 IN g.EG /\ e2 IN g.EG /\ t.fEG e1 = MM_eg T_param /\ t.fEG e2 = MM_eg T_param /\
             g.targetG e1 = g.targetG e2 ==> e1 = e2) /\
    (!e1 e2. e1 IN g.EG /\ e2 IN g.EG /\ t.fEG e1 = MM_eg T_type /\ t.fEG e2 = MM_eg T_type /\
             g.sourceG e1 = g.sourceG e2 ==> e1 = e2) /\
    (!a1 a2. a1 IN g.ENA /\ a2 IN g.ENA /\ t.fENA a1 = t.fENA a2 /\
             g.sourceNA a1 = g.sourceNA a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN g.EEA /\ a2 IN g.EEA /\ g.sourceEA a1 = g.sourceEA a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN g.EEA /\ a2 IN g.EEA /\
             g.sourceG (g.sourceEA a1) = g.sourceG (g.sourceEA a2) /\
             g.targetEA a1 = g.targetEA a2 ==> a1 = a2)
End

(* aux for 10.16-c2: two overlaps of L1, L2 are isomorphic on graph nodes and all kinds of edges, compatibly with the matches *)
Definition c1016_sim_def:
  c1016_sim (GL1 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) (GL2 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (Q,o1,o2) (Q',o1',o2') <=>
    ?bV bE bA bB.
      BIJ bV (FST (FST Q)).VG (FST (FST Q')).VG /\ BIJ bE (FST (FST Q)).EG (FST (FST Q')).EG /\
      BIJ bA (FST (FST Q)).ENA (FST (FST Q')).ENA /\ BIJ bB (FST (FST Q)).EEA (FST (FST Q')).EEA /\
      (!x. x IN GL1.VG ==> bV ((FST o1).fVG x) = (FST o1').fVG x) /\
      (!x. x IN GL2.VG ==> bV ((FST o2).fVG x) = (FST o2').fVG x) /\
      (!x. x IN GL1.EG ==> bE ((FST o1).fEG x) = (FST o1').fEG x) /\
      (!x. x IN GL2.EG ==> bE ((FST o2).fEG x) = (FST o2').fEG x) /\
      (!x. x IN GL1.ENA ==> bA ((FST o1).fENA x) = (FST o1').fENA x) /\
      (!x. x IN GL2.ENA ==> bA ((FST o2).fENA x) = (FST o2').fENA x) /\
      (!x. x IN GL1.EEA ==> bB ((FST o1).fEEA x) = (FST o1').fEEA x) /\
      (!x. x IN GL2.EEA ==> bB ((FST o2).fEEA x) = (FST o2').fEEA x)
End

(* aux for 10.16-c2: up to isomorphism there are exactly k such critical pairs of p1, p2 *)
Definition c1016_cpn_def:
  c1016_cpn p1 p2 k <=>
    ?Q o1 o2.
      (!i. i < k ==> c1016_lcp p1 p2 (Q i) (o1 i) (o2 i)) /\
      (!i j. i < k /\ j < k /\
             c1016_sim (FST (FST (SND p1))) (FST (FST (SND p2)))
               (Q i,o1 i,o2 i) (Q j,o1 j,o2 j) ==> i = j) /\
      (!K0 a1 a2. c1016_lcp p1 p2 K0 a1 a2 ==>
         ?i. i < k /\ c1016_sim (FST (FST (SND p1))) (FST (FST (SND p2)))
                        (K0,a1,a2) (Q i,o1 i,o2 i))
End

(* aux for 10.16-c2: the matches of a critical pair map L1 and L2 into the overlap *)
Theorem fagt_10_16_c2_aux_img:
  !p1 p2 Q o1 o2.
    c1016_lcp p1 p2 Q o1 o2 ==>
    (!x. x IN (FST (FST (SND p1))).VG ==> (FST o1).fVG x IN (FST (FST Q)).VG) /\
    (!x. x IN (FST (FST (SND p2))).VG ==> (FST o2).fVG x IN (FST (FST Q)).VG) /\
    (!x. x IN (FST (FST (SND p1))).EG ==> (FST o1).fEG x IN (FST (FST Q)).EG) /\
    (!x. x IN (FST (FST (SND p2))).EG ==> (FST o2).fEG x IN (FST (FST Q)).EG) /\
    (!x. x IN (FST (FST (SND p1))).ENA ==> (FST o1).fENA x IN (FST (FST Q)).ENA) /\
    (!x. x IN (FST (FST (SND p2))).ENA ==> (FST o2).fENA x IN (FST (FST Q)).ENA) /\
    (!x. x IN (FST (FST (SND p1))).EEA ==> (FST o1).fEEA x IN (FST (FST Q)).EEA) /\
    (!x. x IN (FST (FST (SND p2))).EEA ==> (FST o2).fEEA x IN (FST (FST Q)).EEA)
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  simp[c1016_lcp_def, fagt_10_13_def, fagt_9_2_def] >> strip_tac >>
  gvs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def]
QED

(* aux for 10.16-c2: c1016_sim is symmetric when the matches land in the overlaps *)
Theorem fagt_10_16_c2_aux_sym:
  !GL1 GL2 Q o1 o2 Q' o1' o2'.
    (!x. x IN GL1.VG ==> (FST o1).fVG x IN (FST (FST Q)).VG) /\
    (!x. x IN GL2.VG ==> (FST o2).fVG x IN (FST (FST Q)).VG) /\
    (!x. x IN GL1.EG ==> (FST o1).fEG x IN (FST (FST Q)).EG) /\
    (!x. x IN GL2.EG ==> (FST o2).fEG x IN (FST (FST Q)).EG) /\
    (!x. x IN GL1.ENA ==> (FST o1).fENA x IN (FST (FST Q)).ENA) /\
    (!x. x IN GL2.ENA ==> (FST o2).fENA x IN (FST (FST Q)).ENA) /\
    (!x. x IN GL1.EEA ==> (FST o1).fEEA x IN (FST (FST Q)).EEA) /\
    (!x. x IN GL2.EEA ==> (FST o2).fEEA x IN (FST (FST Q)).EEA) /\
    c1016_sim GL1 GL2 (Q,o1,o2) (Q',o1',o2') ==>
    c1016_sim GL1 GL2 (Q',o1',o2') (Q,o1,o2)
Proof
  rw[c1016_sim_def] >>
  qexistsl_tac [`LINV bV (FST (FST Q)).VG`, `LINV bE (FST (FST Q)).EG`,
                `LINV bA (FST (FST Q)).ENA`, `LINV bB (FST (FST Q)).EEA`] >>
  simp[BIJ_LINV_BIJ] >> rpt strip_tac >>
  metis_tac[BIJ_LINV_INV, BIJ_DEF, LINV_DEF]
QED

(* aux for 10.16-c2: c1016_sim is transitive *)
Theorem fagt_10_16_c2_aux_trans:
  !GL1 GL2 Q o1 o2 Q' o1' o2' Q'' o1'' o2''.
    c1016_sim GL1 GL2 (Q,o1,o2) (Q',o1',o2') /\
    c1016_sim GL1 GL2 (Q',o1',o2') (Q'',o1'',o2'') ==>
    c1016_sim GL1 GL2 (Q,o1,o2) (Q'',o1'',o2'')
Proof
  rw[c1016_sim_def] >>
  qexistsl_tac [`bV' o bV`, `bE' o bE`, `bA' o bA`, `bB' o bB`] >>
  simp[] >> metis_tac[BIJ_COMPOSE]
QED

(* aux for 10.16-c2: c1016_cpn p1 p2 k and k' give an injection of count k into count k' *)
Theorem fagt_10_16_c2_aux_le:
  !p1 p2 k k'. c1016_cpn p1 p2 k /\ c1016_cpn p1 p2 k' ==> k <= k'
Proof
  rw[c1016_cpn_def] >>
  `!i. i < k ==> ?j. j < k' /\
         c1016_sim (FST (FST (SND p1))) (FST (FST (SND p2)))
           (Q i,o1 i,o2 i) (Q' j,o1' j,o2' j)` by metis_tac[] >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [GSYM RIGHT_EXISTS_IMP_THM, SKOLEM_THM]) >>
  `INJ f (count k) (count k')` suffices_by
    (strip_tac >> drule INJ_CARD >> simp[]) >>
  rw[INJ_DEF] >>
  qpat_x_assum `!i j. i < k /\ j < k /\ _ ==> _` irule >> simp[] >>
  `c1016_sim (FST (FST (SND p1))) (FST (FST (SND p2))) (Q y,o1 y,o2 y)
     (Q' (f x),o1' (f x),o2' (f x))` by metis_tac[] >>
  `c1016_sim (FST (FST (SND p1))) (FST (FST (SND p2))) (Q' (f x),o1' (f x),o2' (f x))
     (Q y,o1 y,o2 y)` by
    (irule fagt_10_16_c2_aux_sym >> simp[] >> metis_tac[fagt_10_16_c2_aux_img]) >>
  metis_tac[fagt_10_16_c2_aux_trans]
QED

(* aux for 10.16-c2: the number of critical pairs up to isomorphism is unique *)
Theorem fagt_10_16_c2_aux_uniq:
  !p1 p2 k k'. c1016_cpn p1 p2 k /\ c1016_cpn p1 p2 k' ==> k = k'
Proof
  metis_tac[fagt_10_16_c2_aux_le, arithmeticTheory.EQ_LESS_EQ]
QED

(* aux for 10.16-c2: swapping the two productions and the two matches of a critical pair in the language *)
Theorem fagt_10_16_c2_aux_lcpsym:
  !p1 p2 Q o1 o2. c1016_lcp p1 p2 Q o1 o2 ==> c1016_lcp p2 p1 Q o2 o1
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  simp[c1016_lcp_def, fagt_10_13_def] >> strip_tac >>
  rpt (goal_assum (first_assum o mp_then Any mp_tac)) >> conj_tac
  >- (qpat_x_assum `~attr_par_indep _ _ _ _ _ _ _ _ _` mp_tac >>
      simp[fagt_9_12_def] >> metis_tac[])
  >> gvs[agE2p_def, f923_jsurj_def] >> metis_tac[]
QED

(* aux for 10.16-c2: c1016_sim with the two sides swapped *)
Theorem fagt_10_16_c2_aux_simsym:
  !GL1 GL2 Q o1 o2 Q' o1' o2'.
    c1016_sim GL2 GL1 (Q,o2,o1) (Q',o2',o1') <=> c1016_sim GL1 GL2 (Q,o1,o2) (Q',o1',o2')
Proof
  rw[c1016_sim_def] >> eq_tac >> rw[] >>
  qexistsl_tac [`bV`,`bE`,`bA`,`bB`] >> simp[]
QED

(* aux for 10.16-c2: the count does not depend on the order of the two productions *)
Theorem fagt_10_16_c2_aux_cpnsym:
  !p1 p2 k. c1016_cpn p1 p2 k ==> c1016_cpn p2 p1 k
Proof
  rw[c1016_cpn_def] >>
  qexistsl_tac [`Q`,`o2`,`o1`] >> rpt conj_tac
  >- metis_tac[fagt_10_16_c2_aux_lcpsym]
  >- metis_tac[fagt_10_16_c2_aux_simsym]
  >> rpt strip_tac >> drule fagt_10_16_c2_aux_lcpsym >> strip_tac >>
  first_x_assum drule >> metis_tac[fagt_10_16_c2_aux_simsym]
QED

(* aux for 10.16-c2: sources, targets and data of W: Method 1, Classes 2, 3, Parameters 4, 5, 6 of 1 typed by 2, all with name s and kind in, orders 1, 2, 3, noOfPars 3 *)
Definition c1016_WF_def:
  c1016_WF =
    ([(MM_it 7,MM_it 1); (MM_it 8,MM_it 1); (MM_it 9,MM_it 1);
      (MM_it 10,MM_it 4); (MM_it 11,MM_it 5); (MM_it 12,MM_it 6)],
     [(MM_it 7,MM_it 4); (MM_it 8,MM_it 5); (MM_it 9,MM_it 6);
      (MM_it 10,MM_it 2); (MM_it 11,MM_it 2); (MM_it 12,MM_it 2)],
     [(MM_it 13,MM_it 1); (MM_it 14,MM_it 1); (MM_it 15,MM_it 2); (MM_it 16,MM_it 3);
      (MM_it 17,MM_it 4); (MM_it 18,MM_it 5); (MM_it 19,MM_it 6);
      (MM_it 20,MM_it 4); (MM_it 21,MM_it 5); (MM_it 22,MM_it 6)],
     [(MM_it 13,MM_val (V_string [])); (MM_it 14,MM_val (V_nat 3));
      (MM_it 15,MM_val (V_string [])); (MM_it 16,MM_val (V_string []));
      (MM_it 17,MM_val (V_string [])); (MM_it 18,MM_val (V_string [])); (MM_it 19,MM_val (V_string []));
      (MM_it 20,MM_val (V_pdk PK_in)); (MM_it 21,MM_val (V_pdk PK_in)); (MM_it 22,MM_val (V_pdk PK_in))],
     [(MM_it 23,MM_it 7); (MM_it 24,MM_it 8); (MM_it 25,MM_it 9)],
     [(MM_it 23,MM_val (V_nat 1)); (MM_it 24,MM_val (V_nat 2)); (MM_it 25,MM_val (V_nat 3))])
End

(* aux for 10.16-c2: the types of the items of W *)
Definition c1016_Wty_def:
  c1016_Wty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_vg T_Class); (MM_it 3,MM_vg T_Class);
     (MM_it 4,MM_vg T_Parameter); (MM_it 5,MM_vg T_Parameter); (MM_it 6,MM_vg T_Parameter);
     (MM_it 7,MM_eg T_param); (MM_it 8,MM_eg T_param); (MM_it 9,MM_eg T_param);
     (MM_it 10,MM_eg T_type); (MM_it 11,MM_eg T_type); (MM_it 12,MM_eg T_type);
     (MM_it 13,MM_ena T_mname); (MM_it 14,MM_ena T_noOfPars);
     (MM_it 15,MM_ena T_cname); (MM_it 16,MM_ena T_cname);
     (MM_it 17,MM_ena T_pname); (MM_it 18,MM_ena T_pname); (MM_it 19,MM_ena T_pname);
     (MM_it 20,MM_ena T_kind); (MM_it 21,MM_ena T_kind); (MM_it 22,MM_ena T_kind);
     (MM_it 23,MM_eea T_order); (MM_it 24,MM_eea T_order); (MM_it 25,MM_eea T_order)]
End

(* aux for 10.16-c2: the E-graph of W over D *)
Definition c1016_Wg_def:
  c1016_Wg = mm_gr mm_D c1016_WF {MM_it 1; MM_it 2; MM_it 3; MM_it 4; MM_it 5; MM_it 6}
               {MM_it 7; MM_it 8; MM_it 9; MM_it 10; MM_it 11; MM_it 12}
               {MM_it 13; MM_it 14; MM_it 15; MM_it 16; MM_it 17; MM_it 18; MM_it 19;
                MM_it 20; MM_it 21; MM_it 22}
               {MM_it 23; MM_it 24; MM_it 25}
End

(* aux for 10.16-c2: W, a typed attributed graph derivable from the empty graph into which every critical pair of the count embeds *)
Definition c1016_W_def:
  c1016_W = ((c1016_Wg, mm_D), mm_ty mm_D c1016_Wty c1016_Wg)
End
