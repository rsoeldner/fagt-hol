Theory agraph10_20c1c2e

Ancestors agraph10_20c1c1b agraph10_20c1c1a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11c1 algB_8 hlr7_18c1 catA_1b catA_1 pred_set

(* aux for 10.20-c1: if f2 factors through the mono f1 by z, then z and the identity are a pullback of f1, f2 *)
Theorem fagt_10_20_c1_aux_c2_pbz:
  !(C : ('o,'m) cat) D1 D2 Q f1 f2 z.
    is_category C /\ mono C D1 Q f1 /\ D1 IN C.obj /\ D2 IN C.obj /\ Q IN C.obj /\
    f1 IN C.hom D1 Q /\ f2 IN C.hom D2 Q /\ z IN C.hom D2 D1 /\ C.comp D2 D1 Q f1 z = f2 ==>
    is_pullback C (D2,D1,D2,Q) (f2,f1) (z,C.id D2)
Proof
  rpt strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  rewrite_tac[fagt_A_22_def] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `C.comp X D1 Q f1 (C.comp X D2 D1 z k) = C.comp X D1 Q f1 h` by metis_tac[] >>
  `C.comp X D2 D1 z k = h` by
    (qpat_x_assum `mono _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  rewrite_tac[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 10.20-c1: the join when the context D2 of the second step lies in the context D1 of the first and in all later contexts *)
Theorem fagt_10_20_c1_aux_c2_fin:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   A3 GL3 tL3 GK3 tK3 GR3 tR3 l3 r3 A4 GL4 tL4 GK4 tK4 GR4 tR4 l4 r4
   A5 GL5 tL5 GK5 tK5 GR5 tR5 l5 r5
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2
   Q' i D1' D f1' f a1 k1' P1' n1' g1' a2 k2' P2' n2' g2'
   m3 E3 k3 f3 X1 n3 g3 m4 E4 k4 f4 X n4 g4 m5 E5 k5 f5 n5 g5 z e3 e4 e5.
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) Q' Q i /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL1,A1),tL1) Q' Q i (((GL1,A1),tL1),(a1,Q')) = (((GL1,A1),tL1),(o1,Q)) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL2,A2),tL2) Q' Q i (((GL2,A2),tL2),(a2,Q')) = (((GL2,A2),tL2),(o2,Q)) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q' a1 D1' k1' f1' P1' n1' g1' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q' a2 D k2' f P2' n2' g2' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A3 (GL3,tL3) (GK3,tK3) (GR3,tR3) l3 r3 P1' m3 E3 k3 f3 X1 n3 g3 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A4 (GL4,tL4) (GK4,tK4) (GR4,tR4) l4 r4 X1 m4 E4 k4 f4 X n4 g4 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A5 (GL5,tL5) (GK5,tK5) (GR5,tR5) l5 r5 P2' m5 E5 k5 f5 X n5 g5 /\
    z IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D D1' /\
    e3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E3 /\
    e4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E4 /\
    e5 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E5 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D1' Q' f1' z = f /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E3 P1' f3 e3 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D1' P1' g1' z /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E5 P2' f5 e5 = g2' /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E3 X1 g3 e3 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E4 X1 f4 e4 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E4 X g4 e4 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E5 X g5 e5 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
      [(A3,(GL3,tL3),(GK3,tK3),(GR3,tR3),l3,r3); (A4,(GL4,tL4),(GK4,tK4),(GR4,tR4),l4,r4)]
      [(A5,(GL5,tL5),(GK5,tK5),(GR5,tR5),l5,r5)]
Proof
  rpt gen_tac >> strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  qpat_assum `attr_dpo_step _ _ _ _ A3 _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A4 _ _ _ _ _ X1 _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A5 _ _ _ _ _ P2' _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A1 _ _ _ _ _ Q' _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A2 _ _ _ _ _ Q' _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  `?N3 d3 d4. is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N3,E4,E3,X1) (g3,f4) (d4,d3)` by
    (qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`] mp_tac fagt_4_11_c9 >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`E4`,`E3`,`X1`,`g3`,`f4`] mp_tac o cj 2) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (D,D1',D,Q') (f,f1') (z,(AGraphs_ATG mm_sig mm_SD I mm_TG).id D)` by
    (irule fagt_10_20_c1_aux_c2_pbz >> asm_rewrite_tac[] >>
     qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`] mp_tac fagt_4_11_c8 >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (irule o cj 1) >> asm_rewrite_tac[]) >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).id D IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D D` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `h1 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D1' P1' g1' z` >>
  `h1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D P1'` by
    (qunabbrev_tac `h1` >> first_assum irule >> asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`D`,`E3`,`E4`,`E5`,`P1'`,`P2'`,`X1`,`X`,`D`,`N3`,
               `(AGraphs_ATG mm_sig mm_SD I mm_TG).id D`,
               `f3`,`g3`,`f4`,`g4`,`f5`,`g5`,`d3`,`d4`,`e3`,`e4`,`e5`,`h1`,`g2'`] mp_tac fagt_10_20_c1_aux_c1_span >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp D D P1' h1 ((AGraphs_ATG mm_sig mm_SD I mm_TG).id D) = h1` by
    metis_tac[] >>
  qunabbrev_tac `h1` >>
  qspecl_then [`A1`, `GL1`, `tL1`, `GK1`, `tK1`, `GR1`, `tR1`, `l1`, `r1`, `A2`, `GL2`, `tL2`,
               `GK2`, `tK2`, `GR2`, `tR2`, `l2`, `r2`, `A3`, `GL3`, `tL3`, `GK3`, `tK3`, `GR3`,
               `tR3`, `l3`, `r3`, `A4`, `GL4`, `tL4`, `GK4`, `tK4`, `GR4`, `tR4`, `l4`, `r4`, `A5`,
               `GL5`, `tL5`, `GK5`, `tK5`, `GR5`, `tR5`, `l5`, `r5`, `Q`, `o1`, `D1`, `k1`, `f1`,
               `P1`, `n1`, `g1`, `o2`, `D2`, `k2`, `f2`, `P2`, `n2`, `g2`, `Q'`, `i`, `a1`, `D1'`,
               `k1'`, `f1'`, `P1'`, `n1'`, `g1'`, `a2`, `D`, `k2'`, `f`, `P2'`, `n2'`, `g2'`, `m3`,
               `E3`, `k3`, `f3`, `X1`, `n3`, `g3`, `m4`, `E4`, `k4`, `f4`, `X`, `n4`, `g4`, `m5`,
               `E5`, `k5`, `f5`, `n5`, `g5`, `N3`, `d3`, `d4`, `D`, `z`,
               `(AGraphs_ATG mm_sig mm_SD I mm_TG).id D`, `z3`, `z4`]
    mp_tac fagt_10_20_c1_aux_c1_join >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

(* aux for 10.20-c1: the items of the graph with maps Fa map by f1, f2, f3, f4 one to one onto those of g, with types and structure kept *)
Definition c1020b_rd_def:
  c1020b_rd (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
            (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA f1 f2 f3 f4 <=>
    BIJ f1 V g.VG /\ BIJ f2 E g.EG /\ BIJ f3 NA g.ENA /\ BIJ f4 EA g.EEA /\
    (!v. v IN V ==> t.fVG (f1 v) = mm_fn ty v) /\
    (!e. e IN E ==> t.fEG (f2 e) = mm_fn ty e /\
         g.sourceG (f2 e) = f1 (mm_fn sG e) /\ g.targetG (f2 e) = f1 (mm_fn tG e)) /\
    (!e. e IN NA ==> t.fENA (f3 e) = mm_fn ty e /\
         g.sourceNA (f3 e) = f1 (mm_fn sNA e) /\ g.targetNA (f3 e) = mm_fn tNA e) /\
    (!e. e IN EA ==> t.fEEA (f4 e) = mm_fn ty e /\
         g.sourceEA (f4 e) = f2 (mm_fn sEA e) /\ g.targetEA (f4 e) = mm_fn tEA e)
End

(* aux for 10.20-c1: the morphism given by these maps and the identity on the data *)
Definition c1020b_m_def:
  c1020b_m (d : (mm_el,dsig_op,mm_el) alg) (VD : mm_el set) V E NA EA f1 f2 f3 f4 =
    (<| fVG := (\v. if v IN V then f1 v else ARB) ;
        fVD := (\x. if x IN VD then x else ARB) ;
        fEG := (\e. if e IN E then f2 e else ARB) ;
        fENA := (\e. if e IN NA then f3 e else ARB) ;
        fEEA := (\e. if e IN EA then f4 e else ARB) |>,
     (\s x. if x IN d.carrier s then x else ARB))
End
