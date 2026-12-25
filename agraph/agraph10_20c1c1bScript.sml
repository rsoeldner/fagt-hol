Theory agraph10_20c1c1b

Ancestors agraph10_20c1c1a agraph10_20c1c3a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_1 hlr7_18c1 catA_1b catA_1 pred_set

(* aux for 10.20-c1: the typed graph over d with the given maps, types and items *)
Definition c1020a_ob_def:
  c1020a_ob d Fa ty V E NA EA = ((mm_gr d Fa V E NA EA, d), mm_ty d ty (mm_gr d Fa V E NA EA))
End

(* aux for 10.20-c1: the inclusion of one such graph into another *)
Definition c1020a_in_def:
  c1020a_in d Fa ty (V,E,NA,EA) (V',E',NA',EA') =
    (c1020a_ob d Fa ty V E NA EA, (mm_inc d (mm_gr d Fa V E NA EA), c1020a_ob d Fa ty V' E' NA' EA'))
End

(* aux for 10.20-c1: the inclusions compose *)
Theorem fagt_10_20_c1_aux_c1_incomp:
  !d Fa ty V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2.
    V SUBSET V1 /\ E SUBSET E1 /\ NA SUBSET NA1 /\ EA SUBSET EA1 ==>
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020a_ob d Fa ty V E NA EA)
      (c1020a_ob d Fa ty V1 E1 NA1 EA1) (c1020a_ob d Fa ty V2 E2 NA2 EA2)
      (c1020a_in d Fa ty (V1,E1,NA1,EA1) (V2,E2,NA2,EA2))
      (c1020a_in d Fa ty (V,E,NA,EA) (V1,E1,NA1,EA1)) =
    c1020a_in d Fa ty (V,E,NA,EA) (V2,E2,NA2,EA2)
Proof
  rpt gen_tac >> PairCases_on `Fa` >> strip_tac >>
  simp[fagt_10_20_c1_aux_xcomp, c1020a_in_def, c1020a_ob_def, fagt_8_6_def, mm_inc_def,
       egmor_comp_def, egmor_id_def, fagt_9_15_c1_aux_gr, egmor_component_equality, FUN_EQ_THM] >>
  rw[] >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.20-c1: the inclusions are morphisms *)
Theorem fagt_10_20_c1_aux_c1_inhom:
  !d Fa ty V E NA EA V1 E1 NA1 EA1.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    mm_ok d Fa ty V E NA EA /\ mm_ok d Fa ty V1 E1 NA1 EA1 /\
    V SUBSET V1 /\ E SUBSET E1 /\ NA SUBSET NA1 /\ EA SUBSET EA1 ==>
    c1020a_in d Fa ty (V,E,NA,EA) (V1,E1,NA1,EA1) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1020a_ob d Fa ty V E NA EA) (c1020a_ob d Fa ty V1 E1 NA1 EA1)
Proof
  rpt strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  drule_all (cj 1 (SIMP_RULE bool_ss [FORALL_AND_THM, IMP_CONJ_THM] fagt_9_6_u1_aux_incl)) >>
  strip_tac >>
  simp[c1020a_in_def, c1020a_ob_def, fagt_4_11_c8_aux_hom] >> fs[fagt_8_10_typed_def]
QED

(* aux for 10.20-c1: a direct transformation on graphs over d by a production made of mm_gr graphs, with inclusions as legs *)
Theorem fagt_10_20_c1_aux_c1_cstep:
  !d Fp typ Fa tya f dv VK EK NK AK VL EGL NL AL VR ER NR AR VD ED ND AD VG EG NG AG VH EH NH AH.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    mm_ok mm_T Fp typ VK EK NK AK /\ mm_ok mm_T Fp typ VL EGL NL AL /\ mm_ok mm_T Fp typ VR ER NR AR /\
    mm_ok d Fa tya VD ED ND AD /\ mm_ok d Fa tya VG EG NG AG /\ mm_ok d Fa tya VH EH NH AH /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    c1016k_cm Fp typ Fa tya f dv VL EGL NL AL /\ c1016k_cm Fp typ Fa tya f dv VR ER NR AR /\
    c1016k_pc f VK VL VD VG /\ c1016k_pc f EK EGL ED EG /\
    c1016k_pc f NK NL ND NG /\ c1016k_pc f AK AL AD AG /\
    c1016k_pc f VK VR VD VH /\ c1016k_pc f EK ER ED EH /\
    c1016k_pc f NK NR ND NH /\ c1016k_pc f AK AR AD AH ==>
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T Fp VL EGL NL AL, mm_ty mm_T typ (mm_gr mm_T Fp VL EGL NL AL))
      (mm_gr mm_T Fp VK EK NK AK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NK AK))
      (mm_gr mm_T Fp VR ER NR AR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NR AR))
      (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK))
      (c1020a_ob d Fa tya VG EG NG AG) (c1016k_mor mm_T (mm_gr mm_T Fp VL EGL NL AL) f dv)
      (c1020a_ob d Fa tya VD ED ND AD)
      (((mm_gr mm_T Fp VK EK NK AK, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp VK EK NK AK)),
       (c1016k_mor mm_T (mm_gr mm_T Fp VK EK NK AK) f dv, c1020a_ob d Fa tya VD ED ND AD))
      (c1020a_in d Fa tya (VD,ED,ND,AD) (VG,EG,NG,AG))
      (c1020a_ob d Fa tya VH EH NH AH) (c1016k_mor mm_T (mm_gr mm_T Fp VR ER NR AR) f dv)
      (c1020a_in d Fa tya (VD,ED,ND,AD) (VH,EH,NH,AH))
Proof
  rpt strip_tac >>
  `is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T Fp VL EGL NL AL, mm_ty mm_T typ (mm_gr mm_T Fp VL EGL NL AL))
      (mm_gr mm_T Fp VK EK NK AK, mm_ty mm_T typ (mm_gr mm_T Fp VK EK NK AK))
      (mm_gr mm_T Fp VR ER NR AR, mm_ty mm_T typ (mm_gr mm_T Fp VR ER NR AR))
      (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK)) (mm_inc mm_T (mm_gr mm_T Fp VK EK NK AK))` by
    (imp_res_tac fagt_10_16_c2_aux_W_pc >> irule fagt_9_6_u1_aux_prod >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  strip_assume_tac fagt_9_6_u1_aux_alg >> assume_tac (cj 1 fagt_9_6_u1_aux_disj) >>
  asm_rewrite_tac[fagt_9_2_def, c1020a_ob_def, c1020a_in_def] >>
  qspecl_then [`mm_T`,`d`,`Fp`,`typ`,`Fa`,`tya`,`f`,`dv`,`VK`,`EK`,`NK`,`AK`,`VL`,`EGL`,`NL`,`AL`,
               `VD`,`ED`,`ND`,`AD`,`VG`,`EG`,`NG`,`AG`] mp_tac fagt_10_20_c1_aux_c3_po >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`mm_T`,`d`,`Fp`,`typ`,`Fa`,`tya`,`f`,`dv`,`VK`,`EK`,`NK`,`AK`,`VR`,`ER`,`NR`,`AR`,
               `VD`,`ED`,`ND`,`AD`,`VH`,`EH`,`NH`,`AH`] mp_tac fagt_10_20_c1_aux_c3_po >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  asm_rewrite_tac[] >> asm_simp_tac bool_ss [fagt_4_11_c8_aux_hom] >>
  asm_simp_tac (srw_ss()) []
QED

(* aux for 10.20-c1: the span with one leg z = z and middle maps through D *)
Theorem fagt_10_20_c1_aux_c1_span:
  !C D E3 E4 E5 P1 P2 X1 X N N3 z f3 g3 f4 g4 f5 g5 d3 d4 e3 e4 e5 g1 g2.
    is_category C /\ is_pullback C (N3,E4,E3,X1) (g3,f4) (d4,d3) /\
    N IN C.obj /\ D IN C.obj /\ E5 IN C.obj /\ P1 IN C.obj /\ P2 IN C.obj /\ X IN C.obj /\
    z IN C.hom N D /\ f3 IN C.hom E3 P1 /\ g4 IN C.hom E4 X /\ f5 IN C.hom E5 P2 /\ g5 IN C.hom E5 X /\
    e3 IN C.hom D E3 /\ e4 IN C.hom D E4 /\ e5 IN C.hom D E5 /\
    C.comp D E3 P1 f3 e3 = g1 /\ C.comp D E5 P2 f5 e5 = g2 /\
    C.comp D E3 X1 g3 e3 = C.comp D E4 X1 f4 e4 /\
    C.comp D E4 X g4 e4 = C.comp D E5 X g5 e5 ==>
    ?z3 z4. z3 IN C.hom N N3 /\ z4 IN C.hom N E5 /\
      C.comp N D P1 g1 z = C.comp N N3 P1 (C.comp N3 E3 P1 f3 d3) z3 /\
      C.comp N D P2 g2 z = C.comp N E5 P2 f5 z4 /\
      C.comp N N3 X (C.comp N3 E4 X g4 d4) z3 = C.comp N E5 X g5 z4
Proof
  rpt strip_tac >> fs[fagt_A_22_def] >>
  `?u. u IN C.hom D N3 /\ C.comp D N3 E4 d4 u = e4 /\ C.comp D N3 E3 d3 u = e3` by metis_tac[] >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  qexistsl_tac [`C.comp N D N3 u z`,`C.comp N D E5 e5 z`] >>
  `C.comp N N3 E3 d3 (C.comp N D N3 u z) = C.comp N D E3 e3 z` by metis_tac[] >>
  `C.comp N N3 E4 d4 (C.comp N D N3 u z) = C.comp N D E4 e4 z` by metis_tac[] >>
  `C.comp N D N3 u z IN C.hom N N3 /\ C.comp N D E5 e5 z IN C.hom N E5` by metis_tac[] >>
  asm_rewrite_tac[] >> rpt conj_tac >> metis_tac[]
QED

(* aux for 10.20-c1: the join with one context D for both steps from Q', when D maps into all later contexts *)
Theorem fagt_10_20_c1_aux_c1_fin:
  !A1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 A2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
   A3 GL3 tL3 GK3 tK3 GR3 tR3 l3 r3 A4 GL4 tL4 GK4 tK4 GR4 tR4 l4 r4
   A5 GL5 tL5 GK5 tK5 GR5 tR5 l5 r5
   Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2
   Q' i D f a1 k1' P1' n1' g1' a2 k2' P2' n2' g2'
   m3 E3 k3 f3 X1 n3 g3 m4 E4 k4 f4 X n4 g4 m5 E5 k5 f5 n5 g5 e3 e4 e5.
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q o2 D2 k2 f2 P2 n2 g2 /\
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) Q' Q i /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL1,A1),tL1) Q' Q i (((GL1,A1),tL1),(a1,Q')) = (((GL1,A1),tL1),(o1,Q)) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((GL2,A2),tL2) Q' Q i (((GL2,A2),tL2),(a2,Q')) = (((GL2,A2),tL2),(o2,Q)) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 Q' a1 D k1' f P1' n1' g1' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 Q' a2 D k2' f P2' n2' g2' /\
    attr_dpo_step mm_sig mm_SD I mm_TG A3 (GL3,tL3) (GK3,tK3) (GR3,tR3) l3 r3 P1' m3 E3 k3 f3 X1 n3 g3 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A4 (GL4,tL4) (GK4,tK4) (GR4,tR4) l4 r4 X1 m4 E4 k4 f4 X n4 g4 /\
    attr_dpo_step mm_sig mm_SD I mm_TG A5 (GL5,tL5) (GK5,tK5) (GR5,tR5) l5 r5 P2' m5 E5 k5 f5 X n5 g5 /\
    e3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E3 /\
    e4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E4 /\
    e5 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom D E5 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E3 P1' f3 e3 = g1' /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E5 P2' f5 e5 = g2' /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E3 X1 g3 e3 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E4 X1 f4 e4 /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E4 X g4 e4 = (AGraphs_ATG mm_sig mm_SD I mm_TG).comp D E5 X g5 e5 ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
      [(A3,(GL3,tL3),(GK3,tK3),(GR3,tR3),l3,r3); (A4,(GL4,tL4),(GK4,tK4),(GR4,tR4),l4,r4)]
      [(A5,(GL5,tL5),(GK5,tK5),(GR5,tR5),l5,r5)]
Proof
  rpt gen_tac >> strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `?N z1 z2.
      is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N,D,D,Q') (f,f) (z1,z2) /\
      z1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N D /\
      z2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom N D /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D Q' f z1 =
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp N D Q' f z2` by
    (irule fagt_10_20_c1_aux_ctxpb >> metis_tac[]) >>
  qpat_assum `attr_dpo_step _ _ _ _ A3 _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A4 _ _ _ _ _ X1 _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A5 _ _ _ _ _ P2' _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  qpat_assum `attr_dpo_step _ _ _ _ A1 _ _ _ _ _ Q' _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_legs) >>
  `?N3 d3 d4. is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (N3,E4,E3,X1) (g3,f4) (d4,d3)` by
    (qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`] mp_tac fagt_4_11_c9 >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`E4`,`E3`,`X1`,`g3`,`f4`] mp_tac o cj 2) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `N IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[fagt_A_22_def] >>
  `z1 = z2` by
    (`mono (AGraphs_ATG mm_sig mm_SD I mm_TG) D Q' f` by
       (qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`] mp_tac fagt_4_11_c8 >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (irule o cj 1) >> asm_rewrite_tac[]) >>
     fs[fagt_A_12_def] >> metis_tac[]) >>
  qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`D`,`E3`,`E4`,`E5`,`P1'`,`P2'`,`X1`,`X`,`N`,`N3`,`z1`,
               `f3`,`g3`,`f4`,`g4`,`f5`,`g5`,`d3`,`d4`,`e3`,`e4`,`e5`,`g1'`,`g2'`] mp_tac fagt_10_20_c1_aux_c1_span >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspecl_then [`A1`, `GL1`, `tL1`, `GK1`, `tK1`, `GR1`, `tR1`, `l1`, `r1`, `A2`, `GL2`, `tL2`,
               `GK2`, `tK2`, `GR2`, `tR2`, `l2`, `r2`, `A3`, `GL3`, `tL3`, `GK3`, `tK3`, `GR3`,
               `tR3`, `l3`, `r3`, `A4`, `GL4`, `tL4`, `GK4`, `tK4`, `GR4`, `tR4`, `l4`, `r4`, `A5`,
               `GL5`, `tL5`, `GK5`, `tK5`, `GR5`, `tR5`, `l5`, `r5`, `Q`, `o1`, `D1`, `k1`, `f1`,
               `P1`, `n1`, `g1`, `o2`, `D2`, `k2`, `f2`, `P2`, `n2`, `g2`, `Q'`, `i`, `a1`, `D`,
               `k1'`, `f`, `P1'`, `n1'`, `g1'`, `a2`, `D`, `k2'`, `f`, `P2'`, `n2'`, `g2'`, `m3`,
               `E3`, `k3`, `f3`, `X1`, `n3`, `g3`, `m4`, `E4`, `k4`, `f4`, `X`, `n4`, `g4`, `m5`,
               `E5`, `k5`, `f5`, `n5`, `g5`, `N3`, `d3`, `d4`, `N`, `z1`, `z2`, `z3`, `z4`]
    mp_tac fagt_10_20_c1_aux_c1_join >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gvs[]) >>
  disch_then ACCEPT_TAC
QED
