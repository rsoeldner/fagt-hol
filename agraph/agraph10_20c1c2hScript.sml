Theory agraph10_20c1c2h

Ancestors agraph10_20c1c2f agraph10_20c1c2e agraph10_20c1c2d agraph10_20c1c2c agraph10_20c1c2a agraph10_20c1c1b agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_6 algB_8 catA_1 pred_set

(* aux for 10.20-c1: case (2) is joined once the overlap is isomorphic to the join graph and the matches agree *)
Theorem fagt_10_20_c1_aux_c2_con:
  !d c n N M p k p' k' dv1 dv2 h Q o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2.
    c1020b_vals d c n N M p k p' k' /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv1 x else ARB) /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv2 x else ARB) /\
    dv1 mm_vn = N /\ dv1 mm_n1 = M /\ dv1 mm_vp = p' /\ dv1 mm_vk = k' /\
    dv2 mm_vn = n /\ dv2 mm_n1 = N /\ dv2 mm_vp = p /\ dv2 mm_vk = k /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k Q o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_checkNewParameter_L,mm_checkNewParameter_tL) (mm_checkNewParameter_K,mm_checkNewParameter_tK) (mm_checkNewParameter_R,mm_checkNewParameter_tR) mm_checkNewParameter_k mm_checkNewParameter_k Q o2 D2 k2 f2 P2 n2 g2 /\
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}) Q ((c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}),(h,Q)) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_L,mm_T),mm_addParameter_tL) (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}) Q ((c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}),(h,Q))
      (((mm_addParameter_L,mm_T),mm_addParameter_tL),((c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c); (MM_it 3,MM_it 21); (MM_it 4,MM_it 13); (MM_it 5,MM_it 22); (MM_it 6,MM_it 23); (MM_it 7,MM_it 24); (MM_it 8,MM_it 25); (MM_it 9,MM_it 26); (MM_it 10,MM_it 27)]) dv1),(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}))) =
      (((mm_addParameter_L,mm_T),mm_addParameter_tL),(o1,Q)) /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL) (c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}) Q ((c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}),(h,Q))
      (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),((c1016k_mor mm_T mm_checkNewParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 3); (MM_it 4,MM_it 4); (MM_it 5,MM_it 5); (MM_it 6,MM_it 6); (MM_it 7,MM_it 7); (MM_it 8,MM_it 8); (MM_it 9,MM_it 9); (MM_it 10,MM_it 10); (MM_it 11,MM_it 11); (MM_it 12,MM_it 12); (MM_it 13,MM_it 13); (MM_it 14,MM_it 14); (MM_it 15,MM_it 15)]) dv2),(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}))) =
      (((mm_checkNewParameter_L,mm_T),mm_checkNewParameter_tL),(o2,Q)) ==>
    c1020_sj Q (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
      [mm_exchangeParameter; mm_checkNewParameter] [mm_addParameter]
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg mm_sig d /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
   n IN d.carrier (MM_sort DS_nat) /\ N IN d.carrier (MM_sort DS_nat) /\ M IN d.carrier (MM_sort DS_nat) /\
   p IN d.carrier (MM_sort DS_string) /\ p' IN d.carrier (MM_sort DS_string) /\
   k IN d.carrier (MM_sort DS_pDK) /\ k' IN d.carrier (MM_sort DS_pDK)` by
    (qpat_assum `c1020b_vals _ _ _ _ _ _ _ _ _` mp_tac >> rewrite_tac[c1020b_vals_def] >>
     rpt strip_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qspecl_then [`d`,`dv1`,`n`,`N`,`M`,`p`,`k`] mp_tac fagt_10_20_c1_aux_c2_asg >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `dv3` strip_assume_tac) >>
  qspecl_then [`d`,`dv1`,`N`,`N`,`M`,`p`,`k`] mp_tac fagt_10_20_c1_aux_c2_asg >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `dv4` strip_assume_tac) >>
  qspecl_then [`d`,`dv2`,`n`,`N`,`M`,`p'`,`k'`] mp_tac fagt_10_20_c1_aux_c2_asg >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `dv5` strip_assume_tac) >>
  `dv4 mm_n1 = M` by
    (qspecl_then [`d`,`dv4`,`dv1`] mp_tac fagt_10_20_c1_aux_c2_n1 >> asm_rewrite_tac[]) >>
  `dv5 mm_n1 = N` by
    (qspecl_then [`d`,`dv5`,`dv2`] mp_tac fagt_10_20_c1_aux_c2_n1 >> asm_rewrite_tac[]) >>
  qspecl_then [`d`,`c`,`n`,`N`,`M`,`p`,`k`,`p'`,`k'`,`dv1`] mp_tac fagt_10_20_c1_aux_c2_s1 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ka`,`na`] assume_tac) >>
  qspecl_then [`d`,`c`,`n`,`N`,`M`,`p`,`k`,`p'`,`k'`,`dv2`] mp_tac fagt_10_20_c1_aux_c2_s2 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`kb`,`nb`] assume_tac) >>
  qspecl_then [`d`,`c`,`n`,`N`,`M`,`p`,`k`,`p'`,`k'`,`dv3`] mp_tac fagt_10_20_c1_aux_c2_s3 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`kc`,`nc`] assume_tac) >>
  qspecl_then [`d`,`c`,`n`,`N`,`M`,`p`,`k`,`p'`,`k'`,`dv4`] mp_tac fagt_10_20_c1_aux_c2_s4 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`kd`,`nd`] assume_tac) >>
  qspecl_then [`d`,`c`,`n`,`N`,`M`,`p`,`k`,`p'`,`k'`,`dv5`] mp_tac fagt_10_20_c1_aux_c2_s5 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ke`,`ne`] assume_tac) >>
  rewrite_tac[mm_exchangeParameter_def, mm_addParameter_def, mm_checkNewParameter_def] >>
  drule fagt_10_20_c1_aux_c2_okD1 >> drule fagt_10_20_c1_aux_c2_okD2 >>
  drule fagt_10_20_c1_aux_c2_okE3 >> drule fagt_10_20_c1_aux_c2_okE4 >> rpt strip_tac >>
  qspecl_then
    [`mm_T`,
     `mm_addParameter_L`,
     `mm_addParameter_tL`,
     `mm_addParameter_K`,
     `mm_addParameter_tK`,
     `mm_addParameter_R`,
     `mm_addParameter_tR`,
     `mm_addParameter_k`,
     `mm_addParameter_k`,
     `mm_T`,
     `mm_checkNewParameter_L`,
     `mm_checkNewParameter_tL`,
     `mm_checkNewParameter_K`,
     `mm_checkNewParameter_tK`,
     `mm_checkNewParameter_R`,
     `mm_checkNewParameter_tR`,
     `mm_checkNewParameter_k`,
     `mm_checkNewParameter_k`,
     `mm_T`,
     `mm_exchangeParameter_L`,
     `mm_exchangeParameter_tL`,
     `mm_exchangeParameter_K`,
     `mm_exchangeParameter_tK`,
     `mm_exchangeParameter_R`,
     `mm_exchangeParameter_tR`,
     `mm_exchangeParameter_k`,
     `mm_exchangeParameter_k`,
     `mm_T`,
     `mm_checkNewParameter_L`,
     `mm_checkNewParameter_tL`,
     `mm_checkNewParameter_K`,
     `mm_checkNewParameter_tK`,
     `mm_checkNewParameter_R`,
     `mm_checkNewParameter_tR`,
     `mm_checkNewParameter_k`,
     `mm_checkNewParameter_k`,
     `mm_T`,
     `mm_addParameter_L`,
     `mm_addParameter_tL`,
     `mm_addParameter_K`,
     `mm_addParameter_tK`,
     `mm_addParameter_R`,
     `mm_addParameter_tR`,
     `mm_addParameter_k`,
     `mm_addParameter_k`,
     `Q`,
     `o1`,
     `D1`,
     `k1`,
     `f1`,
     `P1`,
     `n1`,
     `g1`,
     `o2`,
     `D2`,
     `k2`,
     `f2`,
     `P2`,
     `n2`,
     `g2`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14})`,
     `((c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}),(h,Q))`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 14})`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {})`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12},{MM_it 14})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13},{MM_it 14}))`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13},{MM_it 14}))`,
     `(c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c); (MM_it 3,MM_it 21); (MM_it 4,MM_it 13); (MM_it 5,MM_it 22); (MM_it 6,MM_it 23); (MM_it 7,MM_it 24); (MM_it 8,MM_it 25); (MM_it 9,MM_it 26); (MM_it 10,MM_it 27)]) dv1)`,
     `ka`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 14; MM_it 27})`,
     `na`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12},{MM_it 14})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 14; MM_it 27}))`,
     `(c1016k_mor mm_T mm_checkNewParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 3); (MM_it 4,MM_it 4); (MM_it 5,MM_it 5); (MM_it 6,MM_it 6); (MM_it 7,MM_it 7); (MM_it 8,MM_it 8); (MM_it 9,MM_it 9); (MM_it 10,MM_it 10); (MM_it 11,MM_it 11); (MM_it 12,MM_it 12); (MM_it 13,MM_it 13); (MM_it 14,MM_it 14); (MM_it 15,MM_it 15)]) dv2)`,
     `kb`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {})`,
     `nb`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10; MM_it 15},{}))`,
     `(c1016k_mor mm_T mm_exchangeParameter_L (mm_fn [(MM_it 1,MM_it 6); (MM_it 2,MM_it 21); (MM_it 3,MM_it 1); (MM_it 4,MM_it 7); (MM_it 5,MM_it 22); (MM_it 6,MM_it 14); (MM_it 7,MM_it 27); (MM_it 8,MM_it 28); (MM_it 9,MM_it 29)]) dv3)`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {})`,
     `kc`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 14; MM_it 27}))`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 28; MM_it 29})`,
     `nc`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 28; MM_it 29}))`,
     `(c1016k_mor mm_T mm_checkNewParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 3); (MM_it 4,MM_it 4); (MM_it 5,MM_it 5); (MM_it 6,MM_it 6); (MM_it 7,MM_it 7); (MM_it 8,MM_it 8); (MM_it 9,MM_it 9); (MM_it 10,MM_it 10); (MM_it 11,MM_it 11); (MM_it 12,MM_it 12); (MM_it 13,MM_it 24); (MM_it 14,MM_it 28); (MM_it 15,MM_it 30)]) dv4)`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26} {MM_it 29})`,
     `kd`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26},{MM_it 29})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{MM_it 28; MM_it 29}))`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30} {MM_it 29})`,
     `nd`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26},{MM_it 29})
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30},{MM_it 29}))`,
     `(c1016k_mor mm_T mm_addParameter_L (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c); (MM_it 3,MM_it 21); (MM_it 4,MM_it 15); (MM_it 5,MM_it 22); (MM_it 6,MM_it 23); (MM_it 7,MM_it 30); (MM_it 8,MM_it 25); (MM_it 9,MM_it 26); (MM_it 10,MM_it 29)]) dv5)`,
     `(c1020a_ob d (c1020b_F c n N M p k p' k') c1020b_ty
         {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {})`,
     `ke`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10; MM_it 15},{}))`,
     `ne`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30},{MM_it 29}))`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c},{MM_it 4; MM_it 5; MM_it 7; MM_it 8},{MM_it 9; MM_it 10; MM_it 11; MM_it 12},{MM_it 14}))`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26},{}))`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c; MM_it 21},{MM_it 4; MM_it 5; MM_it 22; MM_it 23},{MM_it 9; MM_it 10; MM_it 25; MM_it 26},{MM_it 29}))`,
     `(c1020a_in d (c1020b_F c n N M p k p' k') c1020b_ty
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{})
         ({MM_it 1; MM_it 2; MM_it 3; c},{MM_it 4; MM_it 5},{MM_it 9; MM_it 10},{}))`]
    mp_tac fagt_10_20_c1_aux_c2_fin >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (irule fagt_10_20_c1_aux_c1_inhom >> asm_rewrite_tac[INSERT_SUBSET, EMPTY_SUBSET, IN_INSERT] >> NO_TAC) >>
      TRY (irule fagt_10_20_c1_aux_c1_incomp >> rewrite_tac[INSERT_SUBSET, EMPTY_SUBSET, IN_INSERT] >> NO_TAC) >>
      irule EQ_TRANS >> irule_at Any fagt_10_20_c1_aux_c1_incomp >>
      irule_at Any EQ_SYM >> irule_at Any fagt_10_20_c1_aux_c1_incomp >>
      rewrite_tac[INSERT_SUBSET, EMPTY_SUBSET, IN_INSERT]) >>
  disch_then ACCEPT_TAC
QED
