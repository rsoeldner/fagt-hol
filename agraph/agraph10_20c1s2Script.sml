Theory agraph10_20c1s2

Ancestors agraph10_20c1s algB_11on graph2_2 agraph10_20c1a agraph10_16c2b agraph10_16c2a agraph10_16c3a agraph9_15c1 agraph9_2 agraph9_1 agraph9_6u1 agraph9_6u1a agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 algB_8 algB_7 catA_1b catA_1 alist list pred_set pair

(* aux for 10.20-c1: the operations empty, a and ladd of D on the values used *)
Theorem fagt_10_20_c1_aux_s_opD:
  mm_D.opfn DS_empty [] = MM_val (V_string []) /\
  mm_D.opfn DS_a [] = MM_val (V_char 26) /\
  mm_D.opfn DS_ladd [MM_val (V_char 26); MM_val (V_string [])] = MM_val (V_string [26])
Proof
  simp[mm_D_def] >> rpt conj_tac
  >- (qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_empty`,`[]`,`DS_string`,`[]`] mp_tac
        (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
      simp[mm_unval_def, dsig_def] >> disch_then kall_tac >>
      simp[fagt_8_5_c2_def] >> rw[dsig_opfn_def] >>
      `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
      qexists_tac `DS_string` >> simp[dsig_def])
  >- (qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_a`,`[]`,`DS_char`,`[]`] mp_tac
        (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
      simp[mm_unval_def, dsig_def] >> disch_then kall_tac >>
      simp[fagt_8_5_c2_def] >> rw[dsig_opfn_def] >>
      `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
      qexists_tac `DS_char` >> simp[dsig_def])
  >> qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_ladd`,`[DS_char;DS_string]`,`DS_string`,
       `[V_char 26;V_string []]`] mp_tac (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
  impl_tac
  >- (simp[mm_unval_def, dsig_def] >> Cases >> simp[fagt_8_5_c2_def, dsig_carrier_def] >>
      Cases_on `n` >> simp[dsig_carrier_def]) >>
  simp[] >> disch_then kall_tac >>
  simp[fagt_8_5_c2_def] >> rw[dsig_opfn_def] >>
  `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
  qexistsl_tac [`[DS_char;DS_string]`,`DS_string`] >> simp[dsig_def] >>
  Cases >> simp[dsig_carrier_def] >> Cases_on `n` >> simp[dsig_carrier_def]
QED

(* aux for 10.20-c1: an endomorphism of D fixes 3, the empty string and the string a *)
Theorem fagt_10_20_c1_aux_s_rigid:
  !h. is_hom mm_sig mm_D mm_D h ==>
      h (MM_sort DS_nat) (MM_val (V_nat 3)) = MM_val (V_nat 3) /\
      h (MM_sort DS_string) (MM_val (V_string [])) = MM_val (V_string []) /\
      h (MM_sort DS_string) (MM_val (V_string [26])) = MM_val (V_string [26])
Proof
  gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  rpt (qpat_x_assum `is_alg _ _` kall_tac) >>
  `DS_zero IN mm_sig.ops ([],MM_sort DS_nat) /\ DS_succ IN mm_sig.ops ([MM_sort DS_nat],MM_sort DS_nat) /\
   DS_empty IN mm_sig.ops ([],MM_sort DS_string) /\ DS_a IN mm_sig.ops ([],MM_sort DS_char) /\
   DS_ladd IN mm_sig.ops ([MM_sort DS_char; MM_sort DS_string],MM_sort DS_string)` by
    (rpt conj_tac
     >- (qspecl_then [`[]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >- (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >- (qspecl_then [`[]`,`DS_string`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >- (qspecl_then [`[]`,`DS_char`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >> qspecl_then [`[DS_char;DS_string]`,`DS_string`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def]) >>
  `!a. MM_val (V_nat a) IN mm_D.carrier (MM_sort DS_nat)` by metis_tac[fagt_10_16_c2_aux_b_carD] >>
  `MM_val (V_char 26) IN mm_D.carrier (MM_sort DS_char) /\
   MM_val (V_string []) IN mm_D.carrier (MM_sort DS_string)` by
    simp[fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def] >>
  `h (MM_sort DS_nat) (MM_val (V_nat 0)) = MM_val (V_nat 0)` by
    (first_x_assum (qspecl_then [`[]`,`MM_sort DS_nat`,`DS_zero`,`[]`] mp_tac) >>
     simp[fagt_10_16_c2_aux_b_opD]) >>
  `!a. h (MM_sort DS_nat) (MM_val (V_nat a)) = MM_val (V_nat a) ==>
       h (MM_sort DS_nat) (MM_val (V_nat (a + 1))) = MM_val (V_nat (a + 1))` by
    (rpt strip_tac >>
     first_x_assum (qspecl_then [`[MM_sort DS_nat]`,`MM_sort DS_nat`,`DS_succ`,`[MM_val (V_nat a)]`] mp_tac) >>
     simp[fagt_10_16_c2_aux_b_opD]) >>
  `h (MM_sort DS_string) (MM_val (V_string [])) = MM_val (V_string [])` by
    (first_x_assum (qspecl_then [`[]`,`MM_sort DS_string`,`DS_empty`,`[]`] mp_tac) >>
     simp[fagt_10_20_c1_aux_s_opD]) >>
  `h (MM_sort DS_char) (MM_val (V_char 26)) = MM_val (V_char 26)` by
    (first_x_assum (qspecl_then [`[]`,`MM_sort DS_char`,`DS_a`,`[]`] mp_tac) >>
     simp[fagt_10_20_c1_aux_s_opD]) >>
  rpt conj_tac
  >- (`h (MM_sort DS_nat) (MM_val (V_nat (0 + 1))) = MM_val (V_nat (0 + 1))` by metis_tac[] >>
      `h (MM_sort DS_nat) (MM_val (V_nat (0 + 1 + 1))) = MM_val (V_nat (0 + 1 + 1))` by metis_tac[] >>
      `h (MM_sort DS_nat) (MM_val (V_nat (0 + 1 + 1 + 1))) = MM_val (V_nat (0 + 1 + 1 + 1))` by metis_tac[] >>
      fs[])
  >- first_assum ACCEPT_TAC >>
  first_x_assum (qspecl_then [`[MM_sort DS_char;MM_sort DS_string]`,`MM_sort DS_string`,`DS_ladd`,
     `[MM_val (V_char 26); MM_val (V_string [])]`] mp_tac) >>
  impl_tac >- (simp[] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
  simp[fagt_10_20_c1_aux_s_opD]
QED

(* aux for 10.20-c1: the values of pname are of sort string *)
Theorem fagt_10_20_c1_aux_s_str:
  !Q0 Q1 tQ.
    is_attr_graph mm_sig mm_SD Q0 Q1 /\ is_egmor Q0 mm_TG (FST tQ) /\
    is_hom mm_sig Q1 (final_alg_on I mm_sig) (SND tQ) /\
    (!s x. s IN mm_SD /\ x IN Q1.carrier s ==> (FST tQ).fVD x = SND tQ s x) ==>
    !a. a IN Q0.ENA /\ (FST tQ).fENA a = MM_ena T_pname ==>
        Q0.targetNA a IN Q1.carrier (MM_sort DS_string)
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN Q0.VD /\ (FST tQ).fVD x = MM_sort DS_string ==> x IN Q1.carrier (MM_sort DS_string)` by
    (rpt strip_tac >>
     `?s. s IN mm_SD /\ x IN Q1.carrier s` by
       (qpat_x_assum `is_attr_graph _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
        qpat_x_assum `x IN _` mp_tac >> asm_rewrite_tac[] >> simp[PULL_EXISTS] >> metis_tac[]) >>
     `s IN mm_sig.sorts` by metis_tac[fagt_9_6_u1_aux_tg, SUBSET_DEF] >>
     `SND tQ s x IN (final_alg_on I mm_sig).carrier s` by metis_tac[fagt_B_8_def] >>
     `SND tQ s x = s` by (pop_assum mp_tac >> simp[final_alg_on_carrier]) >> metis_tac[]) >>
  `wf_egraph Q0` by fs[fagt_8_4_def] >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `mm_TG.targetNA (MM_ena T_pname) = MM_sort DS_string` by simp[mm_TG_def, ex89_TG_def] >>
  metis_tac[]
QED

(* aux for 10.20-c1: a typed morphism that keeps strings keeps the values of pname *)
Theorem fagt_10_20_c1_aux_s_pn:
  !Q0 Q1 tQ G0 G1 tG f qv gv.
    (((Q0,Q1),tQ),(f,((G0,G1),tG))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((Q0,Q1),tQ) ((G0,G1),tG) /\
    (!x. x IN Q1.carrier (MM_sort DS_string) ==> gv (SND f (MM_sort DS_string) x) = qv x) ==>
    !a. a IN Q0.ENA /\ (FST tQ).fENA a = MM_ena T_pname ==>
        gv (G0.targetNA ((FST f).fENA a)) = qv (Q0.targetNA a)
Proof
  rpt gen_tac >> strip_tac >> drule fagt_10_16_c2_aux_b_mor >> strip_tac >> fs[] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`Q0`,`Q1`,`tQ`] mp_tac fagt_10_20_c1_aux_s_str >> impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  `MM_sort DS_string IN mm_SD` by simp[mm_SD_def, dsig_SD_def] >>
  qpat_x_assum `is_egmor Q0 G0 _` (strip_assume_tac o GSYM o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  metis_tac[]
QED

(* aux for 10.20-c1: the value of x of sort s under h as a number *)
Definition c1020s_nv_def:
  c1020s_nv (h : mm_el -> mm_el -> mm_el) x = c1016b_num (h (MM_sort DS_nat) x)
End

(* aux for 10.20-c1: a step by addParameter seen on the E-graphs, with the values under any evaluation of H in D *)
Theorem fagt_10_20_c1_aux_s_step:
  !G0 G1 tG H0 H1 tH m D k f n g hH.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (mm_addParameter_L,mm_addParameter_tL)
      (mm_addParameter_K,mm_addParameter_tK) (mm_addParameter_R,mm_addParameter_tR)
      mm_addParameter_k mm_addParameter_k ((G0,G1),tG) m D k f ((H0,H1),tH) n g /\
    is_hom mm_sig H1 mm_D hH ==>
    ?hG hT hD D0 dt k0 f0 g0.
      is_hom mm_sig G1 mm_D hG /\ is_hom mm_sig mm_T mm_D hT /\
      (!s x. x IN mm_T.carrier s ==> hT s x = hG s (SND m s x)) /\
      c1016b_st mm_addParameter_L (FST mm_addParameter_tL) (c1020s_nv hT) mm_addParameter_K
        D0 dt (c1020s_nv hD) G0 (FST tG) (c1020s_nv hG) (FST m) k0 f0 /\
      c1016b_st mm_addParameter_R (FST mm_addParameter_tR) (c1020s_nv hT) mm_addParameter_K
        D0 dt (c1020s_nv hD) H0 (FST tH) (c1020s_nv hH) (FST n) k0 g0 /\
      (!a. a IN D0.ENA /\ dt.fENA a = MM_ena T_pname ==>
           hG (MM_sort DS_string) (G0.targetNA (f0.fENA a)) =
           hH (MM_sort DS_string) (H0.targetNA (g0.fENA a))) /\
      hH (MM_sort DS_string) (H0.targetNA ((FST n).fENA (MM_it 8))) = hT (MM_sort DS_string) mm_vp
Proof
  rpt gen_tac >> REWRITE_TAC[fagt_9_2_def, fagt_9_1_def] >> strip_tac >>
  `mm_addParameter IN mm_P` by simp[mm_P_def] >>
  pop_assum (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_prods o REWRITE_RULE [mm_addParameter_def]) >>
  `?D0 D1 tD. D = ((D0,D1),tD)` by metis_tac[pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `k IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_K,mm_T),mm_addParameter_tK) ((D0,D1),tD) /\
   f IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((D0,D1),tD) ((G0,G1),tG)` by
    metis_tac[fagt_2_16_def] >>
  `g IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((D0,D1),tD) ((H0,H1),tH) /\
   (((mm_addParameter_R,mm_T),mm_addParameter_tR),(n,((H0,H1),tH))) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_R,mm_T),mm_addParameter_tR) ((H0,H1),tH)` by
    metis_tac[fagt_2_16_def] >>
  `?k0 f0 g0. k = (((mm_addParameter_K,mm_T),mm_addParameter_tK),(k0,((D0,D1),tD))) /\
     f = (((D0,D1),tD),(f0,((G0,G1),tG))) /\
     g = (((D0,D1),tD),(g0,((H0,H1),tH)))` by metis_tac[fagt_10_16_c2_aux_b_mor] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `is_hom mm_sig mm_T G1 (SND m)` by
    (qpat_x_assum `(((mm_addParameter_L,mm_T),mm_addParameter_tL),_) IN _`
       (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_mor) >> gvs[]) >>
  `is_hom mm_sig mm_T D1 (SND k0)` by
    (qpat_x_assum `(((mm_addParameter_K,mm_T),mm_addParameter_tK),_) IN _`
       (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_mor) >> gvs[]) >>
  `is_M_attr_mor mm_sig mm_SD (D0,D1) (G0,G1) f0 /\
   (!s x. x IN mm_T.carrier s ==>
      SND f0 s (SND k0 s x) = SND m s (SND mm_addParameter_k s x))` by
    metis_tac[fagt_10_16_c2_aux_b_po] >>
  `is_M_attr_mor mm_sig mm_SD (D0,D1) (H0,H1) g0 /\
   (!s x. x IN mm_T.carrier s ==>
      SND g0 s (SND k0 s x) = SND n s (SND mm_addParameter_k s x))` by
    metis_tac[fagt_10_16_c2_aux_b_po] >>
  `is_hom mm_sig D1 G1 (SND f0) /\ !s. BIJ (SND f0 s) (D1.carrier s) (G1.carrier s)` by
    metis_tac[fagt_10_16_c2_aux_b_Mbij] >>
  `is_hom mm_sig D1 H1 (SND g0)` by metis_tac[fagt_10_16_c2_aux_b_Mbij] >>
  `?fi. is_hom mm_sig G1 D1 fi /\ !s x. x IN D1.carrier s ==> fi s (SND f0 s x) = x` by
    metis_tac[fagt_8_11_c4] >>
  `?hD. is_hom mm_sig D1 mm_D hD /\ !s x. x IN D1.carrier s ==> hD s x = hH s (SND g0 s x)` by
    (qexists_tac `\s x. if x IN D1.carrier s then hH s (SND g0 s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `?hG. is_hom mm_sig G1 mm_D hG /\ !s x. x IN G1.carrier s ==> hG s x = hD s (fi s x)` by
    (qexists_tac `\s x. if x IN G1.carrier s then hD s (fi s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `?hT. is_hom mm_sig mm_T mm_D hT /\ !s x. x IN mm_T.carrier s ==> hT s x = hG s (SND m s x)` by
    (qexists_tac `\s x. if x IN mm_T.carrier s then hG s (SND m s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `!s x. x IN D1.carrier s ==> SND f0 s x IN G1.carrier s` by metis_tac[fagt_B_8_def] >>
  `!s x. x IN mm_T.carrier s ==> SND k0 s x IN D1.carrier s` by metis_tac[fagt_B_8_def] >>
  `!s x. x IN mm_T.carrier s ==> SND mm_addParameter_k s x = x` by simp[mm_addParameter_k_def, mm_inc_def] >>
  `!s x. x IN D1.carrier s ==> hG s (SND f0 s x) = hD s x` by metis_tac[] >>
  `!s x. x IN mm_T.carrier s ==> hH s (SND n s x) = hT s x` by metis_tac[] >>
  qexistsl_tac [`hG`,`hT`,`hD`,`D0`,`FST tD`,`FST k0`,`FST f0`,`FST g0`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule fagt_10_16_c2_aux_b_half >> REWRITE_TAC[c1020s_nv_def] >> metis_tac[])
  >- (irule fagt_10_16_c2_aux_b_half >> REWRITE_TAC[c1020s_nv_def] >> metis_tac[])
  >- (rpt strip_tac >>
      `hG (MM_sort DS_string) (G0.targetNA ((FST f0).fENA a)) = hD (MM_sort DS_string) (D0.targetNA a)` by
        (irule fagt_10_20_c1_aux_s_pn >> metis_tac[]) >>
      `hH (MM_sort DS_string) (H0.targetNA ((FST g0).fENA a)) = hD (MM_sort DS_string) (D0.targetNA a)` by
        (irule fagt_10_20_c1_aux_s_pn >> metis_tac[]) >>
      asm_rewrite_tac[]) >>
  `mm_addParameter_R.targetNA (MM_it 8) = mm_vp /\ MM_it 8 IN mm_addParameter_R.ENA /\
   (FST mm_addParameter_tR).fENA (MM_it 8) = MM_ena T_pname` by
    simp[mm_addParameter_R_def, mm_addParameter_tR_def, mm_addParameter_F_def, mm_addParameter_typ_def,
         mm_gr_def, mm_ty_def, mm_fn_def] >>
  `hH (MM_sort DS_string) (H0.targetNA ((FST n).fENA (MM_it 8))) =
   hT (MM_sort DS_string) (mm_addParameter_R.targetNA (MM_it 8))` by
    (irule fagt_10_20_c1_aux_s_pn >> metis_tac[]) >>
  metis_tac[]
QED
