Theory agraph9_28c2b

Ancestors agraph9_28c2a agraph9_28c1d agraph9_28c1c agraph9_28c1b agraph9_28c1a agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_1 agraph9_19u1 hlr5_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_1 agraph4_11c8 algB_11c1 hlr4_11c1 agraph9_28c2c algB_16 algB_15 algB_14 catA_1 alist list pred_set

(* aux for 9.28-c2: maps of R*: those of E plus parameter 6, edges 7, 8, attributes 9, 10, 11, 12 *)
Definition c928_F2_def:
  c928_F2 = ([(MM_it 7,MM_it 1); (MM_it 8,MM_it 6)], [(MM_it 7,MM_it 6); (MM_it 8,MM_it 4)],
             [(MM_it 3,MM_it 1); (MM_it 5,MM_it 4); (MM_it 9,MM_it 1); (MM_it 10,MM_it 6);
              (MM_it 11,MM_it 6)],
             [(MM_it 3,c928_n2); (MM_it 5,c928_pt1); (MM_it 9,c928_din INR mm_n1);
              (MM_it 10,c928_din INR mm_vp); (MM_it 11,c928_din INR mm_vk)],
             [(MM_it 12,MM_it 7)], [(MM_it 12,c928_din INR mm_n1)])
End

(* aux for 9.28-c2: K*: the Method node 1, no attribute edges *)
Definition c928_Ks_def:
  c928_Ks = c1043_ob c928_T c928_F c96_ty {MM_it 1} {} {} {}
End

(* aux for 9.28-c2: R*: 1:Method, 6:Parameter, 4:Class, param 7, type 8, noOfPars 9, pname 10, kind 11, order 12, cname 5 *)
Definition c928_Rs_def:
  c928_Rs = c1043_ob c928_T c928_F2 c96_ty {MM_it 1; MM_it 4; MM_it 6} {MM_it 7; MM_it 8}
              {MM_it 5; MM_it 9; MM_it 10; MM_it 11} {MM_it 12}
End

(* aux for 9.28-c2: K* -> C_1, the inclusion *)
Definition c928_kk1_def:
  c928_kk1 = c928_inc c928_F c96_ty {MM_it 1} {} {} {} {MM_it 1} {} {MM_it 3} {}
End

(* aux for 9.28-c2: K* -> C_2, the inclusion *)
Definition c928_kk2_def:
  c928_kk2 = c928_inc c928_F c96_ty {MM_it 1} {} {} {} {MM_it 1; MM_it 4} {} {MM_it 5} {}
End

(* aux for 9.28-c2: C_2 -> R*, the inclusion *)
Definition c928_rC_def:
  c928_rC = (c928_C2,
             (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1; MM_it 4} {} {MM_it 5} {})
                (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c928_Rs))
End

(* aux for 9.28-c2: R_2 -> R*, items as the comatch n_3 of Ex 9.6, data renamed by INR *)
Definition c928_q2_def:
  c928_q2 = (((mm_addParameter_R,mm_T),mm_addParameter_tR),
             (c1043_mor mm_T mm_addParameter_R
                (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                     else if e = MM_it 8 then MM_it 10 else MM_it 11)
                (\e. MM_it 12) (c928_din INR), c928_Rs))
End

(* aux for 9.28-c2: r* : K* -> R*, the inclusion *)
Definition c928_r_def:
  c928_r = (c928_Ks,
            (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1} {} {} {})
               (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c928_Rs))
End

(* aux for 9.28-c2: C_1 -> D_1 = AG_1, identity on items, evaluation on data *)
Definition c928_c1_def:
  c928_c1 = (c928_C1,
             (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1} {} {MM_it 3} {})
                (\v. v) (\e. e) (\e. e) (\e. e) c928_dm, c96_AG1))
End

(* aux for 9.28-c2: C_2 -> D_2 = D_3 of Ex 9.6, identity on items, evaluation on data *)
Definition c928_c2_def:
  c928_c2 = (c928_C2,
             (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1; MM_it 4} {} {MM_it 5} {})
                (\v. v) (\e. e) (\e. e) (\e. e) c928_dm, c96_D3))
End

(* aux for 9.28-c2: an inclusion between mm_gr graphs whose maps agree on the smaller one is in M *)
Theorem fagt_9_28_c2_aux_incM:
  !(A : (mm_el, dsig_op, mm_el) alg) sG tG sNA tNA sEA tEA sG' tG' sNA' tNA' sEA' tEA' ty
     V E NA EA V' E' NA' EA'.
    is_alg mm_sig A /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
    mm_ok A (sG',tG',sNA',tNA',sEA',tEA') ty V' E' NA' EA' /\
    V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' /\
    (!e. e IN E ==> mm_fn sG' e = mm_fn sG e /\ mm_fn tG' e = mm_fn tG e) /\
    (!e. e IN NA ==> mm_fn sNA' e = mm_fn sNA e /\ mm_fn tNA' e = mm_fn tNA e) /\
    (!e. e IN EA ==> mm_fn sEA' e = mm_fn sEA e /\ mm_fn tEA' e = mm_fn tEA e) ==>
    is_M_typed_mor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
      (mm_gr A (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', A)
      (mm_ty A ty (mm_gr A (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
      (c1043_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
         (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))
Proof
  rpt strip_tac >> simp[fagt_8_10_typed_def] >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
      (mm_gr A (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', A)
      (mm_ty A ty (mm_gr A (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
      (c1043_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
         (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))` by
    (irule fagt_10_4_c3_aux_mor >> simp[fagt_B_11_c1_aux_7] >>
     fs[SUBSET_DEF, mm_ok_def]) >>
  fs[fagt_8_7_mor_def, fagt_8_10_def] >>
  simp[c1043_mor_def, mm_gr_def, INJ_DEF, BIJ_DEF, SURJ_DEF] >> fs[SUBSET_DEF] >>
  rw[] >> metis_tac[]
QED

(* aux for 9.28-c2: unfolding for the side conditions *)
val c928b_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
               c915_nat_def, fagt_9_6_u1_aux_disj, fagt_9_6_u1_aux_alg, c96_ty_def,
               mm_addClass_typ_def, mm_addParameter_typ_def, fagt_9_28_c1_aux_alg,
               fagt_9_28_c1_aux_dval, fagt_9_28_c1_aux_dinhoms, fagt_9_28_c1_aux_dmhom,
               fagt_9_28_c1_aux_dinin, DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.28-c2: the data values of R* lie in c928_T *)
Theorem fagt_9_28_c2_aux_rsval:
  c928_din INR mm_n1 IN c928_T.carrier (MM_sort DS_nat) /\
  c928_din INR mm_vp IN c928_T.carrier (MM_sort DS_string) /\
  c928_din INR mm_vk IN c928_T.carrier (MM_sort DS_pDK)
Proof
  metis_tac[fagt_9_28_c1_aux_dinin, fagt_9_6_u1_aux_terms]
QED

(* aux for 9.28-c2: K* and R* are objects of AGraphs_ATG *)
Theorem fagt_9_28_c2_aux_objs:
  c928_Ks IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c928_Rs IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  REWRITE_TAC[c928_Ks_def, c928_Rs_def, c1043_ob_def] >>
  rpt conj_tac >> irule fagt_9_6_u1_aux_obj >> PURE_REWRITE_TAC[c928_F_def, c928_F2_def] >>
  simp (fagt_9_28_c2_aux_rsval :: c928b_ss)
QED

(* aux for 9.28-c2: kk_1, kk_2, rC, q_2, r*, c_1, c_2 are morphisms of AGraphs_ATG *)
Theorem fagt_9_28_c2_aux_homs:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG in
  c928_kk1 IN C.hom c928_Ks c928_C1 /\ c928_kk2 IN C.hom c928_Ks c928_C2 /\
  c928_rC IN C.hom c928_C2 c928_Rs /\
  c928_q2 IN C.hom ((mm_addParameter_R,mm_T),mm_addParameter_tR) c928_Rs /\
  c928_r IN C.hom c928_Ks c928_Rs /\
  c928_c1 IN C.hom c928_C1 c96_AG1 /\ c928_c2 IN C.hom c928_C2 c96_D3
Proof
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC[c928_kk1_def, c928_kk2_def, c928_inc_def, c928_rC_def, c928_q2_def,
    c928_r_def, c928_c1_def, c928_c2_def, c928_Ks_def, c928_Rs_def, c928_C1_def, c928_C2_def,
    c96_AG1_def, c96_D3_def, c1043_ob_def, mm_addParameter_R_def, mm_addParameter_tR_def] >>
  ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
  PURE_REWRITE_TAC[c928_F_def, c928_F2_def, mm_addParameter_F_def, c96_F_def] >>
  rpt conj_tac >> irule fagt_10_4_c3_aux_mor >> rpt conj_tac >>
  TRY (simp (fagt_9_28_c2_aux_rsval :: c928b_ss) >> NO_TAC) >>
  simp (fagt_9_28_c2_aux_rsval :: c928b_ss) >> rw[] >> TRY (irule fagt_8_12_aux_idhom) >>
  simp (fagt_9_28_c2_aux_rsval :: c928b_ss)
QED

(* aux for 9.28-c2: f_1, f_2 are inclusions c928_inc *)
Theorem fagt_9_28_c2_aux_fincs:
  c928_f1 = c928_inc c928_F c96_ty {MM_it 1} {} {MM_it 3} {} {MM_it 1; MM_it 4} {} {MM_it 3; MM_it 5} {} /\
  c928_f2 = c928_inc c928_F c96_ty {MM_it 1; MM_it 4} {} {MM_it 5} {} {MM_it 1; MM_it 4} {} {MM_it 3; MM_it 5} {}
Proof
  simp[c928_f1_def, c928_f2_def, c928_inc_def, c928_C1_def, c928_C2_def, c928_E_def]
QED

(* aux for 9.28-c2: the identity-shaped c1043_mor is mm_inc *)
Theorem fagt_9_28_c2_aux_incmm:
  !A G. c1043_mor A G (\v. v) (\e. e) (\e. e) (\e. e) (\x. x) = mm_inc A G
Proof
  simp[c1043_mor_def, mm_inc_def, egmor_id_def]
QED

(* aux for 9.28-c2: K* is the pullback of C_1 -> E <- C_2 *)
Theorem fagt_9_28_c2_aux_kpb:
  is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG) (c928_Ks,c928_C1,c928_C2,c928_E)
    (c928_f2,c928_f1) (c928_kk1,c928_kk2)
Proof
  REWRITE_TAC[fagt_9_28_c2_aux_fincs, c928_kk1_def, c928_kk2_def, c928_Ks_def, c928_C1_def,
    c928_C2_def, c928_E_def] >>
  irule fagt_9_28_c2_aux_pb >> PURE_REWRITE_TAC[c928_F_def] >>
  simp c928b_ss >> simp[EXTENSION] >> metis_tac[]
QED

(* aux for 9.28-c2: L_1 = K_1 in addClass *)
Theorem fagt_9_28_c2_aux_LK:
  mm_addClass_L = mm_addClass_K /\ mm_addClass_tL = mm_addClass_tK
Proof
  simp[mm_addClass_L_def, mm_addClass_K_def, mm_addClass_tL_def, mm_addClass_tK_def]
QED

(* aux for 9.28-c2: l_1 of addClass is the identity of K_1 *)
Theorem fagt_9_28_c2_aux_l1id:
  (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_L,mm_T),mm_addClass_tL))) =
  (AGraphs_ATG mm_sig mm_SD I mm_TG).id ((mm_addClass_K,mm_T),mm_addClass_tK)
Proof
  simp[fagt_9_28_c2_aux_LK, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, mm_addClass_k_def,
       mm_inc_def]
QED

(* aux for 9.28-c2: pushout (3): L* = C_1, since l_1 is the identity *)
Theorem fagt_9_28_c2_aux_po3:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addClass_K,mm_T),mm_addClass_tK), ((mm_addClass_L,mm_T),mm_addClass_tL), c928_C1, c928_C1)
    ((((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_L,mm_T),mm_addClass_tL))),
     c928_k1)
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c928_C1, c928_k1)
Proof
  REWRITE_TAC[fagt_9_28_c2_aux_l1id] >> REWRITE_TAC[fagt_9_28_c2_aux_LK] >>
  irule fagt_4_11_c1_aux_po_swap >> irule fagt_9_28_c2_aux_po_id >>
  assume_tac fagt_9_28_c1_aux_homs >> assume_tac fagt_9_28_c1_aux_objs >> fs[LET_THM] >>
  simp[fagt_9_6_u1_aux_atg] >>
  REWRITE_TAC[mm_addClass_K_def, mm_addClass_tK_def] >> irule fagt_9_6_u1_aux_obj >>
  PURE_REWRITE_TAC[mm_addClass_F_def] >> simp c928b_ss
QED

(* aux for 9.28-c2: pushout (4): K_2 -> R_2, K_2 -> C_2, C_2 -> R*, R_2 -> R* *)
Theorem fagt_9_28_c2_aux_po4:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (((mm_addParameter_K,mm_T),mm_addParameter_tK), ((mm_addParameter_R,mm_T),mm_addParameter_tR),
     c928_C2, c928_Rs)
    ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR))), c928_k2)
    (c928_rC, c928_q2)
Proof
  `is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
     (mm_addParameter_R,mm_T) mm_addParameter_tR mm_addParameter_k` by
    (assume_tac fagt_9_28_c1_aux_tprods >> fs[fagt_9_1_def]) >>
  pop_assum mp_tac >>
  PURE_REWRITE_TAC[fagt_9_28_c1_aux_k2, c928_rC_def, c928_q2_def, c928_C2_def, c928_Rs_def,
    c1043_ob_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tK_def,
    mm_addParameter_tR_def, mm_addParameter_k_def] >>
  strip_tac >> irule fagt_9_28_c1_aux_po >> rpt conj_tac
  >- (PURE_REWRITE_TAC[mm_addParameter_F_def, c928_F_def, c928_F2_def] >>
      MATCH_MP_TAC fagt_9_28_c1_aux_apo >>
      qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
      simp (fagt_9_28_c2_aux_rsval :: c928b_ss) >> rw[EXTENSION] >> metis_tac[])
  >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[mm_addParameter_F_def, c928_F_def, c928_F2_def] >>
  irule fagt_10_4_c3_aux_mor >> rpt conj_tac >> TRY (simp (fagt_9_28_c2_aux_rsval :: c928b_ss) >> NO_TAC) >>
  simp (fagt_9_28_c2_aux_rsval :: c928b_ss) >> rw[] >> TRY (irule fagt_8_12_aux_idhom) >>
  simp (fagt_9_28_c2_aux_rsval :: c928b_ss)
QED

(* aux for 9.28-c2: l* = id_{C_1} o kk_1 = kk_1 *)
Theorem fagt_9_28_c2_aux_lcomp:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c928_Ks c928_C1 c928_C1
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c928_C1) c928_kk1 = c928_kk1
Proof
  simp[c928_kk1_def, c928_inc_def, c928_Ks_def, c928_C1_def, c1043_ob_def, fagt_8_8_def,
       fagt_A_5_def, fagt_8_6_def, egmor_comp_def, egmor_id_def, c1043_mor_def, FUN_EQ_THM,
       mm_gr_def, c928_F_def] >>
  rw[] >> fs[]
QED

(* aux for 9.28-c2: r* = rC o kk_2 *)
Theorem fagt_9_28_c2_aux_rcomp:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c928_Ks c928_C2 c928_Rs c928_rC c928_kk2 = c928_r
Proof
  simp[c928_kk2_def, c928_inc_def, c928_rC_def, c928_r_def, c928_Ks_def, c928_C2_def,
       c1043_ob_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, egmor_comp_def, c1043_mor_def,
       FUN_EQ_THM, mm_gr_def, c928_F_def] >>
  rw[] >> fs[]
QED

(* aux for 9.28-c2: L* <- K* -> R* is a production: l* = kk_1, r* the inclusion *)
Theorem fagt_9_28_c2_aux_sprod:
  is_production (AGraphs_ATG mm_sig mm_SD I mm_TG) (ag919_M mm_sig mm_SD I mm_TG)
    c928_C1 c928_Ks c928_Rs c928_kk1 c928_r
Proof
  assume_tac fagt_9_28_c2_aux_homs >> assume_tac fagt_9_28_c2_aux_objs >>
  assume_tac fagt_9_28_c1_aux_objs >> fs[LET_THM, fagt_5_1_def] >>
  simp[ag919_M_def] >>
  PURE_REWRITE_TAC[c928_kk1_def, c928_inc_def, c928_r_def, c928_Ks_def, c928_C1_def,
    c928_Rs_def, c1043_ob_def] >>
  simp[] >> PURE_REWRITE_TAC[c928_F_def, c928_F2_def] >> conj_tac >>
  irule fagt_9_28_c2_aux_incM >> simp (fagt_9_28_c2_aux_rsval :: c928b_ss)
QED

(* aux for 9.28-c2: c_1 o s_1 is the context morphism k of step AG_1 => AG_2 *)
Theorem fagt_9_28_c2_aux_cs1:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addClass_K,mm_T),mm_addClass_tK) c928_C1 c96_AG1
    c928_c1 c928_k1 =
  (c1043_ob mm_T mm_addClass_F mm_addClass_typ {} {} {} {},
   (c1043_mor mm_T mm_addClass_K (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv, c96_AG1))
Proof
  PURE_REWRITE_TAC[c928_c1_def, c928_k1_def] >>
  PURE_ONCE_REWRITE_TAC[GSYM pairTheory.PAIR] >> PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND] >>
  PURE_REWRITE_TAC[c928_C1_def, c96_AG1_def, c1043_ob_def, fagt_4_11_c8_aux_comp] >>
  simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, FUN_EQ_THM, mm_addClass_K_def,
       mm_addClass_tK_def, mm_addClass_F_def, c928_F_def, mm_gr_def] >>
  rw[] >> metis_tac[fagt_9_28_c1_aux_dmdin, fagt_9_28_c1_aux_dinin, IN_DEF]
QED

(* aux for 9.28-c2: c_2 o s_2 is the context morphism k of step AG_2 => AG_3 *)
Theorem fagt_9_28_c2_aux_cs2:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_addParameter_K,mm_T),mm_addParameter_tK) c928_C2
    c96_D3 c928_c2 c928_k2 =
  (c1043_ob mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2} {} {} {},
   (c1043_mor mm_T mm_addParameter_K
      (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
      (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
      (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
           else if e = MM_it 8 then MM_it 10 else MM_it 11)
      (\e. MM_it 12) (c96_dv 1), c96_D3))
Proof
  PURE_REWRITE_TAC[c928_c2_def, c928_k2_def] >>
  PURE_ONCE_REWRITE_TAC[GSYM pairTheory.PAIR] >> PURE_REWRITE_TAC[pairTheory.FST, pairTheory.SND] >>
  PURE_REWRITE_TAC[c928_C2_def, c96_D3_def, c1043_ob_def, fagt_4_11_c8_aux_comp] >>
  simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, FUN_EQ_THM, mm_addParameter_K_def,
       mm_addParameter_tK_def, mm_addParameter_F_def, c928_F_def, mm_gr_def] >>
  rw[] >> fs[] >> metis_tac[fagt_9_28_c1_aux_dmdin, fagt_9_28_c1_aux_dinin, IN_DEF]
QED

(* aux for 9.28-c2: the component pushout lemma with every inclusion as c1043_mor *)
val c928_apo' = REWRITE_RULE [GSYM fagt_9_28_c2_aux_incmm] fagt_9_28_c2_aux_apo;

(* aux for 9.28-c2: pushout C_1 -> E, C_1 -> AG_1, AG_1 -> AG_2, E -> AG_2 *)
Theorem fagt_9_28_c2_aux_poc1:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c928_C1,c928_E,c96_AG1,c96_AG2)
    (c928_f1,c928_c1)
    ((c96_AG1, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1} {} {MM_it 2; MM_it 3} {})
                 (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2)), c928_m)
Proof
  assume_tac fagt_9_28_c1_aux_homs >> assume_tac fagt_9_28_c2_aux_homs >> fs[LET_THM] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (FST c928_C1) (SND c928_C1) (FST c928_E) (SND c928_E)
     (FST (SND c928_f1))` by
    (PURE_REWRITE_TAC[c928_f1_def, c928_C1_def, c928_E_def, c1043_ob_def] >> simp[] >>
     PURE_REWRITE_TAC[c928_F_def] >> irule fagt_9_28_c2_aux_incM >> simp c928b_ss) >>
  `(c96_AG1, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1} {} {MM_it 2; MM_it 3} {})
       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c96_AG1 c96_AG2` by
    (PURE_REWRITE_TAC[c96_AG1_def, c96_AG2_def, c1043_ob_def] >>
     ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
     PURE_REWRITE_TAC[c96_F_def] >> irule fagt_10_4_c3_aux_mor >>
     simp c928b_ss >> rw[] >> irule fagt_8_12_aux_idhom >> simp c928b_ss) >>
  rpt (qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac) >> pop_assum mp_tac >>
  PURE_REWRITE_TAC[c928_f1_def, c928_c1_def, c928_m_def, c928_C1_def, c928_E_def, c96_AG1_def,
    c96_AG2_def, c1043_ob_def] >>
  ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ, pairTheory.FST,
    pairTheory.SND, GSYM RIGHT_EXISTS_IMP_THM, GSYM LEFT_FORALL_IMP_THM] >>
  rpt strip_tac >> irule fagt_9_28_c1_aux_po >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[c928_F_def, c96_F_def] >> MATCH_MP_TAC c928_apo' >>
  qexistsl_tac [`c96_ty`, `c96_ty`] >>
  simp (fagt_9_28_c1_aux_dmdin :: c928b_ss) >> rw[EXTENSION] >> metis_tac[]
QED

(* aux for 9.28-c2: pushout C_2 -> E, C_2 -> D_3, D_3 -> AG_2, E -> AG_2 *)
Theorem fagt_9_28_c2_aux_poc2:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c928_C2,c928_E,c96_D3,c96_AG2)
    (c928_f2,c928_c2)
    ((c96_D3, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
                 (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2)), c928_m)
Proof
  assume_tac fagt_9_28_c1_aux_homs >> assume_tac fagt_9_28_c2_aux_homs >> fs[LET_THM] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (FST c928_C2) (SND c928_C2) (FST c928_E) (SND c928_E)
     (FST (SND c928_f2))` by
    (PURE_REWRITE_TAC[c928_f2_def, c928_C2_def, c928_E_def, c1043_ob_def] >> simp[] >>
     PURE_REWRITE_TAC[c928_F_def] >> irule fagt_9_28_c2_aux_incM >> simp c928b_ss) >>
  `(c96_D3, (c1043_mor mm_D (mm_gr mm_D c96_F {MM_it 1; MM_it 4} {} {MM_it 2; MM_it 5} {})
       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c96_AG2)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c96_D3 c96_AG2` by
    (PURE_REWRITE_TAC[c96_D3_def, c96_AG2_def, c1043_ob_def] >>
     ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
     PURE_REWRITE_TAC[c96_F_def] >> irule fagt_10_4_c3_aux_mor >>
     simp c928b_ss >> rw[] >> irule fagt_8_12_aux_idhom >> simp c928b_ss) >>
  rpt (qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _` mp_tac) >> pop_assum mp_tac >>
  PURE_REWRITE_TAC[c928_f2_def, c928_c2_def, c928_m_def, c928_C2_def, c928_E_def, c96_D3_def,
    c96_AG2_def, c1043_ob_def] >>
  ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ, pairTheory.FST,
    pairTheory.SND, GSYM RIGHT_EXISTS_IMP_THM, GSYM LEFT_FORALL_IMP_THM] >>
  rpt strip_tac >> irule fagt_9_28_c1_aux_po >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[c928_F_def, c96_F_def] >> MATCH_MP_TAC c928_apo' >>
  qexistsl_tac [`c96_ty`, `c96_ty`] >>
  simp (fagt_9_28_c1_aux_dmdin :: c928b_ss) >> rw[EXTENSION] >> metis_tac[]
QED
