Theory agraph12_13c2

Ancestors agraph12_13c1 agraph12_10c2 agraph12_10c1 agraph11_11 agraph9_9 agraph9_8 agraph9_1 agraph9_6u1 agraph9_6u1a agraph8_16 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 hlr7_19c1a hlr7_18c1 hlr7_16 hlr5_29 hlr4_26c1 hlr4_26c2 hlr4_26 hlr4_13 algB_11c1 algB_8 graph2_2 catA_1b catA_1 pred_set

(* aux for 12.13-c2: a pushout complement (3) over a pushout (1) gives a pushout complement of the outer square *)
Theorem fagt_12_13_c2_aux_comp:
  !(C : ('o,'m) cat) K0 R Z X Zi Ci r m g x zi c xi.
    is_category C /\
    is_pushout C (K0,R,Z,X) (r,m) (g,x) /\
    is_pushout C (Z,X,Zi,Ci) (g,zi) (c,xi) ==>
    is_pushout C (K0,R,Zi,Ci) (r, C.comp K0 Z Zi zi m) (c, C.comp R X Ci xi x)
Proof
  rpt strip_tac >>
  `is_pushout C (K0,Z,R,X) (m,r) (x,g) /\ is_pushout C (Z,Zi,X,Ci) (zi,g) (xi,c)` by
    metis_tac[fagt_4_26_c1] >>
  qspecl_then [`C`,`K0`,`Z`,`R`,`X`,`Zi`,`Ci`,`m`,`r`,`x`,`g`,`zi`,`xi`,`c`]
    mp_tac (cj 2 fagt_2_20) >>
  impl_tac >- asm_rewrite_tac[] >>
  metis_tac[fagt_4_26_c1]
QED

(* aux for 12.13-c2: a pushout complement (3) over one pushout complement (1) of r, x moves to any other *)
Theorem fagt_12_13_c2_aux_move:
  !(C : ('o,'m) cat) M K0 R Z Zc X Zi Ci r m g mc gc x zi c xi.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ r IN M /\
    is_pushout C (K0,R,Z,X) (r,m) (g,x) /\
    is_pushout C (K0,R,Zc,X) (r,mc) (gc,x) /\
    is_pushout C (Zc,X,Zi,Ci) (gc,zi) (c,xi) ==>
    ?zi'. is_pushout C (Z,X,Zi,Ci) (g,zi') (c,xi)
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`K0`,`R`,`Z`,`Zc`,`X`,`r`,`m`,`x`,`g`,`mc`,`gc`]
    mp_tac (cj 4 fagt_4_26) >>
  impl_tac >- (fs[fagt_2_16_def]) >> strip_tac >>
  qexists_tac `C.comp Z Zc Zi zi i` >>
  qspecl_then [`C`,`Zc`,`Z`,`X`,`Zi`,`Ci`,`gc`,`zi`,`c`,`xi`,`i`]
    mp_tac fagt_7_19_c1_aux_apex >>
  asm_rewrite_tac[]
QED

(* aux for 12.13-c2: pushout complements (3) for isomorphic C_2, C_3 and the pushouts (4) over them are isomorphic *)
Theorem fagt_12_13_c2_aux_iso:
  !(C : ('o,'m) cat) M Z X Y C2 C3 Z2 Z3 D2 D3 rs ls s x2 x3 z2 z3 c2 c3 d2 d3 y2 y3.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ rs IN M /\
    iso C C2 C3 s /\ C.comp X C2 C3 s x2 = x3 /\
    is_pushout C (Z,X,Z2,C2) (rs,z2) (c2,x2) /\
    is_pushout C (Z,X,Z3,C3) (rs,z3) (c3,x3) /\
    is_pushout C (Z,Y,Z2,D2) (ls,z2) (d2,y2) /\
    is_pushout C (Z,Y,Z3,D3) (ls,z3) (d3,y3) ==>
    ?j k. iso C Z2 Z3 k /\ C.comp Z Z2 Z3 k z2 = z3 /\
          iso C D2 D3 j /\ C.comp Y D2 D3 j y2 = y3
Proof
  rpt strip_tac >>
  `is_pushout C (Z,X,Z2,C3) (rs,z2) (C.comp Z2 C2 C3 s c2, x3)` by
    (qspecl_then [`C`,`Z`,`X`,`Z2`,`C2`,`C3`,`rs`,`z2`,`c2`,`x2`,`s`]
       mp_tac (cj 2 fagt_A_18_c1) >> rfs[]) >>
  qspecl_then [`C`,`M`,`Z`,`X`,`Z2`,`Z3`,`C3`,`rs`,`z2`,`x3`,`C.comp Z2 C2 C3 s c2`,
               `z3`,`c3`] mp_tac (cj 4 fagt_4_26) >>
  impl_tac >- (fs[fagt_2_16_def]) >> strip_tac >>
  `is_pushout C (Z,Y,Z2,D3) (ls,z2) (C.comp Z2 Z3 D3 d3 i, y3)` by
    (irule fagt_7_19_c1_aux_side >> fs[fagt_2_16_def] >> metis_tac[]) >>
  qspecl_then [`C`,`Z`,`Y`,`Z2`,`D2`,`D3`,`ls`,`z2`,`d2`,`y2`,`C.comp Z2 Z3 D3 d3 i`,`y3`]
    mp_tac (cj 1 fagt_2_20) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`d`,`i`] >> asm_rewrite_tac[]
QED

(* aux for 12.13-c2: AGraphs_ATG over the type graph of Ex 9.6 is a weak adhesive HLR category *)
Theorem fagt_12_13_c2_aux_wa:
  is_category (AGraphs_ATG mm_sig mm_SD I mm_TG) /\
  is_weak_adhesive_hlr_category (AGraphs_ATG mm_sig mm_SD I mm_TG)
    (agraphs_atg_M mm_sig mm_SD I mm_TG) /\
  c1213_r IN agraphs_atg_M mm_sig mm_SD I mm_TG /\
  c1210_s1 = (AGraphs_ATG mm_sig mm_SD I mm_TG).id c1210_R
Proof
  rpt conj_tac
  >- simp[fagt_12_10_c2_aux_cat]
  >- (irule fagt_5_29_aux_adh_weak >> irule (cj 2 fagt_11_11) >>
      simp[fagt_9_6_u1_aux_norm])
  >- (assume_tac fagt_12_13_c1_aux_prod >>
      simp[fagt_8_16_aux_10, c1213_r_def, c1213_K_def, c1210_R_def, fagt_4_11_c8_aux_memM])
  >> simp[c1210_s1_def, c1210_R_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, mm_inc_def]
QED

(* aux for 12.13-c2: R <- K -> R, both the inclusion k, is a production *)
Theorem fagt_12_13_c2_aux_prodR:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_R,mm_addParameter_tR) (mm_addParameter_K,mm_addParameter_tK)
    (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
Proof
  assume_tac fagt_9_6_u1_aux_addParameter >> fs[fagt_9_1_def]
QED

(* aux for 12.13-c2: the composite x_i = t_1i o t : S_1 -> T_1i *)
Definition c1213_x_def:
  c1213_x i =
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t
End

(* aux for 12.13-c2: x_i is the renaming of 12.10-c2 on the items of R *)
Theorem fagt_12_13_c2_aux_xeq:
  !i. c1213_x i =
      (c1210_R, (c1210_mor mm_T mm_addParameter_R (c1210_rn i) (c1210_rn i) (c1210_rn i)
                   (c1210_rn i) (c1210_dv i), c1210_Ti i))
Proof
  gen_tac >>
  simp[c1213_x_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1210_ti_def, c1210_t_def,
       c1210_T1_def, c1210_R_def, c1210_mor_def, egmor_comp_def] >>
  simp[FUN_EQ_THM, egmor_component_equality] >>
  simp[mm_addParameter_R_def, c1210_T1G_def, mm_gr_def, mm_addParameter_F_def, c1210_F1_def] >> rw[] >> gvs[]
QED

(* aux for 12.13-c2 *)
Theorem fagt_12_13_c2_aux_x:
  !i. 1 <= i /\ i <= 6 ==>
    c1213_x i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti i)
Proof
  rpt strip_tac >> assume_tac fagt_12_10_c2_aux_cat >> assume_tac fagt_12_10_c2_aux_homs >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti i)` by fs[] >>
  simp[c1213_x_def] >> metis_tac[fagt_2_10_def]
QED

(* aux for 12.13-c2: a pushout complement of the outer square exists iff the gluing condition holds *)
Theorem fagt_12_13_c2_aux_ex:
  !i. 1 <= i /\ i <= 6 ==>
    ((?D k f. is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1213_K, c1210_R, D, c1210_Ti i)
                (c1213_r, k) (f, c1213_x i)) <=>
     gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
       (mm_addParameter_R,mm_T) (FST (c1210_Ti i)) mm_addParameter_k mm_addParameter_k
       (FST (SND (c1213_x i))))
Proof
  rpt strip_tac >>
  `c1213_x i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti i)` by
    simp[fagt_12_13_c2_aux_x] >>
  `c1213_x i = (((mm_addParameter_R,mm_T),mm_addParameter_tR),
                (FST (SND (c1213_x i)), c1210_Ti i))` by
    simp[fagt_12_13_c2_aux_xeq, c1210_R_def] >>
  qabbrev_tac `xm = FST (SND (c1213_x i))` >>
  `c1213_K = ((mm_addParameter_K,mm_T),mm_addParameter_tK) /\
   c1210_R = ((mm_addParameter_R,mm_T),mm_addParameter_tR) /\
   c1213_r = (((mm_addParameter_K,mm_T),mm_addParameter_tK),
              (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR)))` by
    simp[c1213_K_def, c1210_R_def, c1213_r_def] >>
  qpat_x_assum `c1213_x i = _` (fn th => fs[th]) >>
  eq_tac
  >- (strip_tac >>
      qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_R`,`mm_addParameter_tR`,
        `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
        `mm_addParameter_k`,`mm_addParameter_k`,`c1210_Ti i`,`xm`]
        mp_tac (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] (cj 2 fagt_9_9)) >>
      impl_tac >- (simp[fagt_9_6_u1_aux_norm, fagt_12_13_c2_aux_prodR] >> fs[]) >>
      impl_tac >- simp[fagt_12_13_c2_aux_prodR] >>
      impl_tac >- metis_tac[] >>
      simp[fagt_9_8_atg_def])
  >> strip_tac >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_R`,`mm_addParameter_tR`,
    `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
    `mm_addParameter_k`,`mm_addParameter_k`,`c1210_Ti i`,`xm`] mp_tac (cj 1 fagt_9_9) >>
  impl_tac >- (simp[fagt_12_13_c2_aux_prodR] >> fs[]) >>
  impl_tac >- simp[fagt_9_8_atg_def] >>
  metis_tac[]
QED

(* aux for 12.13-c2: in T_14, T_15 a kind edge outside x_i(S_1) hangs at the image of Parameter node 3 *)
Theorem fagt_12_13_c2_aux_dang:
  !i. i = 4 \/ i = 5 ==>
    ?e. e IN (FST (FST (c1210_Ti i))).ENA /\
        e NOTIN IMAGE (FST (FST (SND (c1213_x i)))).fENA mm_addParameter_R.ENA /\
        (FST (FST (c1210_Ti i))).sourceNA e = (FST (FST (SND (c1213_x i)))).fVG (MM_it 3)
Proof
  rw[] >>
  simp[fagt_12_13_c2_aux_xeq, c1210_mor_def, c1210_Ti_def, c1210_TiG_def, mm_gr_def,
       c1210_Fi_def, c1210_F1_def, c1210_rn_def, mm_fn_def, mm_addParameter_R_def,
       mm_addParameter_F_def]
  >- (qexists_tac `MM_it 25` >> simp[] >> rw[] >> fs[])
  >> qexists_tac `MM_it 26` >> simp[] >> rw[] >> fs[]
QED

(* aux for 12.13-c2: hence the gluing condition fails for T_14, T_15 *)
Theorem fagt_12_13_c2_aux_ngc:
  !i. i = 4 \/ i = 5 ==>
    ~gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
       (mm_addParameter_R,mm_T) (FST (c1210_Ti i)) mm_addParameter_k mm_addParameter_k
       (FST (SND (c1213_x i)))
Proof
  gen_tac >> disch_tac >> drule fagt_12_13_c2_aux_dang >> strip_tac >> strip_tac >>
  qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_9_8_def]) >>
  qpat_x_assum `!a. a IN ip_vg _ _ UNION dp_vg _ _ _ ==> _` (qspec_then `MM_it 3` mp_tac) >>
  simp[gp_vg_def, mm_addParameter_k_def, mm_inc_def, egmor_id_def, fagt_12_13_c1_aux_items] >>
  disj2_tac >> simp[dp_vg_def] >>
  conj_tac >- simp[mm_addParameter_R_def, mm_gr_def, mm_addParameter_F_def] >>
  disj1_tac >> qexists_tac `e` >> fs[]
QED

(* aux for 12.13-c2: the gluing condition holds for T_11 *)
Theorem fagt_12_13_c2_aux_gc1:
  gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
     (mm_addParameter_R,mm_T) (FST (c1210_Ti 1)) mm_addParameter_k mm_addParameter_k
     (FST (SND (c1213_x 1)))
Proof
  `c1213_x 1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 1)` by
    simp[fagt_12_13_c2_aux_x] >>
  `FST (SND (c1213_x 1)) IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (FST (c1210_Ti 1)) /\
   FST (c1210_Ti 1) IN (AGraphs mm_sig mm_SD).obj` by
    (qpat_x_assum `_ IN _` mp_tac >>
     simp[fagt_12_13_c2_aux_xeq, fagt_8_8_def, fagt_A_5_def, c1210_R_def] >>
     strip_tac >> fs[]) >>
  assume_tac fagt_12_13_c1_aux_prod >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  rewrite_tac[fagt_9_8_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def, gp_vg_def,
       gp_eg_def, gp_ena_def, gp_eea_def, fagt_12_13_c2_aux_xeq, c1210_mor_def,
       mm_addParameter_k_def, mm_inc_def, egmor_id_def, mm_addParameter_K_def,
       mm_addParameter_R_def, mm_gr_def, mm_addParameter_F_def, c1210_Ti_def, c1210_TiG_def,
       c1210_Fi_def, c1210_F1_def, c1210_rn_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> gvs[] >>
  rpt (first_x_assum (fn th =>
         let val (x, bd) = dest_forall (concl th)
             val (l, _) = dest_imp bd
             val c = rhs l
         in assume_tac (SPEC c th) end)) >>
  gvs[AllCaseEqs()] >>
  TRY (FIRST (map (fn n => qexists_tac `MM_it ^(numSyntax.term_of_int n)` >> simp[] >> NO_TAC)
             [1,2,3,5,6,7,8,9,10,21,22,23,24,25,26])) >>
  simp[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  map_every (fn n => TRY (Cases_on `e = MM_it ^(numSyntax.term_of_int n)` >- (gvs[] >> NO_TAC)))
    [5,6,7,8,9,10,21,22,23,24,25,26] >>
  gvs[] >> rw[] >> gvs[]
QED

(* aux for 12.13-c2: the gluing condition holds for T_12 *)
Theorem fagt_12_13_c2_aux_gc2:
  gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
     (mm_addParameter_R,mm_T) (FST (c1210_Ti 2)) mm_addParameter_k mm_addParameter_k
     (FST (SND (c1213_x 2)))
Proof
  `c1213_x 2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 2)` by
    simp[fagt_12_13_c2_aux_x] >>
  `FST (SND (c1213_x 2)) IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (FST (c1210_Ti 2)) /\
   FST (c1210_Ti 2) IN (AGraphs mm_sig mm_SD).obj` by
    (qpat_x_assum `_ IN _` mp_tac >>
     simp[fagt_12_13_c2_aux_xeq, fagt_8_8_def, fagt_A_5_def, c1210_R_def] >>
     strip_tac >> fs[]) >>
  assume_tac fagt_12_13_c1_aux_prod >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  rewrite_tac[fagt_9_8_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def, gp_vg_def,
       gp_eg_def, gp_ena_def, gp_eea_def, fagt_12_13_c2_aux_xeq, c1210_mor_def,
       mm_addParameter_k_def, mm_inc_def, egmor_id_def, mm_addParameter_K_def,
       mm_addParameter_R_def, mm_gr_def, mm_addParameter_F_def, c1210_Ti_def, c1210_TiG_def,
       c1210_Fi_def, c1210_F1_def, c1210_rn_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> gvs[] >>
  rpt (first_x_assum (fn th =>
         let val (x, bd) = dest_forall (concl th)
             val (l, _) = dest_imp bd
             val c = rhs l
         in assume_tac (SPEC c th) end)) >>
  gvs[AllCaseEqs()] >>
  TRY (FIRST (map (fn n => qexists_tac `MM_it ^(numSyntax.term_of_int n)` >> simp[] >> NO_TAC)
             [1,2,3,5,6,7,8,9,10,21,22,23,24,25,26])) >>
  simp[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  map_every (fn n => TRY (Cases_on `e = MM_it ^(numSyntax.term_of_int n)` >- (gvs[] >> NO_TAC)))
    [5,6,7,8,9,10,21,22,23,24,25,26] >>
  gvs[] >> rw[] >> gvs[]
QED

(* aux for 12.13-c2: the gluing condition holds for T_13 *)
Theorem fagt_12_13_c2_aux_gc3:
  gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
     (mm_addParameter_R,mm_T) (FST (c1210_Ti 3)) mm_addParameter_k mm_addParameter_k
     (FST (SND (c1213_x 3)))
Proof
  `c1213_x 3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 3)` by
    simp[fagt_12_13_c2_aux_x] >>
  `FST (SND (c1213_x 3)) IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (FST (c1210_Ti 3)) /\
   FST (c1210_Ti 3) IN (AGraphs mm_sig mm_SD).obj` by
    (qpat_x_assum `_ IN _` mp_tac >>
     simp[fagt_12_13_c2_aux_xeq, fagt_8_8_def, fagt_A_5_def, c1210_R_def] >>
     strip_tac >> fs[]) >>
  assume_tac fagt_12_13_c1_aux_prod >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  rewrite_tac[fagt_9_8_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def, gp_vg_def,
       gp_eg_def, gp_ena_def, gp_eea_def, fagt_12_13_c2_aux_xeq, c1210_mor_def,
       mm_addParameter_k_def, mm_inc_def, egmor_id_def, mm_addParameter_K_def,
       mm_addParameter_R_def, mm_gr_def, mm_addParameter_F_def, c1210_Ti_def, c1210_TiG_def,
       c1210_Fi_def, c1210_F1_def, c1210_rn_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[] >> gvs[] >>
  rpt (first_x_assum (fn th =>
         let val (x, bd) = dest_forall (concl th)
             val (l, _) = dest_imp bd
             val c = rhs l
         in assume_tac (SPEC c th) end)) >>
  gvs[AllCaseEqs()] >>
  TRY (FIRST (map (fn n => qexists_tac `MM_it ^(numSyntax.term_of_int n)` >> simp[] >> NO_TAC)
             [1,2,3,5,6,7,8,9,10,21,22,23,24,25,26])) >>
  simp[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
  map_every (fn n => TRY (Cases_on `e = MM_it ^(numSyntax.term_of_int n)` >- (gvs[] >> NO_TAC)))
    [5,6,7,8,9,10,21,22,23,24,25,26] >>
  gvs[] >> rw[] >> gvs[]
QED

(* aux for 12.13-c2: for i = 1, 2, 3 the gluing condition holds *)
Theorem fagt_12_13_c2_aux_gc:
  !i. 1 <= i /\ i <= 3 ==>
    gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_R,mm_T) (mm_addParameter_K,mm_T)
       (mm_addParameter_R,mm_T) (FST (c1210_Ti i)) mm_addParameter_k mm_addParameter_k
       (FST (SND (c1213_x i)))
Proof
  rpt strip_tac >> `i = 1 \/ i = 2 \/ i = 3` by decide_tac >>
  gvs[fagt_12_13_c2_aux_gc1, fagt_12_13_c2_aux_gc2, fagt_12_13_c2_aux_gc3]
QED

(* aux for 12.13-c2: the swap of the Parameter nodes 21, 22 and their edges *)
Definition c1213_sw_def:
  c1213_sw (x : mm_el) =
    if x = MM_it 21 then MM_it 22 else if x = MM_it 22 then MM_it 21
    else if x = MM_it 23 then MM_it 24 else if x = MM_it 24 then MM_it 23
    else if x = MM_it 25 then MM_it 26 else if x = MM_it 26 then MM_it 25 else x
End

(* aux for 12.13-c2: the swap as a morphism T_1i -> T_1j *)
Definition c1213_s_def:
  c1213_s i j =
    (c1210_Ti i, (c1210_mor c1210_Tk (c1210_TiG i) c1213_sw c1213_sw c1213_sw c1213_sw (\x. x),
                  c1210_Ti j))
End

(* aux for 12.13-c2: the swap T_12 -> T_13 is a morphism *)
Theorem fagt_12_13_c2_aux_smor2:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG (FST (c1210_Ti 2)) (SND (c1210_Ti 2))
    (FST (c1210_Ti 3)) (SND (c1210_Ti 3)) (FST (SND (c1213_s 2 3)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c2_aux_alg >>
  `is_hom mm_sig c1210_Tk c1210_Tk (\s x. if x IN c1210_Tk.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  `mm_ok (c1210_alg 2) (c1210_Fi 2) (c1210_tyi 2)
      (IMAGE (c1210_rn 2) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn 2) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn 2) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn 2) {MM_it 10}) /\
   mm_ok (c1210_alg 3) (c1210_Fi 3) (c1210_tyi 3)
      (IMAGE (c1210_rn 3) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn 3) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn 3) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn 3) {MM_it 10})` by fs[] >>
  `c1210_alg 2 = c1210_Tk /\ c1210_alg 3 = c1210_Tk` by simp[c1210_alg_def] >>
  simp[c1213_s_def, c1210_Ti_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[] >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1213_sw_def, mm_fn_def, c1210_dv_def]
QED

(* aux for 12.13-c2: the swap T_13 -> T_12 is a morphism *)
Theorem fagt_12_13_c2_aux_smor3:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG (FST (c1210_Ti 3)) (SND (c1210_Ti 3))
    (FST (c1210_Ti 2)) (SND (c1210_Ti 2)) (FST (SND (c1213_s 3 2)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c2_aux_alg >>
  `is_hom mm_sig c1210_Tk c1210_Tk (\s x. if x IN c1210_Tk.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  `mm_ok (c1210_alg 2) (c1210_Fi 2) (c1210_tyi 2)
      (IMAGE (c1210_rn 2) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn 2) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn 2) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn 2) {MM_it 10}) /\
   mm_ok (c1210_alg 3) (c1210_Fi 3) (c1210_tyi 3)
      (IMAGE (c1210_rn 3) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn 3) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn 3) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn 3) {MM_it 10})` by fs[] >>
  `c1210_alg 2 = c1210_Tk /\ c1210_alg 3 = c1210_Tk` by simp[c1210_alg_def] >>
  simp[c1213_s_def, c1210_Ti_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[] >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1213_sw_def, mm_fn_def, c1210_dv_def]
QED

(* aux for 12.13-c2: the swaps T_12 -> T_13 and T_13 -> T_12 are morphisms *)
Theorem fagt_12_13_c2_aux_smor:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG (FST (c1210_Ti 2)) (SND (c1210_Ti 2))
    (FST (c1210_Ti 3)) (SND (c1210_Ti 3)) (FST (SND (c1213_s 2 3))) /\
  is_typed_attr_gmor mm_sig mm_SD I mm_TG (FST (c1210_Ti 3)) (SND (c1210_Ti 3))
    (FST (c1210_Ti 2)) (SND (c1210_Ti 2)) (FST (SND (c1213_s 3 2)))
Proof
  simp[fagt_12_13_c2_aux_smor2, fagt_12_13_c2_aux_smor3]
QED

(* aux for 12.13-c2: k := return keeps terms in the carriers *)
Theorem fagt_12_13_c2_aux_subcar:
  !s x. x IN mm_T.carrier s ==> c1210_sub x IN c1210_Tk.carrier s
Proof
  rpt strip_tac >> strip_assume_tac fagt_12_10_c2_aux_alg >>
  fs[fagt_B_8_def] >> res_tac >> fs[]
QED

(* aux for 12.13-c2: the swap is an isomorphism T_12 -> T_13 under x_2 *)
Theorem fagt_12_13_c2_aux_swap:
  ?s. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1210_Ti 2) (c1210_Ti 3) s /\
      (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R (c1210_Ti 2) (c1210_Ti 3) s (c1213_x 2) =
      c1213_x 3
Proof
  assume_tac fagt_12_13_c2_aux_smor >> assume_tac fagt_12_10_c2_aux_objs >>
  qexists_tac `c1213_s 2 3` >>
  `c1213_s 2 3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1210_Ti 2) (c1210_Ti 3) /\
   c1213_s 3 2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1210_Ti 3) (c1210_Ti 2)` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_7_mor_def, fagt_8_7_def, c1213_s_def] >>
  `c1210_Ti 2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   c1210_Ti 3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  simp[fagt_A_9_def] >> conj_tac
  >- (qexists_tac `c1213_s 3 2` >> simp[] >>
      simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1213_s_def, c1210_mor_def,
           egmor_comp_def, egmor_id_def] >>
      simp[c1210_Ti_def, c1210_TiG_def, c1210_alg_def, mm_gr_def, c1210_Fi_def, c1210_F1_def, FUN_EQ_THM,
           egmor_component_equality] >>
      rw[c1213_sw_def, c1210_rn_def] >> gvs[c1213_sw_def, c1210_rn_def])
  >> simp[fagt_12_13_c2_aux_xeq, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1213_s_def,
          c1210_mor_def, egmor_comp_def] >>
  simp[c1210_Ti_def, c1210_TiG_def, c1210_alg_def, c1210_dv_def, mm_gr_def,
       c1210_R_def, mm_addParameter_R_def, mm_addParameter_F_def, c1210_Fi_def, c1210_F1_def, FUN_EQ_THM, egmor_component_equality] >>
  rw[c1213_sw_def, c1210_rn_def] >> gvs[] >> metis_tac[fagt_12_13_c2_aux_subcar]
QED

(* Claim 12.13-c2 p247 l40 | deps: Def 12.11, 12.13-c1, 12.10-c2, Fact 9.9, Thm 4.26 | proof: own *)
Theorem fagt_12_13_c2:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG ;
      x i = C.comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t in
  lp_pc_ex C c1213_K c1210_R c1210_R c1213_r c1210_s1 /\
  MM_it 3 NOTIN mm_addParameter_K.VG /\
  (!i. i = 4 \/ i = 5 ==>
       ?e. e IN (FST (FST (c1210_Ti i))).ENA /\
           e NOTIN IMAGE (FST (FST (SND (x i)))).fENA mm_addParameter_R.ENA /\
           (FST (FST (c1210_Ti i))).sourceNA e = (FST (FST (SND (x i)))).fVG (MM_it 3)) /\
  !Z m rs.
    is_pushout C (c1213_K, c1210_R, Z, c1210_R) (c1213_r, m) (rs, c1210_s1) ==>
    (!i. i = 4 \/ i = 5 ==> ~lp_ipc_ex C Z c1210_R (c1210_Ti i) rs (x i)) /\
    (!i. 1 <= i /\ i <= 3 ==> lp_ipc_ex C Z c1210_R (c1210_Ti i) rs (x i)) /\
    !Y ls y Z2 z2 c2 Z3 z3 c3 D2 d2 y2 D3 d3 y3.
      is_pushout C (Z, c1210_R, Z2, c1210_Ti 2) (rs, z2) (c2, x 2) /\
      is_pushout C (Z, c1210_R, Z3, c1210_Ti 3) (rs, z3) (c3, x 3) /\
      is_pushout C (Z, Y, Z2, D2) (ls, z2) (d2, y2) /\
      is_pushout C (Z, Y, Z3, D3) (ls, z3) (d3, y3) ==>
      ?j k. iso C Z2 Z3 k /\ C.comp Z Z2 Z3 k z2 = z3 /\
            iso C D2 D3 j /\ C.comp Y D2 D3 j y2 = y3
Proof
  simp_tac std_ss [LET_THM] >> REWRITE_TAC [GSYM c1213_x_def] >>
  strip_assume_tac fagt_12_13_c2_aux_wa >>
  assume_tac fagt_12_13_c1_aux_homs >>
  `is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1213_K,c1210_R,c1213_K,c1210_R)
     (c1213_r, (AGraphs_ATG mm_sig mm_SD I mm_TG).id c1213_K) (c1213_r, c1210_s1)` by
    metis_tac[fagt_4_26_c2] >>
  rpt conj_tac
  >- (simp[lp_pc_ex_def, fagt_A_20_def] >> metis_tac[])
  >- simp[fagt_12_13_c1_aux_items]
  >- ACCEPT_TAC fagt_12_13_c2_aux_dang
  >> rpt gen_tac >> strip_tac >>
  `rs IN agraphs_atg_M mm_sig mm_SD I mm_TG` by
    (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  rpt conj_tac
  >- (gen_tac >> disch_tac >>
      `1 <= i /\ i <= 6` by (qpat_x_assum `_ \/ _` mp_tac >> decide_tac) >>
      qpat_assum `_ \/ _` (assume_tac o MATCH_MP fagt_12_13_c2_aux_ngc) >>
      strip_tac >> fs[lp_ipc_ex_def, fagt_A_20_def] >>
      qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`c1213_K`,`c1210_R`,`Z`,`c1210_R`,`Zi`,
        `c1210_Ti i`,`c1213_r`,`m`,`rs`,`c1210_s1`,`zi`,`ziC`,`c1213_x i`]
        mp_tac fagt_12_13_c2_aux_comp >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `c1213_x i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti i)` by
        simp[fagt_12_13_c2_aux_x] >>
      `c1210_Ti i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
        simp[fagt_12_10_c2_aux_objs] >>
      `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_R (c1210_Ti i) (c1213_x i)
         c1210_s1 = c1213_x i` by metis_tac[fagt_2_10_def] >>
      qspec_then `i` mp_tac fagt_12_13_c2_aux_ex >>
      impl_tac >- asm_rewrite_tac[] >>
      strip_tac >> metis_tac[])
  >- (rpt strip_tac >> simp[lp_ipc_ex_def, fagt_A_20_def] >>
      `?D k f. is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1213_K,c1210_R,D,c1210_Ti i)
                 (c1213_r,k) (f,c1213_x i)` by
        (qspec_then `i` mp_tac fagt_12_13_c2_aux_ex >> impl_tac >- decide_tac >>
         disch_then (fn th => REWRITE_TAC [th]) >>
         irule fagt_12_13_c2_aux_gc >> decide_tac) >>
      qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`agraphs_atg_M mm_sig mm_SD I mm_TG`,
        `c1213_K`,`c1210_R`,`Z`,`c1213_K`,`c1210_R`,`D`,`c1210_Ti i`,`c1213_r`,`m`,`rs`,
        `(AGraphs_ATG mm_sig mm_SD I mm_TG).id c1213_K`,`c1213_r`,`c1210_s1`,`k`,`f`,
        `c1213_x i`] mp_tac fagt_12_13_c2_aux_move >>
      impl_tac >- asm_rewrite_tac[] >> metis_tac[])
  >> rpt strip_tac >>
  strip_assume_tac fagt_12_13_c2_aux_swap >>
  qspecl_then [`AGraphs_ATG mm_sig mm_SD I mm_TG`,`agraphs_atg_M mm_sig mm_SD I mm_TG`,
    `Z`,`c1210_R`,`Y`,`c1210_Ti 2`,`c1210_Ti 3`,`Z2`,`Z3`,`D2`,`D3`,`rs`,`ls`,`s`,
    `c1213_x 2`,`c1213_x 3`,`z2`,`z3`,`c2`,`c3`,`d2`,`d3`,`y2`,`y3`]
    mp_tac fagt_12_13_c2_aux_iso >>
  impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC
QED
