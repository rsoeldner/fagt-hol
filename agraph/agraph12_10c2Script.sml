Theory agraph12_10c2

Ancestors agraph12_10c1 agraph12_8 agraph12_2c3 agraph9_14 agraph9_21c3 agraph9_19u1 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 hlr7_11 hlr7_6 hlr5_23d algB_16 algB_15 algB_11c1 algB_8 algB_7 algB_1 graph2_3 graph2_2 catA_1b catA_1 alist list pred_set

(* aux for 12.10-c2: the variables X without k *)
Definition c1210_Xk_def:
  c1210_Xk = (\s. mm_X s DELETE MV_k)
End

(* aux for 12.10-c2: the copy of T_DSIG(X without k) *)
Definition c1210_Tk_def:
  c1210_Tk = mm_lift MM_tm mm_untm (term_alg dsig c1210_Xk)
End

(* aux for 12.10-c2: the substitution k := return *)
Definition c1210_tsub_def:
  (c1210_tsub (TVar s v) =
     if v = MV_k then TConst DS_pDK DS_return else (TVar s v : (dsig_op, dsig_sort, mm_var) sigma_term)) /\
  (c1210_tsub (TConst s op) = TConst s op) /\
  (c1210_tsub (TOp s op ts) = TOp s op (MAP c1210_tsub ts))
Termination
  WF_REL_TAC `measure (sigma_term_size (K 0) (K 0) (K 0))` >> rpt strip_tac >>
  Induct_on `ts` >> rw[] >> fs[definition "sigma_term_size_def"] >> res_tac >> simp[]
End

(* aux for 12.10-c2: the term return *)
Definition c1210_ret_def:
  c1210_ret = MM_tm (TConst DS_pDK DS_return)
End

(* aux for 12.10-c2: k := return substituted into terms is a homomorphism T_DSIG(X) -> T_DSIG(X without k) *)
Theorem fagt_12_10_c2_aux_wf:
  !t. wf_term dsig mm_X t ==>
      wf_term dsig c1210_Xk (c1210_tsub t) /\ term_sort (c1210_tsub t) = term_sort t
Proof
  Induct_on `t`
  >- (rw[c1210_tsub_def, wf_term_def, term_sort_def, c1210_Xk_def] >>
      gvs[mm_X_def, dsig_def] >> Cases_on `s` >> gvs[] >> Cases_on `v` >> gvs[])
  >- simp[c1210_tsub_def, wf_term_def, term_sort_def]
  >> rpt gen_tac >> strip_tac >> strip_tac >>
  `!x. MEM x l ==> wf_term dsig c1210_Xk (c1210_tsub x) /\ term_sort (c1210_tsub x) = term_sort x` by
    (rpt gen_tac >> strip_tac >> fs[wf_term_def, EVERY_MEM]) >>
  fs[c1210_tsub_def, wf_term_def, term_sort_def] >>
  qexists_tac `w` >> simp[EVERY_MAP, EL_MAP] >> fs[EVERY_MEM] >> rpt strip_tac >>
  `i < LENGTH l` by fs[] >> `MEM (EL i l) l` by metis_tac[MEM_EL] >> metis_tac[]
QED

(* aux for 12.10-c2: terms without k are fixed by the substitution *)
Theorem fagt_12_10_c2_aux_fix:
  !t. wf_term dsig c1210_Xk t ==> wf_term dsig mm_X t /\ c1210_tsub t = t
Proof
  Induct_on `t`
  >- rw[c1210_tsub_def, wf_term_def, c1210_Xk_def]
  >- simp[c1210_tsub_def, wf_term_def]
  >> rpt strip_tac >> fs[c1210_tsub_def, wf_term_def] >>
  `!x. MEM x l ==> wf_term dsig mm_X x /\ c1210_tsub x = x` by
    (rpt strip_tac >> fs[EVERY_MEM]) >>
  TRY (qexists_tac `w` >> fs[EVERY_MEM] >> NO_TAC) >>
  irule LIST_EQ >> simp[EL_MAP] >> metis_tac[MEM_EL]
QED

(* aux for 12.10-c2: the substitution as a homomorphism of DSIG-algebras *)
Theorem fagt_12_10_c2_aux_hom:
  is_hom dsig (term_alg dsig mm_X) (term_alg dsig c1210_Xk)
    (\s t. if t IN fagt_B_13 dsig mm_X s then c1210_tsub t else ARB)
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `is_alg dsig (term_alg dsig mm_X) /\ is_alg dsig (term_alg dsig c1210_Xk)` by
    simp[fagt_B_16_aux_alg] >>
  simp[fagt_B_8_def, fagt_B_16_aux_car] >> rpt conj_tac
  >- (rpt gen_tac >> simp[fagt_B_13_def] >> metis_tac[fagt_12_10_c2_aux_wf])
  >> rpt gen_tac >> strip_tac >>
  `!i. i < LENGTH w ==> c1210_tsub (EL i args) IN fagt_B_13 dsig c1210_Xk (EL i w)` by
    (rpt strip_tac >> res_tac >> fs[fagt_B_13_def] >> metis_tac[fagt_12_10_c2_aux_wf]) >>
  `GENLIST (\i. if EL i args IN fagt_B_13 dsig mm_X (EL i w) then c1210_tsub (EL i args) else ARB)
     (LENGTH w) = MAP c1210_tsub args` by
    (irule LIST_EQ >> simp[EL_MAP]) >>
  simp[] >>
  `(term_alg dsig c1210_Xk).opfn op (MAP c1210_tsub args) =
     if MAP c1210_tsub args = [] then TConst s op else TOp s op (MAP c1210_tsub args)` by
    (qspecl_then [`dsig`,`c1210_Xk`,`op`,`w`,`s`,`MAP c1210_tsub args`] mp_tac
       fagt_B_16_aux_opfn >> simp[EL_MAP]) >>
  `(term_alg dsig mm_X).opfn op args = if args = [] then TConst s op else TOp s op args` by
    (qspecl_then [`dsig`,`mm_X`,`op`,`w`,`s`,`args`] mp_tac fagt_B_16_aux_opfn >> simp[]) >>
  `(term_alg dsig mm_X).opfn op args IN fagt_B_13 dsig mm_X s` by
    (fs[fagt_B_7_def, fagt_B_16_aux_car] >> metis_tac[]) >>
  Cases_on `args` >> gvs[c1210_tsub_def]
QED

(* aux for 12.10-c2: the substitution on mm_el *)
Definition c1210_sub_def:
  c1210_sub x = MM_tm (c1210_tsub (mm_untm x))
End

(* aux for 12.10-c2: carriers of c1210_Tk *)
Theorem fagt_12_10_c2_aux_car:
  (!s. c1210_Tk.carrier (MM_sort s) = IMAGE MM_tm ((term_alg dsig c1210_Xk).carrier s)) /\
  (!x. (!s. x <> MM_sort s) ==> c1210_Tk.carrier x = {})
Proof
  simp[c1210_Tk_def, mm_lift_def, mm_lcar_def] >> rpt strip_tac >> Cases_on `x` >> fs[]
QED

(* aux for 12.10-c2: c1210_Tk is an algebra with disjoint data carriers, and k := return is a homomorphism into it *)
Theorem fagt_12_10_c2_aux_alg:
  is_alg mm_sig c1210_Tk /\
  (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
           DISJOINT (c1210_Tk.carrier s1) (c1210_Tk.carrier s2)) /\
  is_hom mm_sig mm_T c1210_Tk (\s x. if x IN mm_T.carrier s then c1210_sub x else ARB)
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  rpt conj_tac
  >- (simp[c1210_Tk_def] >> irule fagt_9_6_u1_aux_lift >>
      simp[fagt_B_16_aux_alg, mm_untm_def])
  >- (simp[mm_SD_def, PULL_EXISTS, fagt_12_10_c2_aux_car] >>
      simp[DISJOINT_DEF, EXTENSION, PULL_EXISTS, fagt_B_15_def, fagt_B_13_def] >>
      rpt strip_tac >> CCONTR_TAC >> gvs[])
  >> simp[mm_T_def, c1210_Tk_def] >> irule fagt_9_15_c1_aux_lifthom >>
  simp[mm_untm_def, c1210_sub_def] >>
  qexists_tac `\s t. if t IN fagt_B_13 dsig mm_X s then c1210_tsub t else ARB` >>
  simp[fagt_12_10_c2_aux_hom, fagt_B_16_aux_car]
QED

(* aux for 12.10-c2: the substitution maps the carriers of mm_T onto those of c1210_Tk *)
Theorem fagt_12_10_c2_aux_surj:
  !s. SURJ (\x. if x IN mm_T.carrier s then c1210_sub x else ARB)
        (mm_T.carrier s) (c1210_Tk.carrier s)
Proof
  gen_tac >> Cases_on `?s0. s = MM_sort s0`
  >- (gvs[] >>
      simp[SURJ_DEF, fagt_9_6_u1_aux_car, fagt_12_10_c2_aux_car, PULL_EXISTS,
           fagt_B_16_aux_car, c1210_sub_def, mm_untm_def] >>
      simp[fagt_B_13_def] >> rpt strip_tac >>
      metis_tac[fagt_12_10_c2_aux_wf, fagt_12_10_c2_aux_fix])
  >> `!s0. s <> MM_sort s0` by metis_tac[] >>
  simp[SURJ_DEF, fagt_9_6_u1_aux_car, fagt_12_10_c2_aux_car]
QED

(* aux for 12.10-c2: the terms on the new attributes lie in the carriers *)
Theorem fagt_12_10_c2_aux_terms:
  c1210_ret IN mm_T.carrier (MM_sort DS_pDK) /\
  c1210_ret IN c1210_Tk.carrier (MM_sort DS_pDK) /\
  mm_n1 IN c1210_Tk.carrier (MM_sort DS_nat) /\
  mm_vp IN c1210_Tk.carrier (MM_sort DS_string)
Proof
  simp[fagt_9_6_u1_aux_car, fagt_12_10_c2_aux_car, fagt_B_15_def, fagt_B_13_def,
       c1210_ret_def, mm_n1_def, mm_vp_def] >>
  simp[wf_term_def, term_sort_def, mm_X_def, c1210_Xk_def, dsig_def] >>
  qexists_tac `[DS_nat; DS_nat]` >> simp[] >> conj_tac
  >- (Cases >> simp[term_sort_def] >> Cases_on `n` >> simp[term_sort_def])
  >> qexists_tac `[DS_nat]` >> simp[term_sort_def]
QED

(* aux for 12.10-c2: a morphism out of an mm_gr graph given on items and data *)
Definition c1210_mor_def:
  c1210_mor (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (fV : mm_el -> mm_el) (fE : mm_el -> mm_el) (fNA : mm_el -> mm_el)
            (fEA : mm_el -> mm_el) (dv : mm_el -> mm_el) =
    (<| fVG := (\v. if v IN G.VG then fV v else ARB) ;
        fVD := (\x. if x IN G.VD then dv x else ARB) ;
        fEG := (\e. if e IN G.EG then fE e else ARB) ;
        fENA := (\e. if e IN G.ENA then fNA e else ARB) ;
        fEEA := (\e. if e IN G.EEA then fEA e else ARB) |>,
     (\s x. if x IN A.carrier s then dv x else ARB))
End

(* aux for 12.10-c2: c1210_mor between mm_gr graphs is a morphism of typed attributed graphs *)
Theorem fagt_12_10_c2_aux_mor:
  !A B sG tG sNA tNA sEA tEA ty V E NA EA sG' tG' sNA' tNA' sEA' tEA' ty' V' E' NA' EA'
     fV fE fNA fEA dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
    mm_ok B (sG',tG',sNA',tNA',sEA',tEA') ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> fV v IN V' /\ mm_fn ty' (fV v) = mm_fn ty v) /\
    (!e. e IN E ==> fE e IN E' /\ mm_fn ty' (fE e) = mm_fn ty e /\
         mm_fn sG' (fE e) = fV (mm_fn sG e) /\ mm_fn tG' (fE e) = fV (mm_fn tG e)) /\
    (!e. e IN NA ==> fNA e IN NA' /\ mm_fn ty' (fNA e) = mm_fn ty e /\
         mm_fn sNA' (fNA e) = fV (mm_fn sNA e) /\ mm_fn tNA' (fNA e) = dv (mm_fn tNA e)) /\
    (!e. e IN EA ==> fEA e IN EA' /\ mm_fn ty' (fEA e) = mm_fn ty e /\
         mm_fn sEA' (fEA e) = fE (mm_fn sEA e) /\ mm_fn tEA' (fEA e) = dv (mm_fn tEA e)) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
      (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B)
      (mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
      (c1210_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA) fV fE fNA fEA dv)
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A),
    mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
    mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c1210_mor_def] >> simp[mm_gr_def] >> fs[mm_ok_def] >>
          simp[PULL_EXISTS] >> rpt strip_tac >> rw[] >>
          TRY (qexists_tac `x` >> simp[] >> NO_TAC) >> metis_tac[])
      >- simp[c1210_mor_def]
      >> simp[c1210_mor_def, mm_gr_def, PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
  >> simp[c1210_mor_def, mm_ty_def, egmor_comp_def, FUN_EQ_THM] >> fs[mm_gr_def, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 12.10-c2: k := return on the terms used *)
Theorem fagt_12_10_c2_aux_subv:
  c1210_sub mm_n1 = mm_n1 /\ c1210_sub mm_vp = mm_vp /\ c1210_sub mm_vk = c1210_ret /\
  c1210_sub c1210_ret = c1210_ret
Proof
  simp[c1210_sub_def, mm_n1_def, mm_vp_def, mm_vk_def, c1210_ret_def, mm_untm_def,
       c1210_tsub_def]
QED

(* aux for 12.10-c2: source and target maps of T_1 = R + C glued at the Method node; C has Parameter nodes 21, 22, param edges 23, 24, kind attributes 25, 26 *)
Definition c1210_F1_def:
  c1210_F1 =
    ([(MM_it 5,MM_it 1); (MM_it 6,MM_it 3); (MM_it 23,MM_it 1); (MM_it 24,MM_it 1)],
     [(MM_it 5,MM_it 3); (MM_it 6,MM_it 2); (MM_it 23,MM_it 21); (MM_it 24,MM_it 22)],
     [(MM_it 7,MM_it 1); (MM_it 8,MM_it 3); (MM_it 9,MM_it 3); (MM_it 25,MM_it 21);
      (MM_it 26,MM_it 22)],
     [(MM_it 7,mm_n1); (MM_it 8,mm_vp); (MM_it 9,mm_vk); (MM_it 25,c1210_ret);
      (MM_it 26,c1210_ret)],
     [(MM_it 10,MM_it 5)],
     [(MM_it 10,mm_n1)])
End

(* aux for 12.10-c2: the types of the items of T_1 *)
Definition c1210_typ_def:
  c1210_typ = mm_addParameter_typ ++
    [(MM_it 21,MM_vg T_Parameter); (MM_it 22,MM_vg T_Parameter); (MM_it 23,MM_eg T_param);
     (MM_it 24,MM_eg T_param); (MM_it 25,MM_ena T_kind); (MM_it 26,MM_ena T_kind)]
End

(* aux for 12.10-c2: the graph of C, Method 1 with param edges to Parameter nodes 21, 22 of kind return *)
Definition c1210_CG_def:
  c1210_CG = mm_gr mm_T c1210_F1 {MM_it 1; MM_it 21; MM_it 22} {MM_it 23; MM_it 24}
               {MM_it 25; MM_it 26} {}
End

(* aux for 12.10-c2 *)
Definition c1210_C_def:
  c1210_C = ((c1210_CG, mm_T), mm_ty mm_T c1210_typ c1210_CG)
End

(* aux for 12.10-c2: the graph of T_1 *)
Definition c1210_T1G_def:
  c1210_T1G = mm_gr mm_T c1210_F1 {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22}
                {MM_it 5; MM_it 6; MM_it 23; MM_it 24}
                {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26} {MM_it 10}
End

(* aux for 12.10-c2 *)
Definition c1210_T1_def:
  c1210_T1 = ((c1210_T1G, mm_T), mm_ty mm_T c1210_typ c1210_T1G)
End

(* aux for 12.10-c2: a : P -> C, t : R -> T_1, q : C -> T_1, the inclusions *)
Definition c1210_a_def:
  c1210_a = (c1210_P, (c1210_mor mm_T c1210_PG (\x. x) (\x. x) (\x. x) (\x. x) (\x. x), c1210_C))
End

(* aux for 12.10-c2 *)
Definition c1210_t_def:
  c1210_t = (c1210_R,
             (c1210_mor mm_T mm_addParameter_R (\x. x) (\x. x) (\x. x) (\x. x) (\x. x), c1210_T1))
End

(* aux for 12.10-c2 *)
Definition c1210_q_def:
  c1210_q = (c1210_C, (c1210_mor mm_T c1210_CG (\x. x) (\x. x) (\x. x) (\x. x) (\x. x), c1210_T1))
End

(* aux for 12.10-c2: t_1i on items: T_12, T_14, T_16 send Parameter 3 to 21, T_13, T_15 to 22; T_12..T_15 merge the param edges; T_12, T_13 merge the kind attributes *)
Definition c1210_rn_def:
  c1210_rn (i : num) (x : mm_el) =
    if x = MM_it 3 /\ (i = 2 \/ i = 4 \/ i = 6) then MM_it 21
    else if x = MM_it 3 /\ (i = 3 \/ i = 5) then MM_it 22
    else if x = MM_it 5 /\ (i = 2 \/ i = 4) then MM_it 23
    else if x = MM_it 5 /\ (i = 3 \/ i = 5) then MM_it 24
    else if x = MM_it 9 /\ i = 2 then MM_it 25
    else if x = MM_it 9 /\ i = 3 then MM_it 26
    else x
End

(* aux for 12.10-c2: t_1i on data, k := return for T_12, T_13, else the identity *)
Definition c1210_dv_def:
  c1210_dv (i : num) = if i = 2 \/ i = 3 then c1210_sub else (\x : mm_el. x)
End

(* aux for 12.10-c2: the data part of T_1i *)
Definition c1210_alg_def:
  c1210_alg (i : num) = if i = 2 \/ i = 3 then c1210_Tk else mm_T
End

(* aux for 12.10-c2: source and target maps of T_1i, those of T_1 moved along t_1i *)
Definition c1210_Fi_def:
  c1210_Fi i =
    (MAP (\(e,v). (c1210_rn i e, c1210_rn i v)) (FST c1210_F1),
     MAP (\(e,v). (c1210_rn i e, c1210_rn i v)) (FST (SND c1210_F1)),
     MAP (\(e,v). (c1210_rn i e, c1210_rn i v)) (FST (SND (SND c1210_F1))),
     MAP (\(e,d). (c1210_rn i e, c1210_dv i d)) (FST (SND (SND (SND c1210_F1)))),
     MAP (\(e,v). (c1210_rn i e, c1210_rn i v)) (FST (SND (SND (SND (SND c1210_F1))))),
     MAP (\(e,d). (c1210_rn i e, c1210_dv i d)) (SND (SND (SND (SND (SND c1210_F1))))))
End

(* aux for 12.10-c2: the types of T_1i *)
Definition c1210_tyi_def:
  c1210_tyi i = MAP (\(x,t). (c1210_rn i x, t)) c1210_typ
End

(* aux for 12.10-c2: the graph of T_1i *)
Definition c1210_TiG_def:
  c1210_TiG i =
    mm_gr (c1210_alg i) (c1210_Fi i)
      (IMAGE (c1210_rn i) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn i) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn i) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn i) {MM_it 10})
End

(* aux for 12.10-c2 *)
Definition c1210_Ti_def:
  c1210_Ti i = ((c1210_TiG i, c1210_alg i), mm_ty (c1210_alg i) (c1210_tyi i) (c1210_TiG i))
End

(* aux for 12.10-c2: t_1i : T_1 -> T_1i *)
Definition c1210_ti_def:
  c1210_ti i =
    (c1210_T1, (c1210_mor mm_T c1210_T1G (c1210_rn i) (c1210_rn i) (c1210_rn i) (c1210_rn i)
                  (c1210_dv i), c1210_Ti i))
End

(* aux for 12.10-c2: the side conditions of mm_gr for C, T_1 and the T_1i *)
Theorem fagt_12_10_c2_aux_ok:
  mm_ok mm_T c1210_F1 c1210_typ {MM_it 1; MM_it 21; MM_it 22} {MM_it 23; MM_it 24}
    {MM_it 25; MM_it 26} {} /\
  mm_ok mm_T c1210_F1 c1210_typ {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22}
    {MM_it 5; MM_it 6; MM_it 23; MM_it 24} {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26}
    {MM_it 10} /\
  !i. 1 <= i /\ i <= 6 ==>
    mm_ok (c1210_alg i) (c1210_Fi i) (c1210_tyi i)
      (IMAGE (c1210_rn i) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn i) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn i) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn i) {MM_it 10})
Proof
  rpt conj_tac
  >- simp[c1210_F1_def, c1210_typ_def, mm_addParameter_typ_def, mm_ok_def, mm_fn_def,
          mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, fagt_12_10_c2_aux_terms,
          DISJ_IMP_THM, FORALL_AND_THM]
  >- simp[c1210_F1_def, c1210_typ_def, mm_addParameter_typ_def, mm_ok_def, mm_fn_def,
          mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, fagt_12_10_c2_aux_terms,
          DISJ_IMP_THM, FORALL_AND_THM]
  >> rpt strip_tac >>
  `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6` by decide_tac >>
  gvs[] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, c1210_alg_def, fagt_12_10_c2_aux_subv,
       mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
       fagt_12_10_c2_aux_terms, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 12.10-c2: fagt_12_10_c2_aux_mor with the maps of the graphs as one tuple *)
Theorem fagt_12_10_c2_aux_morF:
  !A B Fm ty V E NA EA Fm' ty' V' E' NA' EA' fV fE fNA fEA dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A Fm ty V E NA EA /\ mm_ok B Fm' ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> fV v IN V' /\ mm_fn ty' (fV v) = mm_fn ty v) /\
    (!e. e IN E ==> fE e IN E' /\ mm_fn ty' (fE e) = mm_fn ty e /\
         mm_fn (FST Fm') (fE e) = fV (mm_fn (FST Fm) e) /\
         mm_fn (FST (SND Fm')) (fE e) = fV (mm_fn (FST (SND Fm)) e)) /\
    (!e. e IN NA ==> fNA e IN NA' /\ mm_fn ty' (fNA e) = mm_fn ty e /\
         mm_fn (FST (SND (SND Fm'))) (fNA e) = fV (mm_fn (FST (SND (SND Fm))) e) /\
         mm_fn (FST (SND (SND (SND Fm')))) (fNA e) = dv (mm_fn (FST (SND (SND (SND Fm)))) e)) /\
    (!e. e IN EA ==> fEA e IN EA' /\ mm_fn ty' (fEA e) = mm_fn ty e /\
         mm_fn (FST (SND (SND (SND (SND Fm'))))) (fEA e) =
           fE (mm_fn (FST (SND (SND (SND (SND Fm))))) e) /\
         mm_fn (SND (SND (SND (SND (SND Fm'))))) (fEA e) =
           dv (mm_fn (SND (SND (SND (SND (SND Fm))))) e)) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A Fm V E NA EA, A) (mm_ty A ty (mm_gr A Fm V E NA EA))
      (mm_gr B Fm' V' E' NA' EA', B) (mm_ty B ty' (mm_gr B Fm' V' E' NA' EA'))
      (c1210_mor A (mm_gr A Fm V E NA EA) fV fE fNA fEA dv)
Proof
  rpt gen_tac >> PairCases_on `Fm` >> PairCases_on `Fm'` >> strip_tac >>
  irule fagt_12_10_c2_aux_mor >> fs[]
QED

(* aux for 12.10-c2: C, T_1 and the T_1i are objects *)
Theorem fagt_12_10_c2_aux_objs:
  c1210_C IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1210_T1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  !i. 1 <= i /\ i <= 6 ==> c1210_Ti i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c2_aux_alg >>
  rpt conj_tac
  >- (simp[c1210_C_def, c1210_CG_def] >> irule fagt_9_6_u1_aux_obj >>
      simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj])
  >- (simp[c1210_T1_def, c1210_T1G_def] >> irule fagt_9_6_u1_aux_obj >>
      simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj])
  >> rpt strip_tac >> simp[c1210_Ti_def, c1210_TiG_def] >> irule fagt_9_6_u1_aux_obj >>
  `mm_ok (c1210_alg i) (c1210_Fi i) (c1210_tyi i)
      (IMAGE (c1210_rn i) {MM_it 1; MM_it 2; MM_it 3; MM_it 21; MM_it 22})
      (IMAGE (c1210_rn i) {MM_it 5; MM_it 6; MM_it 23; MM_it 24})
      (IMAGE (c1210_rn i) {MM_it 7; MM_it 8; MM_it 9; MM_it 25; MM_it 26})
      (IMAGE (c1210_rn i) {MM_it 10})` by metis_tac[] >>
  `is_alg mm_sig (c1210_alg i) /\
   !s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
           DISJOINT ((c1210_alg i).carrier s1) ((c1210_alg i).carrier s2)` by
    (Cases_on `i = 2 \/ i = 3` >> asm_simp_tac std_ss [c1210_alg_def] >>
     fs[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj]) >>
  fs[IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 12.10-c2: t_11 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor1:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 1, c1210_alg 1) (mm_ty (c1210_alg 1) (c1210_tyi 1) (c1210_TiG 1))
    (FST (SND (c1210_ti 1)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 1) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 1).carrier s1) ((c1210_alg 1).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 1) (\s x. if x IN mm_T.carrier s then c1210_dv 1 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: t_12 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor2:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 2, c1210_alg 2) (mm_ty (c1210_alg 2) (c1210_tyi 2) (c1210_TiG 2))
    (FST (SND (c1210_ti 2)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 2) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 2).carrier s1) ((c1210_alg 2).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 2) (\s x. if x IN mm_T.carrier s then c1210_dv 2 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: t_13 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor3:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 3, c1210_alg 3) (mm_ty (c1210_alg 3) (c1210_tyi 3) (c1210_TiG 3))
    (FST (SND (c1210_ti 3)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 3) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 3).carrier s1) ((c1210_alg 3).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 3) (\s x. if x IN mm_T.carrier s then c1210_dv 3 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: t_14 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor4:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 4, c1210_alg 4) (mm_ty (c1210_alg 4) (c1210_tyi 4) (c1210_TiG 4))
    (FST (SND (c1210_ti 4)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 4) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 4).carrier s1) ((c1210_alg 4).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 4) (\s x. if x IN mm_T.carrier s then c1210_dv 4 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: t_15 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor5:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 5, c1210_alg 5) (mm_ty (c1210_alg 5) (c1210_tyi 5) (c1210_TiG 5))
    (FST (SND (c1210_ti 5)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 5) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 5).carrier s1) ((c1210_alg 5).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 5) (\s x. if x IN mm_T.carrier s then c1210_dv 5 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: t_16 is a typed attributed graph morphism *)
Theorem fagt_12_10_c2_aux_tmor6:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
    (c1210_TiG 6, c1210_alg 6) (mm_ty (c1210_alg 6) (c1210_tyi 6) (c1210_TiG 6))
    (FST (SND (c1210_ti 6)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  simp[c1210_ti_def, c1210_T1G_def, c1210_TiG_def] >>
  irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
  `is_alg mm_sig (c1210_alg 6) /\
   (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
            DISJOINT ((c1210_alg 6).carrier s1) ((c1210_alg 6).carrier s2)) /\
   is_hom mm_sig mm_T (c1210_alg 6) (\s x. if x IN mm_T.carrier s then c1210_dv 6 x else ARB)` by
    (rw[c1210_alg_def, c1210_dv_def] >> fs[fagt_9_6_u1_aux_disj] >> gvs[]) >>
  simp[DISJ_IMP_THM, FORALL_AND_THM] >>
  simp[c1210_Fi_def, c1210_F1_def, c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def,
       c1210_rn_def, c1210_dv_def, fagt_12_10_c2_aux_subv, mm_fn_def]
QED

(* aux for 12.10-c2: a, t, q, t_1i as morphisms of typed attributed graphs *)
Theorem fagt_12_10_c2_aux_tmors:
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_PG, mm_T) (mm_ty mm_T mm_addParameter_typ c1210_PG)
    (c1210_CG, mm_T) (mm_ty mm_T c1210_typ c1210_CG) (FST (SND c1210_a)) /\
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (mm_addParameter_R, mm_T) mm_addParameter_tR
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G) (FST (SND c1210_t)) /\
  is_typed_attr_gmor mm_sig mm_SD I mm_TG
    (c1210_CG, mm_T) (mm_ty mm_T c1210_typ c1210_CG)
    (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G) (FST (SND c1210_q)) /\
  !i. 1 <= i /\ i <= 6 ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (c1210_T1G, mm_T) (mm_ty mm_T c1210_typ c1210_T1G)
      (c1210_TiG i, c1210_alg i) (mm_ty (c1210_alg i) (c1210_tyi i) (c1210_TiG i))
      (FST (SND (c1210_ti i)))
Proof
  assume_tac fagt_12_10_c2_aux_ok >> assume_tac fagt_12_10_c1_aux_ok >>
  assume_tac fagt_12_10_c2_aux_alg >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  rpt conj_tac
  >- (simp[c1210_a_def, c1210_PG_def, c1210_CG_def] >> irule fagt_12_10_c2_aux_morF >>
      fs[fagt_9_6_u1_aux_disj] >>
      simp[c1210_typ_def, mm_addParameter_typ_def, mm_fn_def])
  >- (simp[c1210_t_def, mm_addParameter_tR_def, mm_addParameter_R_def, c1210_T1G_def] >>
      irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
      simp[c1210_typ_def, mm_addParameter_typ_def, mm_fn_def, c1210_F1_def,
           mm_addParameter_F_def, DISJ_IMP_THM, FORALL_AND_THM])
  >- (simp[c1210_q_def, c1210_CG_def, c1210_T1G_def] >>
      irule fagt_12_10_c2_aux_morF >> fs[fagt_9_6_u1_aux_disj] >>
      simp[DISJ_IMP_THM, FORALL_AND_THM])
  >> rpt strip_tac >>
  `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6` by decide_tac >>
  gvs[fagt_12_10_c2_aux_tmor1, fagt_12_10_c2_aux_tmor2, fagt_12_10_c2_aux_tmor3,
      fagt_12_10_c2_aux_tmor4, fagt_12_10_c2_aux_tmor5, fagt_12_10_c2_aux_tmor6]
QED

(* aux for 12.10-c2: the union of B and C over their intersection is a pushout of sets of inclusions *)
Theorem fagt_12_10_c2_aux_spo:
  !A B C D (f : 'a -> 'a) g h k.
    A = B INTER C /\ D = B UNION C /\
    (!x. f x = if x IN A then x else ARB) /\ (!x. g x = if x IN A then x else ARB) /\
    (!x. h x = if x IN C then x else ARB) /\ (!x. k x = if x IN B then x else ARB) ==>
    spo A B C f g D h k
Proof
  rpt strip_tac >> irule fagt_2_25_c2_aux_spo >> rpt BasicProvers.VAR_EQ_TAC >>
  simp[] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 12.10-c2: the inverse of a map that is the identity on X is the identity on X *)
Theorem fagt_12_10_c2_aux_sinv:
  !X (f : 'a -> 'a) v. (!x. x IN X ==> f x = x) ==> v IN X ==> set_inv X X f v = v
Proof
  rw[set_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]
QED

(* aux for 12.10-c2: the inverse of the identity on a union of carriers, in the form simp leaves *)
Theorem fagt_12_10_c2_aux_sinv2:
  !(C : 'b -> 'a set) SD v.
    set_inv (BIGUNION (IMAGE C SD)) (BIGUNION (IMAGE C SD))
      (\v'. if ?s. v' IN s /\ ?x. s = C x /\ x IN SD then v' else ARB) v =
    if ?s. v IN s /\ ?x. s = C x /\ x IN SD then v else ARB
Proof
  rw[set_inv_def] >> fs[PULL_EXISTS] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]
QED

(* aux for 12.10-c2: the square P, R, C, T_1 is the componentwise pushout of Fact 8.12 *)
Theorem fagt_12_10_c2_aux_apo:
  apo (c1210_PG, mm_T) (mm_addParameter_R, mm_T) (c1210_CG, mm_T)
      (mm_inc mm_T c1210_PG) (FST (SND c1210_a)) (c1210_T1G, mm_T)
      (FST (SND c1210_q)) (FST (SND c1210_t))
Proof
  `!(X : mm_el set) v. set_inv X X (\v. if v IN X then v else ARB) v =
                       if v IN X then v else ARB` by
    (rw[set_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  `!s y. alg_inv mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB) s y =
         if y IN mm_T.carrier s then y else ARB` by
    (rw[alg_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  simp[apo_def, mm_inc_def, egmor_id_def, c1210_a_def, c1210_q_def, c1210_t_def,
       c1210_mor_def] >>
  rpt conj_tac >>
  TRY (irule fagt_12_10_c2_aux_spo >>
       simp[c1210_PG_def, c1210_CG_def, c1210_T1G_def, mm_addParameter_R_def, mm_gr_def,
            c1210_F1_def, mm_addParameter_F_def, EXTENSION] >> rw[] >> NO_TAC) >>
  TRY (simp[c1210_PG_def, c1210_CG_def, c1210_T1G_def, mm_addParameter_R_def, mm_gr_def,
            c1210_F1_def, mm_addParameter_F_def, FUN_EQ_THM] >> rw[] >> NO_TAC) >>
  simp[c1210_PG_def, c1210_CG_def, c1210_T1G_def, mm_addParameter_R_def, mm_gr_def,
       c1210_F1_def, mm_addParameter_F_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  `mm_n1 IN mm_T.carrier (MM_sort DS_nat) /\ mm_vp IN mm_T.carrier (MM_sort DS_string) /\
   mm_vk IN mm_T.carrier (MM_sort DS_pDK) /\ MM_sort DS_nat IN mm_SD /\
   MM_sort DS_string IN mm_SD /\ MM_sort DS_pDK IN mm_SD` by
    simp[fagt_9_6_u1_aux_terms, mm_SD_def, dsig_SD_def] >>
  rpt conj_tac >>
  TRY (irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> rpt gen_tac >> simp[EXISTS_UNIQUE_THM] >>
       rw[] >> gvs[RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >> NO_TAC) >>
  `!v sd. v IN mm_T.carrier sd /\ sd IN mm_SD ==>
          ?s. v IN s /\ ?x. s = mm_T.carrier x /\ x IN mm_SD` by metis_tac[] >>
  `(?s. mm_n1 IN s /\ ?x. s = mm_T.carrier x /\ x IN mm_SD) /\
   (?s. mm_vp IN s /\ ?x. s = mm_T.carrier x /\ x IN mm_SD) /\
   (?s. mm_vk IN s /\ ?x. s = mm_T.carrier x /\ x IN mm_SD)` by metis_tac[] >>
  simp[fagt_12_10_c2_aux_sinv2, PULL_EXISTS] >> simp[FUN_EQ_THM] >> rw[] >> fs[] >>
  fs[DISJ_EQ_IMP] >> res_tac >> fs[] >>
  metis_tac[fagt_12_10_c2_aux_terms]
QED

(* aux for 12.10-c2: T_1 with q and t is a pushout of a and p_1 *)
Theorem fagt_12_10_c2_aux_po:
  is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1210_P, c1210_R, c1210_C, c1210_T1)
    (c1210_p1, c1210_a) (c1210_q, c1210_t)
Proof
  assume_tac fagt_12_10_c2_aux_tmors >> assume_tac fagt_12_10_c2_aux_apo >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG (c1210_PG,mm_T) (mm_ty mm_T mm_addParameter_typ c1210_PG)
     (mm_addParameter_R,mm_T) mm_addParameter_tR (mm_inc mm_T c1210_PG)` by
    (qspecl_then [`mm_T`, `mm_addParameter_F`, `mm_addParameter_typ`, `{MM_it 1}`, `{}`, `{}`,
       `{}`, `{MM_it 1; MM_it 2; MM_it 3}`, `{MM_it 5; MM_it 6}`, `{MM_it 7; MM_it 8; MM_it 9}`,
       `{MM_it 10}`] mp_tac fagt_9_6_u1_aux_incl >>
     simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_12_10_c1_aux_ok] >>
     simp[c1210_PG_def, mm_addParameter_R_def, mm_addParameter_tR_def]) >>
  qspecl_then [`mm_sig`, `mm_SD`, `I`, `mm_TG`, `(c1210_PG,mm_T)`,
     `mm_ty mm_T mm_addParameter_typ c1210_PG`, `(mm_addParameter_R,mm_T)`, `mm_addParameter_tR`,
     `(c1210_CG,mm_T)`, `mm_ty mm_T c1210_typ c1210_CG`, `mm_inc mm_T c1210_PG`,
     `FST (SND c1210_a)`, `(c1210_T1G,mm_T)`, `FST (SND c1210_q)`, `FST (SND c1210_t)`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- fs[] >> strip_tac >>
  first_x_assum (qspec_then `mm_ty mm_T c1210_typ c1210_T1G` mp_tac) >>
  impl_tac >- fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  simp[c1210_P_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_p1_def, c1210_a_def,
       c1210_q_def, c1210_t_def]
QED

(* aux for 12.10-c2: AGraphs_ATG over the type graph of Ex 9.6 is a category *)
Theorem fagt_12_10_c2_aux_cat:
  is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)
Proof
  irule (cj 1 fagt_9_14_aux_adh) >> simp[fagt_9_6_u1_aux_norm]
QED

(* aux for 12.10-c2: a, t, q and the t_1i are morphisms of AGraphs_ATG *)
Theorem fagt_12_10_c2_aux_homs:
  c1210_a IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_P c1210_C /\
  c1210_t IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R c1210_T1 /\
  c1210_q IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C c1210_T1 /\
  !i. 1 <= i /\ i <= 6 ==>
      c1210_ti i IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti i)
Proof
  assume_tac fagt_12_10_c2_aux_tmors >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  rpt conj_tac
  >- (simp[c1210_a_def, c1210_P_def, c1210_C_def, fagt_4_11_c8_aux_hom] >> fs[c1210_a_def])
  >- (simp[c1210_t_def, c1210_R_def, c1210_T1_def, fagt_4_11_c8_aux_hom] >> fs[c1210_t_def])
  >- (simp[c1210_q_def, c1210_C_def, c1210_T1_def, fagt_4_11_c8_aux_hom] >> fs[c1210_q_def])
  >> rpt strip_tac >> res_tac >>
  simp[c1210_ti_def, c1210_Ti_def, c1210_T1_def, fagt_4_11_c8_aux_hom] >> fs[c1210_ti_def]
QED

(* aux for 12.10-c2: the t_1i are surjective, so in E_0 *)
Theorem fagt_12_10_c2_aux_E0:
  !i. 1 <= i /\ i <= 6 ==> c1210_ti i IN agE0 mm_sig mm_SD I mm_TG
Proof
  rpt strip_tac >> assume_tac fagt_12_10_c2_aux_homs >> res_tac >>
  simp[agE0_def] >> conj_tac
  >- fs[c1210_ti_def] >>
  simp[surj_amor_def, c1210_ti_def, c1210_T1_def, c1210_Ti_def, c1210_mor_def] >>
  `!s. SURJ (\x. if x IN mm_T.carrier s then c1210_dv i x else ARB) (mm_T.carrier s)
            ((c1210_alg i).carrier s)` by
    (rw[c1210_dv_def, c1210_alg_def, fagt_12_10_c2_aux_surj] >> simp[SURJ_DEF] >> metis_tac[]) >>
  simp[] >>
  `!X. SURJ (\x. if x IN BIGUNION (IMAGE mm_T.carrier mm_SD) then c1210_dv i x else ARB)
         (BIGUNION (IMAGE mm_T.carrier mm_SD)) (BIGUNION (IMAGE (c1210_alg i).carrier mm_SD))` by
    (fs[SURJ_DEF, PULL_EXISTS] >> rw[] >> metis_tac[]) >>
  `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6` by decide_tac >>
  gvs[c1210_T1G_def, c1210_TiG_def, c1210_Fi_def, c1210_F1_def, mm_gr_def] >>
  simp[SURJ_DEF, PULL_EXISTS, c1210_rn_def] >> rw[] >>
  simp[RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
  fs[SURJ_DEF] >> metis_tac[]
QED

(* aux for 12.10-c2: t_11 o t and t_11 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_1:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 1) (c1210_ti 1) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 1) (c1210_ti 1) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 1)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 1) (c1210_ti 1) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 1) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 1) (c1210_ti 1) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 1)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_12 o t and t_12 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_2:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 2) (c1210_ti 2) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 2) (c1210_ti 2) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 2)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 2) (c1210_ti 2) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 2) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 2) (c1210_ti 2) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 2)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_13 o t and t_13 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_3:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 3) (c1210_ti 3) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 3) (c1210_ti 3) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 3 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 3)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 3) (c1210_ti 3) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 3) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 3) (c1210_ti 3) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 3)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_14 o t and t_14 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_4:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 4) (c1210_ti 4) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 4) (c1210_ti 4) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 4 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 4)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 4) (c1210_ti 4) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 4) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 4) (c1210_ti 4) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 4)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_15 o t and t_15 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_5:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 5) (c1210_ti 5) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 5) (c1210_ti 5) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 5 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 5 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 5)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 5) (c1210_ti 5) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 5) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 5) (c1210_ti 5) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 5)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_16 o t and t_16 o q are in M'_2 *)
Theorem fagt_12_10_c2_aux_M2_6:
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 6) (c1210_ti 6) c1210_t
    IN agM2 mm_sig mm_SD I mm_TG /\
  (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 6) (c1210_ti 6) c1210_q
    IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_cat >>
  assume_tac fagt_12_10_c2_aux_objs >> assume_tac fagt_12_10_c1_aux_objs >>
  `c1210_Ti 6 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[] >>
  `c1210_ti 6 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_T1 (c1210_Ti 6)` by fs[] >>
  `(AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti 6) (c1210_ti 6) c1210_t
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R (c1210_Ti 6) /\
   (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti 6) (c1210_ti 6) c1210_q
     IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_C (c1210_Ti 6)` by
    metis_tac[fagt_2_10_def] >>
  `!X Y Z g f. (AGraphs_ATG mm_sig mm_SD I mm_TG).comp X Y Z g f =
     (X, ((AGraphs mm_sig mm_SD).comp (FST X) (FST Y) (FST Z) (FST (SND g)) (FST (SND f)), Z))` by
    simp[fagt_8_8_def, fagt_A_5_def] >>
  pop_assum (fn th => fs[th]) >>
  simp[agM2_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1210_ti_def, c1210_t_def, c1210_q_def, c1210_mor_def,
       mm_inc_def, egmor_id_def, c1210_R_def, c1210_C_def, c1210_T1_def, c1210_Ti_def,
       mm_addParameter_R_def, c1210_CG_def, c1210_T1G_def, c1210_TiG_def, mm_gr_def,
       mm_addParameter_F_def, c1210_F1_def, c1210_Fi_def] >>
  simp[INJ_DEF, c1210_rn_def] >> rw[] >> gvs[]
QED

(* aux for 12.10-c2: t_1i o t and t_1i o q are injective on graph items, so in M'_2 *)
Theorem fagt_12_10_c2_aux_M2:
  !i. 1 <= i /\ i <= 6 ==>
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_R c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_t
      IN agM2 mm_sig mm_SD I mm_TG /\
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp c1210_C c1210_T1 (c1210_Ti i) (c1210_ti i) c1210_q
      IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt strip_tac >>
  `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6` by decide_tac >>
  gvs[fagt_12_10_c2_aux_M2_1, fagt_12_10_c2_aux_M2_2, fagt_12_10_c2_aux_M2_3,
      fagt_12_10_c2_aux_M2_4, fagt_12_10_c2_aux_M2_5, fagt_12_10_c2_aux_M2_6]
QED

(* aux for 12.10-c2: the t_1i are quotients of the concrete pushout T_1 *)
Theorem fagt_12_10_c2_aux_quot:
  !i. 1 <= i /\ i <= 6 ==>
    (c1210_Ti i, c1210_ti i, c1210_ti i) IN
      acc_quotients (AGraphs_ATG mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
        c1210_R c1210_C c1210_T1 c1210_t c1210_q
Proof
  rpt strip_tac >> assume_tac fagt_12_10_c2_aux_homs >> assume_tac fagt_12_10_c2_aux_objs >>
  drule_all fagt_12_10_c2_aux_E0 >> drule_all fagt_12_10_c2_aux_M2 >>
  rpt strip_tac >> simp[acc_quotients_def] >> fs[] >>
  irule fagt_9_21_c3_aux_sepi >> simp[]
QED

(* aux for 12.10-c2: a quotient of one pushout object is one of an isomorphic pushout object, composed with the iso *)
Theorem fagt_12_10_c2_aux_qtr:
  !(C : ('o,'m) cat) Mp S0 Cc V0 V1 t q t' q' j U u.
    is_category C /\ iso C V1 V0 j /\ S0 IN C.obj /\ Cc IN C.obj /\
    t' IN C.hom S0 V1 /\ q' IN C.hom Cc V1 /\
    C.comp S0 V1 V0 j t' = t /\ C.comp Cc V1 V0 j q' = q /\
    (U,u,u) IN acc_quotients C Mp S0 Cc V0 t q ==>
    (U, C.comp V1 V0 U u j, C.comp V1 V0 U u j) IN acc_quotients C Mp S0 Cc V1 t' q'
Proof
  rpt gen_tac >> strip_tac >>
  fs[acc_quotients_def, fagt_A_9_def, fagt_A_12_epi_def] >>
  `C.comp V1 V0 U u j IN C.hom V1 U` by metis_tac[fagt_2_10_def] >>
  `C.comp S0 V1 U (C.comp V1 V0 U u j) t' = C.comp S0 V0 U u t` by
    (qpat_x_assum `_ = t` (SUBST1_TAC o SYM) >> metis_tac[fagt_2_10_def]) >>
  `C.comp Cc V1 U (C.comp V1 V0 U u j) q' = C.comp Cc V0 U u q` by
    (qpat_x_assum `_ = q` (SUBST1_TAC o SYM) >> metis_tac[fagt_2_10_def]) >>
  simp[] >> qx_genl_tac [`X`, `f`, `g`] >> strip_tac >>
  `!h. h IN C.hom U X ==>
       C.comp V0 U X h u = C.comp V0 V1 X (C.comp V1 U X h (C.comp V1 V0 U u j)) j'` by
    (rpt strip_tac >>
     `C.comp V0 U X h u IN C.hom V0 X` by metis_tac[fagt_2_10_def] >>
     `C.comp V1 U X h (C.comp V1 V0 U u j) = C.comp V1 V0 X (C.comp V0 U X h u) j` by
       metis_tac[fagt_2_10_def] >>
     `C.comp V0 V1 X (C.comp V1 V0 X (C.comp V0 U X h u) j) j' =
      C.comp V0 V0 X (C.comp V0 U X h u) (C.comp V0 V1 V0 j j')` by metis_tac[fagt_2_10_def] >>
     simp[] >> metis_tac[fagt_2_10_def]) >>
  `C.comp V0 U X f u = C.comp V0 U X g u` by metis_tac[] >>
  qpat_x_assum `!Cc f g. _ ==> f = g` irule >> simp[] >> metis_tac[]
QED

(* aux for 12.10-c2: the conjuncts of Acc(PC(a)) by Def 12.8, one per gluing *)
Definition c1210_body_def:
  c1210_body Mp =
    case agraph_acc mm_sig mm_SD I mm_TG Mp c1210_R (con_atom c1210_P c1210_C c1210_a) of
      acon_conj J k => k
    | _ => ARB
End

(* aux for 12.10-c2: acc_j, the conjunction over the gluings (S,s,p) with graph part S_1 (b = T: p(1) = s(1)) or S_2 (b = F) *)
Definition c1210_accj_def:
  c1210_accj Mp b =
    acon_conj
      (IMAGE INR {g | g IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P /\
                      (((FST (FST (SND (SND (SND g))))).fVG (MM_it 1) =
                        (FST (FST (SND (FST (SND g))))).fVG (MM_it 1)) <=> b)})
      (c1210_body Mp)
End

(* aux for 12.10-c2: Acc(PC(a)) is the conjunction of c1210_body over the gluings *)
Theorem fagt_12_10_c2_aux_unf:
  !Mp. agraph_acc mm_sig mm_SD I mm_TG Mp c1210_R (con_atom c1210_P c1210_C c1210_a) =
       acon_conj (IMAGE INR (agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P))
                 (c1210_body Mp)
Proof
  simp[c1210_body_def, fagt_12_8_def]
QED

(* aux for 12.10-c2: satisfaction of a body of Acc(PC(a)) does not depend on the index type *)
Theorem fagt_12_10_c2_aux_body:
  !Mp G m y z.
    ISR y /\ ISR z /\ OUTR y = OUTR z /\
    OUTR y IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P ==>
    (acon_sat (AGraphs_ATG mm_sig mm_SD I mm_TG) Mp c1210_R G m (c1210_body Mp y) <=>
     acon_sat (AGraphs_ATG mm_sig mm_SD I mm_TG) Mp c1210_R G m (c1210_body Mp z))
Proof
  rpt gen_tac >> Cases_on `y` >> Cases_on `z` >> simp[] >> rw[] >>
  simp[c1210_body_def, fagt_12_8_def] >>
  rw[cj 2 fagt_7_6_def, PULL_EXISTS] >> eq_tac >> rw[] >> metis_tac[]
QED

(* aux for 12.10-c2: Acc(not PC(a)) is equivalent to not (acc_1 and acc_2) *)
Theorem fagt_12_10_c2_aux_acc:
  !Mp. acon_equiv (AGraphs_ATG mm_sig mm_SD I mm_TG) Mp c1210_R
         (agraph_acc mm_sig mm_SD I mm_TG Mp c1210_R
            (con_neg (con_atom c1210_P c1210_C c1210_a)))
         (acon_neg (acon_conj {INL T; INL F}
            (\i. case i of INL b => c1210_accj Mp b | INR g => ARB)))
Proof
  gen_tac >>
  simp[acon_equiv_def] >> rpt strip_tac >>
  rewrite_tac[Once fagt_12_8_def] >> rewrite_tac[fagt_12_10_c2_aux_unf, cj 3 fagt_7_6_def] >>
  rewrite_tac[c1210_accj_def] >>
  simp[cj 4 fagt_7_6_def, PULL_EXISTS, DISJ_IMP_THM, FORALL_AND_THM] >>
  eq_tac >> rw[] >> fs[] >>
  metis_tac[fagt_12_10_c2_aux_body, sumTheory.ISR, sumTheory.OUTR]
QED

(* aux for 12.10-c2: what the t_1i identify on graph items *)
Theorem fagt_12_10_c2_aux_ids:
  let f i = FST (FST (SND (c1210_ti i))) in
    (f 2).fVG (MM_it 3) = (f 2).fVG (MM_it 21) /\ (f 2).fEG (MM_it 5) = (f 2).fEG (MM_it 23) /\
    (f 2).fENA (MM_it 9) = (f 2).fENA (MM_it 25) /\
    (f 3).fVG (MM_it 3) = (f 3).fVG (MM_it 22) /\ (f 3).fEG (MM_it 5) = (f 3).fEG (MM_it 24) /\
    (f 3).fENA (MM_it 9) = (f 3).fENA (MM_it 26) /\
    (f 4).fVG (MM_it 3) = (f 4).fVG (MM_it 21) /\ (f 4).fEG (MM_it 5) = (f 4).fEG (MM_it 23) /\
    (f 4).fENA (MM_it 9) <> (f 4).fENA (MM_it 25) /\
    (f 5).fVG (MM_it 3) = (f 5).fVG (MM_it 22) /\ (f 5).fEG (MM_it 5) = (f 5).fEG (MM_it 24) /\
    (f 5).fENA (MM_it 9) <> (f 5).fENA (MM_it 26) /\
    (f 6).fVG (MM_it 3) = (f 6).fVG (MM_it 21) /\ (f 6).fEG (MM_it 5) <> (f 6).fEG (MM_it 23)
Proof
  simp[c1210_ti_def, c1210_mor_def, c1210_T1G_def, mm_gr_def, c1210_F1_def, c1210_rn_def]
QED

(* aux for 12.10-c2: T_11 is T_1 and t_11 its identity *)
Theorem fagt_12_10_c2_aux_one:
  c1210_Ti 1 = c1210_T1 /\ c1210_ti 1 = (AGraphs_ATG mm_sig mm_SD I mm_TG).id c1210_T1
Proof
  `c1210_Fi 1 = c1210_F1` by
    simp[c1210_Fi_def, c1210_F1_def, c1210_rn_def, c1210_dv_def] >>
  `c1210_tyi 1 = c1210_typ` by
    simp[c1210_tyi_def, c1210_typ_def, mm_addParameter_typ_def, c1210_rn_def] >>
  `c1210_TiG 1 = c1210_T1G` by
    simp[c1210_TiG_def, c1210_T1G_def, c1210_alg_def, c1210_rn_def] >>
  `c1210_Ti 1 = c1210_T1` by simp[c1210_Ti_def, c1210_T1_def, c1210_alg_def] >>
  simp[c1210_ti_def, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1210_T1_def, c1210_mor_def,
       egmor_id_def, c1210_dv_def, c1210_rn_def] >>
  simp[FUN_EQ_THM, egmor_component_equality] >> rw[] >> fs[]
QED

(* Claim 12.10-c2 p245 l3 | deps: Def 12.8, Thm 12.9, 12.10-c1 | proof: own *)
Theorem fagt_12_10_c2:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG ; M2 = agM2 mm_sig mm_SD I mm_TG ;
      Tp = acc_po_T C c1210_P c1210_C c1210_a c1210_R c1210_p1 ;
      tp = acc_po_t C c1210_P c1210_C c1210_a c1210_R c1210_p1 ;
      qp = acc_po_q C c1210_P c1210_C c1210_a c1210_R c1210_p1 ;
      f i = FST (FST (SND (c1210_ti i))) in
  (!Mp. Mp = agM0 mm_sig mm_SD I mm_TG \/ Mp = M2 ==>
        acon_equiv C Mp c1210_R
          (agraph_acc mm_sig mm_SD I mm_TG Mp c1210_R
             (con_neg (con_atom c1210_P c1210_C c1210_a)))
          (acon_neg (acon_conj {INL T; INL F}
             (\i. case i of INL b => c1210_accj Mp b | INR g => ARB)))) /\
  is_pushout C (c1210_P,c1210_R,c1210_C,c1210_T1) (c1210_p1,c1210_a) (c1210_q,c1210_t) /\
  (?j. iso C Tp c1210_T1 j /\
       C.comp c1210_R Tp c1210_T1 j tp = c1210_t /\ C.comp c1210_C Tp c1210_T1 j qp = c1210_q /\
       !i. 1 <= i /\ i <= 6 ==>
           (c1210_Ti i, C.comp Tp c1210_T1 (c1210_Ti i) (c1210_ti i) j,
            C.comp Tp c1210_T1 (c1210_Ti i) (c1210_ti i) j) IN
             acc_quotients C M2 c1210_R c1210_C Tp tp qp) /\
  c1210_Ti 1 = c1210_T1 /\ c1210_ti 1 = C.id c1210_T1 /\
  (f 2).fVG (MM_it 3) = (f 2).fVG (MM_it 21) /\ (f 2).fEG (MM_it 5) = (f 2).fEG (MM_it 23) /\
  (f 2).fENA (MM_it 9) = (f 2).fENA (MM_it 25) /\
  (f 3).fVG (MM_it 3) = (f 3).fVG (MM_it 22) /\ (f 3).fEG (MM_it 5) = (f 3).fEG (MM_it 24) /\
  (f 3).fENA (MM_it 9) = (f 3).fENA (MM_it 26) /\
  (f 4).fVG (MM_it 3) = (f 4).fVG (MM_it 21) /\ (f 4).fEG (MM_it 5) = (f 4).fEG (MM_it 23) /\
  (f 4).fENA (MM_it 9) <> (f 4).fENA (MM_it 25) /\
  (f 5).fVG (MM_it 3) = (f 5).fVG (MM_it 22) /\ (f 5).fEG (MM_it 5) = (f 5).fEG (MM_it 24) /\
  (f 5).fENA (MM_it 9) <> (f 5).fENA (MM_it 26) /\
  (f 6).fVG (MM_it 3) = (f 6).fVG (MM_it 21) /\ (f 6).fEG (MM_it 5) <> (f 6).fEG (MM_it 23)
Proof
  assume_tac (SIMP_RULE std_ss [LET_THM] fagt_12_10_c2_aux_ids) >>
  assume_tac fagt_12_10_c2_aux_one >> assume_tac fagt_12_10_c2_aux_po >>
  assume_tac fagt_12_10_c2_aux_cat >>
  simp[fagt_12_10_c2_aux_acc] >>
  qabbrev_tac `C = AGraphs_ATG mm_sig mm_SD I mm_TG` >>
  qabbrev_tac `Tp = acc_po_T C c1210_P c1210_C c1210_a c1210_R c1210_p1` >>
  qabbrev_tac `tp = acc_po_t C c1210_P c1210_C c1210_a c1210_R c1210_p1` >>
  qabbrev_tac `qp = acc_po_q C c1210_P c1210_C c1210_a c1210_R c1210_p1` >>
  `is_pushout C (c1210_P,c1210_R,c1210_C,Tp) (c1210_p1,c1210_a) (qp,tp)` by
    (simp[Abbr`Tp`, Abbr`tp`, Abbr`qp`, acc_po_T_def, acc_po_t_def, acc_po_q_def,
          acc_po_def] >>
     SELECT_ELIM_TAC >> simp[] >> qexists_tac `(c1210_T1, c1210_t, c1210_q)` >> simp[]) >>
  qspecl_then [`C`, `c1210_P`, `c1210_R`, `c1210_C`, `Tp`, `c1210_T1`, `c1210_p1`, `c1210_a`,
               `qp`, `tp`, `c1210_q`, `c1210_t`] mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- simp[] >>
  simp[EXISTS_UNIQUE_THM] >> strip_tac >> qexists_tac `x` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt strip_tac >> irule fagt_12_10_c2_aux_qtr >> simp[] >>
  qpat_x_assum `(FST (FST (SND (c1210_ti 2)))).fVG _ = _ /\ _` kall_tac >>
  qpat_x_assum `is_pushout C (c1210_P,c1210_R,c1210_C,Tp) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qunabbrev_tac `C` >> irule fagt_12_10_c2_aux_quot >> simp[]
QED
