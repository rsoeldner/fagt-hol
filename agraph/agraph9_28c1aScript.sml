Theory agraph9_28c1a

Ancestors agraph9_24 agraph9_23 agraph9_5c1 agraph9_4 agraph10_16c3a agraph12_2c3 hlr5_20 hlr5_4 agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_15c1 agraph9_17u1 agraph9_6u1 agraph9_6u1a agraph9_1 agraph8_10 agraph4_11c8 agraph8_12 agraph8_9c2 agraph8_8 agraph8_7 agraph8_5c2 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 agraph8_6 agraph8_4 agraph8_1 catA_1 alist list pred_set relation

(* aux for 9.28-c1: a total injective coding of the terms over X+X as terms over X *)
Definition c928_enc_def:
  (c928_enc (TVar (s : dsig_sort) (INL v)) =
     (TOp s DS_a [TVar s v] : (dsig_op, dsig_sort, mm_var) sigma_term)) /\
  (c928_enc (TVar s (INR v)) = TOp s DS_a [TVar s v; TVar s v]) /\
  (c928_enc (TConst s op) = TConst s op) /\
  (c928_enc (TOp s op ts) = TOp s op (TConst s op :: MAP c928_enc ts))
Termination
  WF_REL_TAC `measure (sigma_term_size (K 0) (K 0) (K 0))` >> rpt strip_tac >>
  Induct_on `ts` >> rw[] >> fs[fetch "algB_1" "sigma_term_size_def"] >> res_tac >> simp[]
End

(* aux for 9.28-c1: the coding of a variable *)
Theorem fagt_9_28_c1_aux_encvar:
  !s x. c928_enc (TVar s x) =
        sum_CASE x (\v. TOp s DS_a [TVar s v]) (\v. TOp s DS_a [TVar s v; TVar s v])
Proof
  rpt gen_tac >> Cases_on `x` >> simp[c928_enc_def]
QED

(* aux for 9.28-c1: MAP of a function injective on the list's members *)
Theorem fagt_9_28_c1_aux_mapinj:
  !f l l'. (!x. MEM x l ==> !y. f x = f y ==> x = y) /\ MAP f l = MAP f l' ==> l = l'
Proof
  gen_tac >> Induct >> rpt strip_tac >> Cases_on `l'` >> fs[] >> metis_tac[]
QED

(* aux for 9.28-c1: the coding is injective *)
Theorem fagt_9_28_c1_aux_encinj:
  !t1 t2. c928_enc t1 = c928_enc t2 ==> t1 = t2
Proof
  Induct_on `t1` >> rpt strip_tac >> Cases_on `t2` >>
  gvs[c928_enc_def, fagt_9_28_c1_aux_encvar, AllCaseEqs()] >>
  metis_tac[fagt_9_28_c1_aux_mapinj]
QED

(* aux for 9.28-c1: the coding keeps the sort *)
Theorem fagt_9_28_c1_aux_encsort:
  !t. term_sort (c928_enc t) = term_sort t
Proof
  Cases >> simp[c928_enc_def, term_sort_def, fagt_9_28_c1_aux_encvar] >>
  TRY (CASE_TAC >> simp[term_sort_def])
QED

(* aux for 9.28-c1: decoding, the left inverse of the coding *)
Definition c928_dec_def:
  c928_dec (y : mm_el) = @t. MM_tm (c928_enc t) = y
End

(* aux for 9.28-c1 *)
Theorem fagt_9_28_c1_aux_decenc:
  !t. c928_dec (MM_tm (c928_enc t)) = t
Proof
  gen_tac >> simp[c928_dec_def] >> SELECT_ELIM_TAC >> metis_tac[fagt_9_28_c1_aux_encinj]
QED

(* aux for 9.28-c1: the copy of T_DSIG(X+X) in mm_el, the data algebra of E, C_1, C_2 *)
Definition c928_T_def:
  c928_T = mm_lift (MM_tm o c928_enc) c928_dec (term_alg dsig (varsum mm_X mm_X))
End

(* aux for 9.28-c1: carriers of c928_T *)
Theorem fagt_9_28_c1_aux_car:
  (!s. c928_T.carrier (MM_sort s) =
       IMAGE (MM_tm o c928_enc) ((term_alg dsig (varsum mm_X mm_X)).carrier s)) /\
  (!x. (!s. x <> MM_sort s) ==> c928_T.carrier x = {}) /\
  (!s t. MM_tm (c928_enc t) IN c928_T.carrier (MM_sort s) <=>
         t IN (term_alg dsig (varsum mm_X mm_X)).carrier s)
Proof
  simp[c928_T_def, mm_lift_def, mm_lcar_def] >> rpt strip_tac
  >- (Cases_on `x` >> fs[])
  >> metis_tac[fagt_9_28_c1_aux_encinj]
QED

(* aux for 9.28-c1: c928_T is an algebra with disjoint data carriers *)
Theorem fagt_9_28_c1_aux_alg:
  is_alg mm_sig c928_T /\
  (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
           DISJOINT (c928_T.carrier s1) (c928_T.carrier s2))
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >> conj_tac
  >- (simp[c928_T_def] >> irule fagt_9_6_u1_aux_lift >>
      simp[fagt_B_16_aux_alg, fagt_9_28_c1_aux_decenc])
  >> simp[mm_SD_def, PULL_EXISTS, fagt_9_28_c1_aux_car] >>
  simp[DISJOINT_DEF, EXTENSION, PULL_EXISTS, fagt_B_15_def, fagt_B_13_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >> imp_res_tac fagt_9_28_c1_aux_encinj >> gvs[]
QED

(* aux for 9.28-c1: the data map T(X) -> T(X+X) renaming each variable by inj *)
Definition c928_din_def:
  c928_din (inj : mm_var -> mm_var + mm_var) x =
    MM_tm (c928_enc (ext_asg (term_alg dsig (varsum mm_X mm_X)) (\s v. TVar s (inj v)) (mm_untm x)))
End

(* aux for 9.28-c1: the assignment of X+X in D: the first copy as in step 2, the second as in step 3 of Ex 9.6 *)
Definition c928_asg_def:
  c928_asg s (x : mm_var + mm_var) =
    case x of INL v => c915_asg s v | INR v => c96_asg 1 s v
End

(* aux for 9.28-c1: the data map of m, evaluation under c928_asg *)
Definition c928_dm_def:
  c928_dm x = MM_val (ext_asg fagt_8_5_c2 c928_asg (c928_dec x))
End

(* aux for 9.28-c1: the renamings are homomorphisms T(X) -> T(X+X) *)
Theorem fagt_9_28_c1_aux_dinhom:
  !inj. (!s v. v IN mm_X s ==> inj v IN varsum mm_X mm_X s) ==>
    is_hom mm_sig mm_T c928_T (\s x. if x IN mm_T.carrier s then c928_din inj x else ARB)
Proof
  rpt strip_tac >> `wf_sig dsig` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_tm o c928_enc`, `c928_dec`, `term_alg dsig mm_X`,
               `term_alg dsig (varsum mm_X mm_X)`,
               `b16_bar dsig mm_X (term_alg dsig (varsum mm_X mm_X)) (\s v. TVar s (inj v))`,
               `c928_din inj`] mp_tac fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM c928_T_def] >> disch_then irule >>
  simp[mm_untm_def, fagt_9_28_c1_aux_decenc] >> conj_tac
  >- (simp[c928_din_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[fagt_B_16_aux_alg] >>
  rpt strip_tac >> res_tac >> simp[fagt_B_16_aux_car, fagt_B_13_def, wf_term_def, term_sort_def] >>
  Cases_on `s` >> fs[mm_X_def, dsig_def]
QED

(* aux for 9.28-c1: the renamings by INL and INR *)
Theorem fagt_9_28_c1_aux_dinhoms:
  is_hom mm_sig mm_T c928_T (\s x. if x IN mm_T.carrier s then c928_din INL x else ARB) /\
  is_hom mm_sig mm_T c928_T (\s x. if x IN mm_T.carrier s then c928_din INR x else ARB)
Proof
  conj_tac >> irule fagt_9_28_c1_aux_dinhom >> simp[varsum_def]
QED

(* aux for 9.28-c1: evaluation under c928_asg is a homomorphism T(X+X) -> D *)
Theorem fagt_9_28_c1_aux_dmhom:
  is_hom mm_sig c928_T mm_D (\s x. if x IN c928_T.carrier s then c928_dm x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm o c928_enc`, `c928_dec`, `MM_val`, `mm_unval`,
               `term_alg dsig (varsum mm_X mm_X)`, `fagt_8_5_c2`,
               `b16_bar dsig (varsum mm_X mm_X) fagt_8_5_c2 c928_asg`, `c928_dm`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_D_def, GSYM c928_T_def] >> disch_then irule >>
  simp[mm_unval_def, fagt_9_28_c1_aux_decenc] >> conj_tac
  >- (simp[c928_dm_def, fagt_9_28_c1_aux_decenc, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[varsum_def, PULL_EXISTS] >> rpt strip_tac >>
  fs[mm_X_def, c928_asg_def, c96_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def]
QED

(* aux for 9.28-c1: the attribute values (n,2) and (ptype,1) of E *)
Definition c928_n2_def:
  c928_n2 = MM_tm (c928_enc (TVar DS_nat (INR MV_n)))
End

(* aux for 9.28-c1 *)
Definition c928_pt1_def:
  c928_pt1 = MM_tm (c928_enc (TVar DS_string (INL MV_ptype)))
End

(* aux for 9.28-c1: the values of the data maps on the attribute values *)
Theorem fagt_9_28_c1_aux_dval:
  c928_n2 IN c928_T.carrier (MM_sort DS_nat) /\
  c928_pt1 IN c928_T.carrier (MM_sort DS_string) /\
  c928_din INL mm_vptype = c928_pt1 /\ c928_din INR mm_vn = c928_n2 /\
  c928_dm c928_n2 = MM_val (V_nat 0) /\ c928_dm c928_pt1 = MM_val c915_nat
Proof
  simp[c928_n2_def, c928_pt1_def, cj 3 fagt_9_28_c1_aux_car, fagt_B_16_aux_car, fagt_B_13_def,
       wf_term_def, term_sort_def, varsum_def, mm_X_def, dsig_def, c928_din_def, mm_vptype_def,
       mm_vn_def, mm_untm_def, fagt_B_14_def, c928_dm_def, fagt_9_28_c1_aux_decenc,
       c928_asg_def, c96_asg_def, c915_asg_def]
QED

(* aux for 9.28-c1: maps of E, C_1, C_2: noOfPars edge 3 of node 1, cname edge 5 of node 4 *)
Definition c928_F_def:
  c928_F = ([], [], [(MM_it 3,MM_it 1); (MM_it 5,MM_it 4)],
            [(MM_it 3,c928_n2); (MM_it 5,c928_pt1)], [], [])
End

(* aux for 9.28-c1: E: 1:Method with noOfPars (n,2), 4:Class with cname (ptype,1) *)
Definition c928_E_def:
  c928_E = c1043_ob c928_T c928_F c96_ty {MM_it 1; MM_it 4} {} {MM_it 3; MM_it 5} {}
End

(* aux for 9.28-c1: C_1: the Method node with noOfPars (n,2) *)
Definition c928_C1_def:
  c928_C1 = c1043_ob c928_T c928_F c96_ty {MM_it 1} {} {MM_it 3} {}
End

(* aux for 9.28-c1: C_2: E without the noOfPars edge *)
Definition c928_C2_def:
  c928_C2 = c1043_ob c928_T c928_F c96_ty {MM_it 1; MM_it 4} {} {MM_it 5} {}
End

(* aux for 9.28-c1: e_1 : R_1 -> E, items as the comatch n_2 of Ex 9.6, data renamed by INL *)
Definition c928_e1_def:
  c928_e1 = (((mm_addClass_R,mm_T),mm_addClass_tR),
             (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) (c928_din INL),
              c928_E))
End

(* aux for 9.28-c1: e_2 : L_2 -> E, items as the match m_3 of Ex 9.6, data renamed by INR *)
Definition c928_e2_def:
  c928_e2 = (((mm_addParameter_L,mm_T),mm_addParameter_tL),
             (c1043_mor mm_T mm_addParameter_L
                (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                     else if e = MM_it 8 then MM_it 10 else MM_it 11)
                (\e. MM_it 12) (c928_din INR),
              c928_E))
End

(* aux for 9.28-c1: k_1 : K_1 -> C_1, from the empty graph, maps as in e_1 *)
Definition c928_k1_def:
  c928_k1 = (((mm_addClass_K,mm_T),mm_addClass_tK),
             (c1043_mor mm_T mm_addClass_K (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) (c928_din INL),
              c928_C1))
End

(* aux for 9.28-c1: f_1 : C_1 -> E, the inclusion *)
Definition c928_f1_def:
  c928_f1 = (c928_C1,
             (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1} {} {MM_it 3} {})
                (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c928_E))
End

(* aux for 9.28-c1: k_2 : K_2 -> C_2, the nodes as in e_2 *)
Definition c928_k2_def:
  c928_k2 = (((mm_addParameter_K,mm_T),mm_addParameter_tK),
             (c1043_mor mm_T mm_addParameter_K
                (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                     else if e = MM_it 8 then MM_it 10 else MM_it 11)
                (\e. MM_it 12) (c928_din INR), c928_C2))
End

(* aux for 9.28-c1: f_2 : C_2 -> E, the inclusion *)
Definition c928_f2_def:
  c928_f2 = (c928_C2,
             (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1; MM_it 4} {} {MM_it 5} {})
                (\v. v) (\e. e) (\e. e) (\e. e) (\x. x), c928_E))
End

(* aux for 9.28-c1: m : E -> AG_2, identity on items, evaluation on data *)
Definition c928_m_def:
  c928_m = (c928_E,
            (c1043_mor c928_T (mm_gr c928_T c928_F {MM_it 1; MM_it 4} {} {MM_it 3; MM_it 5} {})
               (\v. v) (\e. e) (\e. e) (\e. e) c928_dm, c96_AG2))
End

(* aux for 9.28-c1: unfolding for the side conditions *)
val c928_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def,
               c915_nat_def, fagt_9_6_u1_aux_disj, fagt_9_6_u1_aux_alg, c96_ty_def,
               mm_addClass_typ_def, mm_addParameter_typ_def, fagt_9_28_c1_aux_alg,
               fagt_9_28_c1_aux_dval, fagt_9_28_c1_aux_dinhoms, fagt_9_28_c1_aux_dmhom,
               DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.28-c1: E, C_1, C_2 are objects of AGraphs_ATG *)
Theorem fagt_9_28_c1_aux_objs:
  c928_E IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c928_C1 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c928_C2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  REWRITE_TAC[c928_E_def, c928_C1_def, c928_C2_def, c1043_ob_def] >>
  rpt conj_tac >> irule fagt_9_6_u1_aux_obj >> PURE_REWRITE_TAC[c928_F_def] >>
  simp c928_ss
QED

(* aux for 9.28-c1: e_1, e_2, k_1, f_1, k_2, f_2, m are morphisms of AGraphs_ATG *)
Theorem fagt_9_28_c1_aux_homs:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG in
  c928_e1 IN C.hom ((mm_addClass_R,mm_T),mm_addClass_tR) c928_E /\
  c928_e2 IN C.hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) c928_E /\
  c928_k1 IN C.hom ((mm_addClass_K,mm_T),mm_addClass_tK) c928_C1 /\
  c928_f1 IN C.hom c928_C1 c928_E /\
  c928_k2 IN C.hom ((mm_addParameter_K,mm_T),mm_addParameter_tK) c928_C2 /\
  c928_f2 IN C.hom c928_C2 c928_E /\
  c928_m IN C.hom c928_E c96_AG2
Proof
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC[c928_e1_def, c928_e2_def, c928_k1_def, c928_f1_def, c928_k2_def,
    c928_f2_def, c928_m_def, c928_E_def, c928_C1_def, c928_C2_def, c96_AG2_def, c1043_ob_def,
    mm_addClass_R_def, mm_addClass_K_def, mm_addClass_tR_def, mm_addClass_tK_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_tL_def,
    mm_addParameter_tK_def] >>
  ASM_SIMP_TAC bool_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
  PURE_REWRITE_TAC[c928_F_def, mm_addClass_F_def, mm_addParameter_F_def, c96_F_def] >>
  rpt conj_tac >> irule fagt_10_4_c3_aux_mor >> rpt conj_tac >>
  TRY (simp c928_ss >> NO_TAC) >>
  simp c928_ss >> rw[] >> TRY (irule fagt_8_12_aux_idhom) >> simp c928_ss
QED

(* aux for 9.28-c1: the componentwise pushout of 10.4-c3 over any data algebra Aa *)
Theorem fagt_9_28_c1_aux_apo:
  !(Aa : (mm_el, dsig_op, mm_el) alg) sGp tGp sNAp tNAp sEAp tEAp typ VK EK NAK EAK VR ER NAR EAR
     sGa tGa sNAa tNAa sEAa tEAa tya V E NA EA
     sGh tGh sNAh tNAh sEAh tEAh VH EH NAH EAH fV fE fNA fEA dv.
    is_alg mm_sig Aa /\ mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR ER NAR EAR /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR /\
    mm_ok Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) tya V E NA EA /\
    (!x y. x IN VR /\ y IN VR /\ fV x = fV y ==> x = y) /\
    (!x y. x IN ER /\ y IN ER /\ fE x = fE y ==> x = y) /\
    (!x y. x IN NAR /\ y IN NAR /\ fNA x = fNA y ==> x = y) /\
    (!x y. x IN EAR /\ y IN EAR /\ fEA x = fEA y ==> x = y) /\
    (!x. x IN VK ==> fV x IN V) /\ (!x. x IN VR /\ x NOTIN VK ==> fV x NOTIN V) /\
    (!x. x IN EK ==> fE x IN E) /\ (!x. x IN ER /\ x NOTIN EK ==> fE x NOTIN E) /\
    (!x. x IN NAK ==> fNA x IN NA) /\ (!x. x IN NAR /\ x NOTIN NAK ==> fNA x NOTIN NA) /\
    (!x. x IN EAK ==> fEA x IN EA) /\ (!x. x IN EAR /\ x NOTIN EAK ==> fEA x NOTIN EA) /\
    VH = V UNION IMAGE fV (VR DIFF VK) /\ EH = E UNION IMAGE fE (ER DIFF EK) /\
    NAH = NA UNION IMAGE fNA (NAR DIFF NAK) /\ EAH = EA UNION IMAGE fEA (EAR DIFF EAK) /\
    (!e. e IN ER ==> mm_fn sGh (fE e) = fV (mm_fn sGp e) /\ mm_fn tGh (fE e) = fV (mm_fn tGp e)) /\
    (!e. e IN NAR ==> mm_fn sNAh (fNA e) = fV (mm_fn sNAp e) /\
                      mm_fn tNAh (fNA e) = dv (mm_fn tNAp e)) /\
    (!e. e IN EAR ==> mm_fn sEAh (fEA e) = fE (mm_fn sEAp e) /\
                      mm_fn tEAh (fEA e) = dv (mm_fn tEAp e)) /\
    (!e. e IN E ==> mm_fn sGh e = mm_fn sGa e /\ mm_fn tGh e = mm_fn tGa e) /\
    (!e. e IN NA ==> mm_fn sNAh e = mm_fn sNAa e /\ mm_fn tNAh e = mm_fn tNAa e) /\
    (!e. e IN EA ==> mm_fn sEAh e = mm_fn sEAa e /\ mm_fn tEAh e = mm_fn tEAa e) ==>
    apo (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK, mm_T)
        (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR, mm_T)
        (mm_gr Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA, Aa)
        (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK) fV fE fNA fEA dv)
        (mm_gr Aa (sGh,tGh,sNAh,tNAh,sEAh,tEAh) VH EH NAH EAH, Aa)
        (c1043_mor Aa (mm_gr Aa (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA)
           (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR) fV fE fNA fEA dv)
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  `spo VK VR V (\x. if x IN VK then x else ARB) (\x. if x IN VK then fV x else ARB)
     (V UNION IMAGE fV (VR DIFF VK)) (\c. if c IN V then c else ARB)
     (\b. if b IN VR then fV b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EK ER E (\x. if x IN EK then x else ARB) (\x. if x IN EK then fE x else ARB)
     (E UNION IMAGE fE (ER DIFF EK)) (\c. if c IN E then c else ARB)
     (\b. if b IN ER then fE b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo NAK NAR NA (\x. if x IN NAK then x else ARB) (\x. if x IN NAK then fNA x else ARB)
     (NA UNION IMAGE fNA (NAR DIFF NAK)) (\c. if c IN NA then c else ARB)
     (\b. if b IN NAR then fNA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EAK EAR EA (\x. if x IN EAK then x else ARB) (\x. if x IN EAK then fEA x else ARB)
     (EA UNION IMAGE fEA (EAR DIFF EAK)) (\c. if c IN EA then c else ARB)
     (\b. if b IN EAR then fEA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `(!e. e IN ER ==> mm_fn sGp e IN VR /\ mm_fn tGp e IN VR) /\
   (!e. e IN NAR ==> mm_fn sNAp e IN VR /\
                     mm_fn tNAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD)) /\
   (!e. e IN EAR ==> mm_fn sEAp e IN ER /\
                     mm_fn tEAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_T _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E ==> mm_fn sGa e IN V /\ mm_fn tGa e IN V) /\
   (!e. e IN NA ==> mm_fn sNAa e IN V /\
                    mm_fn tNAa e IN BIGUNION (IMAGE Aa.carrier mm_SD)) /\
   (!e. e IN EA ==> mm_fn sEAa e IN E /\
                    mm_fn tEAa e IN BIGUNION (IMAGE Aa.carrier mm_SD))` by
    (qpat_x_assum `mm_ok Aa _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1043_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE Aa.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  TRY (simp_tac std_ss [FUN_EQ_THM] >>
       FIRST [MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv1, MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv2]) >>
  rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED

(* aux for 9.28-c1: a morphism of AGraphs_ATG has a typed attributed graph morphism as its middle part *)
Theorem fagt_9_28_c1_aux_gmor:
  !AG1 t1 AG2 t2 h.
    ((AG1,t1),(h,(AG2,t2))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (AG1,t1) (AG2,t2) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG AG1 t1 AG2 t2 h
Proof
  rpt strip_tac >> `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  gvs[fagt_4_11_c8_aux_hom]
QED

(* aux for 9.28-c1: the pushouts (1) K_1 -> R_1 -> E <- C_1 and (2) K_2 -> L_2 -> E <- C_2 *)
Theorem fagt_9_28_c1_aux_pos:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG in
  is_pushout C (((mm_addClass_K,mm_T),mm_addClass_tK), ((mm_addClass_R,mm_T),mm_addClass_tR),
                c928_C1, c928_E)
    ((((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_R,mm_T),mm_addClass_tR))),
     c928_k1) (c928_f1, c928_e1) /\
  is_pushout C (((mm_addParameter_K,mm_T),mm_addParameter_tK),
                ((mm_addParameter_L,mm_T),mm_addParameter_tL), c928_C2, c928_E)
    ((((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))), c928_k2)
    (c928_f2, c928_e2)
Proof
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_homs) >>
  mp_tac fagt_9_6_u1_aux_addClass >> mp_tac fagt_9_6_u1_aux_addParameter >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC[fagt_9_1_def, c928_e1_def, c928_e2_def, c928_k1_def, c928_f1_def,
    c928_k2_def, c928_f2_def, c928_m_def, c928_E_def, c928_C1_def, c928_C2_def, c1043_ob_def] >>
  ASM_SIMP_TAC std_ss [fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
  rpt strip_tac >> irule (cj 2 fagt_8_12_aux_typed) >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (fs[fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[] >> NO_TAC) >>
  PURE_REWRITE_TAC[mm_addClass_R_def, mm_addClass_K_def, mm_addClass_k_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_k_def] >>
  PURE_REWRITE_TAC[mm_addClass_F_def, mm_addParameter_F_def, c928_F_def] >>
  MATCH_MP_TAC fagt_9_28_c1_aux_apo >>
  FIRST [qexistsl_tac [`mm_addClass_typ`, `c96_ty`] >>
         simp c928_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC,
         qexistsl_tac [`mm_addParameter_typ`, `c96_ty`] >>
         simp c928_ss >> rw[EXTENSION] >> metis_tac[] >> NO_TAC]
QED

(* aux for 9.28-c1: renaming by inj, then evaluating under c928_asg, evaluates under c928_asg o inj *)
Theorem fagt_9_28_c1_aux_dmdin:
  !inj s x.
    (!s v. v IN mm_X s ==> inj v IN varsum mm_X mm_X s) /\ x IN mm_T.carrier s ==>
    c928_din inj x IN c928_T.carrier s /\
    c928_dm (c928_din inj x) =
      MM_val (ext_asg fagt_8_5_c2 (\s v. c928_asg s (inj v)) (mm_untm x))
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  `?s0 t. s = MM_sort s0 /\ x = MM_tm t /\ t IN fagt_B_13 dsig mm_X s0` by
    (Cases_on `?s0. s = MM_sort s0` >> gvs[fagt_9_6_u1_aux_car, fagt_B_16_aux_car] >>
     metis_tac[fagt_9_6_u1_aux_car, NOT_IN_EMPTY]) >>
  `is_alg dsig (term_alg dsig (varsum mm_X mm_X))` by simp[fagt_B_16_aux_alg] >>
  `!s v. v IN mm_X s ==> TVar s (inj v) IN fagt_B_13 dsig (varsum mm_X mm_X) s` by
    (rpt strip_tac >> simp[fagt_B_13_def, wf_term_def, term_sort_def] >>
     simp[dsig_def] >> rename1 `mm_X ss` >> Cases_on `ss` >> simp[]) >>
  `!s v. v IN varsum mm_X mm_X s ==> c928_asg s v IN fagt_8_5_c2.carrier s` by
    (Cases >> simp[varsum_def, PULL_EXISTS] >> rpt strip_tac >>
     fs[mm_X_def, c928_asg_def, c96_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
     rw[] >> simp[c915_add_def, c915_nat_def]) >>
  `ext_asg (term_alg dsig (varsum mm_X mm_X)) (\s v. TVar s (inj v)) t IN
     fagt_B_13 dsig (varsum mm_X mm_X) s0` by
    (`wf_term dsig mm_X t /\ term_sort t = s0` by fs[fagt_B_13_def] >>
     qspecl_then [`dsig`, `mm_X`, `term_alg dsig (varsum mm_X mm_X)`, `\s v. TVar s (inj v)`, `t`]
       mp_tac fagt_B_16_aux_ext_in >> simp[fagt_B_16_aux_car]) >>
  simp[c928_din_def, c928_dm_def, mm_untm_def, fagt_9_28_c1_aux_decenc,
       cj 3 fagt_9_28_c1_aux_car, fagt_B_16_aux_car] >>
  mp_tac (DISCH ``wf_sig dsig`` (ISPECL [``mm_X``, ``term_alg dsig (varsum mm_X mm_X)``,
    ``fagt_8_5_c2``, ``b16_bar dsig (varsum mm_X mm_X) fagt_8_5_c2 c928_asg``,
    ``\(ss:dsig_sort) vv. (TVar ss ((inj : mm_var -> mm_var + mm_var) vv) : (dsig_op, dsig_sort, mm_var + mm_var) sigma_term)``,
    ``\(ss:dsig_sort) vv. c928_asg ss ((inj : mm_var -> mm_var + mm_var) vv)``]
    (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (UNDISCH (ISPEC ``dsig`` fagt_B_16)))))))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac
  >- (simp[fagt_B_16_aux_car] >> conj_tac >- (irule fagt_B_16_aux_hom >> simp[]) >>
      rpt strip_tac >> simp[b16_bar_def, fagt_B_14_def])
  >> disch_then (qspecl_then [`s0`, `t`] mp_tac) >> simp[b16_bar_def]
QED

(* aux for 9.28-c1: m o e_1 = n_2 and m o e_2 = m_3, the comatch and match of Ex 9.6 *)
Theorem fagt_9_28_c1_aux_comps:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG in
  C.comp ((mm_addClass_R,mm_T),mm_addClass_tR) c928_E c96_AG2 c928_m c928_e1 =
    (((mm_addClass_R,mm_T),mm_addClass_tR),
     (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv, c96_AG2)) /\
  C.comp ((mm_addParameter_L,mm_T),mm_addParameter_tL) c928_E c96_AG2 c928_m c928_e2 =
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),
     (c1043_mor mm_T mm_addParameter_L
        (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
        (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
        (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
             else if e = MM_it 8 then MM_it 10 else MM_it 11)
        (\e. MM_it 12) (c96_dv 1), c96_AG2))
Proof
  `!s x. x IN mm_T.carrier s ==>
         c928_din INL x IN c928_T.carrier s /\ c928_dm (c928_din INL x) = c915_dv x /\
         c928_din INR x IN c928_T.carrier s /\ c928_dm (c928_din INR x) = c96_dv 1 x` by
    (rpt gen_tac >> strip_tac >>
     `(\s v. c928_asg s (INL v)) = c915_asg /\ (\s v. c928_asg s (INR v)) = c96_asg 1` by
       simp[FUN_EQ_THM, c928_asg_def] >>
     mp_tac (Q.SPECL [`INL`, `s`, `x`] fagt_9_28_c1_aux_dmdin) >>
     mp_tac (Q.SPECL [`INR`, `s`, `x`] fagt_9_28_c1_aux_dmdin) >>
     asm_simp_tac std_ss [varsum_def, IN_UNION, IN_IMAGE, c915_dv_def, c96_dv_def] >>
     metis_tac[]) >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  PURE_REWRITE_TAC[c928_m_def, c928_e1_def, c928_e2_def, c928_E_def, c96_AG2_def, c1043_ob_def,
                   fagt_4_11_c8_aux_comp, pairTheory.PAIR_EQ] >>
  PURE_REWRITE_TAC[mm_addClass_R_def, mm_addParameter_L_def, mm_addClass_F_def,
                   mm_addParameter_F_def, c928_F_def] >>
  simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, FUN_EQ_THM, fagt_9_15_c1_aux_gr,
       IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 9.28-c1: e_1, e_2 are jointly surjective, so (e_1,e_2) is in E'_2 *)
Theorem fagt_9_28_c1_aux_e2p:
  (c928_e1,c928_e2) IN agE2p mm_sig mm_SD I mm_TG
Proof
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_homs) >>
  PURE_REWRITE_TAC[c928_e1_def, c928_e2_def] >> strip_tac >>
  simp[agE2p_def] >>
  PURE_REWRITE_TAC[c928_E_def, c1043_ob_def, mm_addClass_R_def, mm_addParameter_L_def,
    c1043_mor_def, mm_addClass_F_def, mm_addParameter_F_def, c928_F_def] >>
  simp[f923_jsurj_def, fagt_9_15_c1_aux_gr] >> rw[] >>
  simp[EXISTS_OR_THM, RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR]
QED

(* aux for 9.28-c1: m is injective on graph nodes and all edges, so it is in M'_2 *)
Theorem fagt_9_28_c1_aux_m2:
  c928_m IN agM2 mm_sig mm_SD I mm_TG
Proof
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_homs) >>
  PURE_REWRITE_TAC[c928_m_def] >> strip_tac >>
  simp[agM2_def] >>
  PURE_REWRITE_TAC[c928_E_def, c96_AG2_def, c1043_ob_def, c1043_mor_def, c928_F_def, c96_F_def] >>
  simp[INJ_DEF, fagt_9_15_c1_aux_gr] >> rw[] >> simp[]
QED

(* aux for 9.28-c1: E with e_1, e_2 is an E-dependency relation of addClass and addParameter *)
Theorem fagt_9_28_c1_aux_dep:
  is_E_dependency_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
    (((mm_addClass_L,mm_T),mm_addClass_tL), ((mm_addClass_K,mm_T),mm_addClass_tK),
     ((mm_addClass_R,mm_T),mm_addClass_tR),
     (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_L,mm_T),mm_addClass_tL))),
     (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_R,mm_T),mm_addClass_tR))))
    (((mm_addParameter_L,mm_T),mm_addParameter_tL), ((mm_addParameter_K,mm_T),mm_addParameter_tK),
     ((mm_addParameter_R,mm_T),mm_addParameter_tR),
     (((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
     (((mm_addParameter_K,mm_T),mm_addParameter_tK),
      (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR))))
    c928_E c928_e1 c928_e2
Proof
  strip_assume_tac fagt_9_6_u1_aux_norm >>
  `is_typed_attr_gts mm_sig mm_SD I mm_TG mm_P` by
    (assume_tac fagt_9_6_u1_aux_grammar >> fs[fagt_9_6_u1_def, fagt_9_4_grammar_def]) >>
  mp_tac (ISPECL [``mm_sig``,``mm_SD``,``I : mm_el -> mm_el``,``mm_TG``,``mm_P``] fagt_9_5_c1) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `is_ahs _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_5_4_ahs_def]) >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_homs) >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_pos) >>
  rpt strip_tac >>
  PURE_REWRITE_TAC[fagt_9_24_def, fagt_5_20_def] >>
  rpt conj_tac >>
  TRY (qpat_x_assum `!L K R l r. _` irule >>
       simp[c95_prods_def, mm_P_def, mm_addClass_def, mm_addParameter_def] >> NO_TAC) >>
  TRY (simp[fagt_9_28_c1_aux_objs, fagt_9_28_c1_aux_e2p] >> NO_TAC) >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  FIRST [qexistsl_tac [`c928_C1`, `c928_k1`, `c928_f1`] >> simp[fagt_9_28_c1_aux_objs] >> NO_TAC,
         qexistsl_tac [`c928_C2`, `c928_k2`, `c928_f2`] >> simp[fagt_9_28_c1_aux_objs] >> NO_TAC]
QED
