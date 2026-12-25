Theory agraph9_15c1

Ancestors agraph9_14 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 hlr6_21c1 hlr4_27 graph2_2b graph2_2 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 graph2_3 catA_1 alist list pred_set relation

(* aux for 9.15-c1: a morphism out of an mm_gr graph with no edges, given on nodes, attribute edges and data *)
Definition c915_mor_def:
  c915_mor (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) fV fNA dv =
    (<| fVG := (\v. if v IN G.VG then fV v else ARB) ;
        fVD := (\x. if x IN G.VD then dv x else ARB) ;
        fEG := (\e. ARB) ;
        fENA := (\e. if e IN G.ENA then fNA e else ARB) ;
        fEEA := (\e. ARB) |>,
     (\s x. if x IN A.carrier s then dv x else ARB))
End

(* aux for 9.15-c1: c915_mor between mm_gr graphs with no edges is a morphism of typed attributed graphs *)
Theorem fagt_9_15_c1_aux_mor:
  !A B sG tG sNA tNA sEA tEA ty V NA sG' tG' sNA' tNA' sEA' tEA' ty' V' NA' fV fNA dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V {} NA {} /\
    mm_ok B (sG',tG',sNA',tNA',sEA',tEA') ty' V' {} NA' {} /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> fV v IN V' /\ mm_fn ty' (fV v) = mm_fn ty v) /\
    (!e. e IN NA ==> fNA e IN NA' /\ mm_fn ty' (fNA e) = mm_fn ty e /\
         mm_fn sNA' (fNA e) = fV (mm_fn sNA e) /\ mm_fn tNA' (fNA e) = dv (mm_fn tNA e)) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}))
      (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' {} NA' {}, B)
      (mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' {} NA' {}))
      (c915_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}) fV fNA dv)
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}, A),
    mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V {} NA {})) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' {} NA' {}, B),
    mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' {} NA' {})) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c915_mor_def] >> simp[mm_gr_def] >> fs[mm_ok_def] >>
          simp[PULL_EXISTS] >> rpt strip_tac >> rw[] >>
      TRY (qexists_tac `x` >> simp[] >> NO_TAC) >>
      `mm_TG.targetNA (mm_fn ty e) IN mm_SD` by metis_tac[fagt_9_6_u1_aux_tg] >> metis_tac[])
      >- simp[c915_mor_def]
      >> simp[c915_mor_def, mm_gr_def, PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
  >> simp[c915_mor_def, mm_ty_def, egmor_comp_def, FUN_EQ_THM] >> fs[mm_gr_def, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 9.15-c1: a homomorphism of DSIG-algebras moved along mm_lift is a homomorphism of mm_sig-algebras *)
Theorem fagt_9_15_c1_aux_lifthom:
  !(e : 'a -> mm_el) d (e' : 'b -> mm_el) d' A B h dv.
    is_hom dsig A B h /\ (!x. d (e x) = x) /\ (!x. d' (e' x) = x) /\
    (!s x. x IN A.carrier s ==> dv (e x) = e' (h s x)) ==>
    is_hom mm_sig (mm_lift e d A) (mm_lift e' d' B)
      (\s x. if x IN (mm_lift e d A).carrier s then dv x else ARB)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg dsig A /\ is_alg dsig B` by fs[fagt_B_8_def] >>
  `is_alg mm_sig (mm_lift e d A) /\ is_alg mm_sig (mm_lift e' d' B)` by
    metis_tac[fagt_9_6_u1_aux_lift] >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (Cases >> simp[mm_lift_def, mm_lcar_def, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `x0 IN A.carrier s0` >> qexists_tac `h s0 x0` >> fs[fagt_B_8_def])
  >> rpt gen_tac >> strip_tac >>
  drule (CONJUNCT2 fagt_9_6_u1_aux_ops) >> strip_tac >> gvs[] >>
  `!i. i < LENGTH w0 ==> ?a. EL i args = e a /\ a IN A.carrier (EL i w0)` by
    (rpt strip_tac >> first_x_assum drule >>
     simp[mm_lift_def, mm_lcar_def, EL_MAP] >> metis_tac[]) >>
  `MAP d args IN UNIV /\ LENGTH (MAP d args) = LENGTH w0 /\
   !i. i < LENGTH w0 ==> EL i (MAP d args) IN A.carrier (EL i w0) /\ e (EL i (MAP d args)) = EL i args` by
    (simp[EL_MAP] >> rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[]) >>
  `(mm_lift e d A).opfn op args = e (A.opfn op (MAP d args))` by
    (simp[mm_lift_def] >> rw[] >>
     qsuff_tac `?w s. op IN mm_sig.ops (w,s) /\ LENGTH w0 = LENGTH w /\
                      !i. i < LENGTH w ==> EL i args IN mm_lcar e A (EL i w)`
     >- metis_tac[] >>
     qexistsl_tac [`MAP MM_sort w0`, `MM_sort s0`] >> fs[mm_lift_def]) >>
  `A.opfn op (MAP d args) IN A.carrier s0` by
    (qpat_x_assum `is_alg dsig A` mp_tac >> simp[fagt_B_7_def] >> strip_tac >>
     first_x_assum irule >> metis_tac[]) >>
  `e (A.opfn op (MAP d args)) IN (mm_lift e d A).carrier (MM_sort s0)` by
    simp[mm_lift_def, mm_lcar_def] >>
  simp[] >>
  `h s0 (A.opfn op (MAP d args)) =
     B.opfn op (GENLIST (\i. h (EL i w0) (EL i (MAP d args))) (LENGTH w0))` by
    (qpat_x_assum `is_hom dsig A B h` mp_tac >> simp[fagt_B_8_def] >> strip_tac >>
     first_x_assum irule >> metis_tac[]) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `(mm_lift e' d' B).opfn op gl` >>
  `LENGTH gl = LENGTH w0 /\
   !i. i < LENGTH w0 ==> EL i gl = e' (h (EL i w0) (EL i (MAP d args)))` by
    (simp[Abbr `gl`, EL_MAP] >> rpt strip_tac >>
     `EL i args IN (mm_lift e d A).carrier (MM_sort (EL i w0))` by
       (simp[mm_lift_def, mm_lcar_def] >> metis_tac[]) >>
     simp[EL_MAP] >> metis_tac[]) >>
  `!i. i < LENGTH w0 ==> h (EL i w0) (EL i (MAP d args)) IN B.carrier (EL i w0)` by
    (fs[fagt_B_8_def] >> metis_tac[]) >>
  `(mm_lift e' d' B).opfn op gl = e' (B.opfn op (MAP d' gl))` by
    (simp[mm_lift_def] >> rw[] >>
     qsuff_tac `?w s. op IN mm_sig.ops (w,s) /\ LENGTH w0 = LENGTH w /\
                      !i. i < LENGTH w ==> EL i gl IN mm_lcar e' B (EL i w)`
     >- metis_tac[] >>
     qexistsl_tac [`MAP MM_sort w0`, `MM_sort s0`] >> simp[EL_MAP, mm_lcar_def] >>
     rpt strip_tac >> qexists_tac `h (EL i w0) (EL i (MAP d args))` >> simp[] >>
     `i < LENGTH args` by simp[] >> simp[EL_MAP]) >>
  `dv (e (A.opfn op (MAP d args))) = e' (h s0 (A.opfn op (MAP d args)))` by metis_tac[] >>
  pop_assum SUBST1_TAC >> qpat_x_assum `h s0 _ = _` SUBST1_TAC >>
  qpat_x_assum `(mm_lift e' d' B).opfn op gl = _` SUBST1_TAC >>
  AP_TERM_TAC >> AP_TERM_TAC >>
  simp[LIST_EQ_REWRITE, EL_MAP]
QED

(* aux for 9.15-c1: a pushout of sets over the empty set is a disjoint union *)
Theorem fagt_9_15_c1_aux_spo:
  !B C D (f : 'a -> 'a) g f' g'.
    (!c. c IN C ==> f' c IN D) /\ (!b. b IN B ==> g' b IN D) /\
    (!c. c NOTIN C ==> f' c = ARB) /\ (!b. b NOTIN B ==> g' b = ARB) /\
    (!z. z IN D ==> (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z)) /\
    (!c1 c2. c1 IN C /\ c2 IN C /\ f' c1 = f' c2 ==> c1 = c2) /\
    (!b1 b2. b1 IN B /\ b2 IN B /\ g' b1 = g' b2 ==> b1 = b2) /\
    (!b c. b IN B /\ c IN C ==> g' b <> f' c) ==>
    spo {} B C f g D f' g'
Proof
  rpt strip_tac >>
  `!u v. EQC (po_rel {} f g) u v ==> u = v` by
    (ho_match_mp_tac EQC_INDUCTION >> simp[po_rel_def]) >>
  simp[spo_def] >> rpt strip_tac >> eq_tac
  >- (strip_tac >> `u = v` suffices_by simp[EQC_REFL] >>
      Cases_on `u` >> Cases_on `v` >> gvs[po_ok_def, po_val_def] >> metis_tac[])
  >> strip_tac >> res_tac >> gvs[]
QED

(* aux for 9.15-c1: the typed attributed graph with no edges over A, with items V, NA, maps Fm and typing ty *)
Definition c915_ob_def:
  c915_ob (A : (mm_el, dsig_op, mm_el) alg) Fm ty V NA =
    ((mm_gr A Fm V {} NA {}, A), mm_ty A ty (mm_gr A Fm V {} NA {}))
End

(* aux for 9.15-c1: the string add, characters numbered as in Ex B.10 *)
Definition c915_add_def:
  c915_add = V_string [26; 29; 29]
End

(* aux for 9.15-c1: the string Nat, characters numbered as in Ex B.10 *)
Definition c915_nat_def:
  c915_nat = V_string [13; 26; 45]
End

(* aux for 9.15-c1: the assignment of the variables, m to add and ptype to Nat *)
Definition c915_asg_def:
  c915_asg s v =
    case s of
      DS_nat => V_nat 0
    | DS_string => if v = MV_m then c915_add else if v = MV_ptype then c915_nat else V_string []
    | DS_pDK => V_pdk PK_in
    | DS_char => V_char 0
End

(* aux for 9.15-c1: evaluation of the terms of mm_T in mm_D under c915_asg *)
Definition c915_dv_def:
  c915_dv x = MM_val (ext_asg fagt_8_5_c2 c915_asg (mm_untm x))
End

(* aux for 9.15-c1: evaluation under c915_asg is a homomorphism from mm_T to mm_D *)
Theorem fagt_9_15_c1_aux_dvhom:
  is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c915_dv x else ARB)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 c915_asg`, `c915_dv`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c915_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def]
QED

(* aux for 9.15-c1: the pushout of sets when R adds the items fV(VR) to G *)
Theorem fagt_9_15_c1_aux_spoV:
  !VR V (fV : mm_el -> mm_el) f g.
    (!v1 v2. v1 IN VR /\ v2 IN VR /\ fV v1 = fV v2 ==> v1 = v2) /\
    (!v. v IN VR ==> fV v NOTIN V) ==>
    spo {} VR V f g (V UNION IMAGE fV VR) (\v. if v IN V then v else ARB)
      (\v. if v IN VR then fV v else ARB)
Proof
  rpt strip_tac >> irule fagt_9_15_c1_aux_spo >> rw[] >> metis_tac[]
QED

(* aux for 9.15-c1: the components of mm_gr *)
Theorem fagt_9_15_c1_aux_gr:
  !A sG tG sNA tNA sEA tEA V E NA EA.
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).VG = V /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).EG = E /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).VD = BIGUNION (IMAGE A.carrier mm_SD) /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).ENA = NA /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).EEA = EA /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).sourceG = mm_fn sG /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).targetG = mm_fn tG /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).sourceNA = mm_fn sNA /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).targetNA = mm_fn tNA /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).sourceEA = mm_fn sEA /\
    (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA).targetEA = mm_fn tEA
Proof
  simp[mm_gr_def]
QED

(* aux for 9.15-c1: set_inv of an identity is the identity on its set *)
Theorem fagt_9_15_c1_aux_setinv_id:
  !U y. y IN U ==> set_inv U U (\v. if v IN U then v else ARB) y = y
Proof
  rw[set_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]
QED

(* aux for 9.15-c1: alg_inv of an identity is the identity on the carriers *)
Theorem fagt_9_15_c1_aux_alginv_id:
  !A s y. y IN A.carrier s ==>
    alg_inv A A (\s x. if x IN A.carrier s then x else ARB) s y = y
Proof
  rw[alg_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]
QED

(* aux for 9.15-c1: the componentwise pushout of R <- K -> G for a production with empty left-hand graph part *)
Theorem fagt_9_15_c1_aux_apo:
  !sGp tGp sNAp tNAp sEAp tEAp typ VR NAR sG tG sNA tNA sEA tEA tya V NA fV fNA dv.
    mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR {} NAR {} /\
    mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V {} NA {} /\
    (!v1 v2. v1 IN VR /\ v2 IN VR /\ fV v1 = fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN NAR /\ e2 IN NAR /\ fNA e1 = fNA e2 ==> e1 = e2) /\
    (!v. v IN VR ==> fV v NOTIN V) /\
    (!e. e IN NAR ==> fNA e NOTIN NA /\
         mm_fn sNA (fNA e) = fV (mm_fn sNAp e) /\ mm_fn tNA (fNA e) = dv (mm_fn tNAp e)) ==>
    apo (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}, mm_T)
        (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR {} NAR {}, mm_T)
        (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}, mm_D)
        (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}))
        (c915_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}) fV fNA dv)
        (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}, mm_D)
        (c915_mor mm_D (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}) (\v. v) (\e. e) (\x. x))
        (c915_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR {} NAR {}) fV fNA dv)
Proof
  rpt strip_tac >>
  `!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD` by simp[fagt_9_6_u1_aux_tg] >>
  `!f g. spo {} {} {} f g {} (\e : mm_el. (ARB : mm_el)) (\e. ARB)` by
    (rpt gen_tac >> irule fagt_9_15_c1_aux_spo >> simp[]) >>
  `!(f : mm_el -> mm_el) g. spo {} VR V f g (V UNION IMAGE fV VR) (\v. if v IN V then v else ARB)
      (\v. if v IN VR then fV v else ARB)` by
    (rpt gen_tac >> irule fagt_9_15_c1_aux_spoV >> metis_tac[]) >>
  `!(f : mm_el -> mm_el) g. spo {} NAR NA f g (NA UNION IMAGE fNA NAR) (\v. if v IN NA then v else ARB)
      (\v. if v IN NAR then fNA v else ARB)` by
    (rpt gen_tac >> irule fagt_9_15_c1_aux_spoV >> metis_tac[]) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c915_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  PURE_REWRITE_TAC[fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE mm_D.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> TRY (first_assum MATCH_ACCEPT_TAC >> NO_TAC) >>
  fs[mm_ok_def] >>
  rw[FUN_EQ_THM, fagt_9_15_c1_aux_setinv_id, fagt_9_15_c1_aux_alginv_id] >>
  fs[Abbr `UT`, Abbr `UD`, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 9.15-c1: a step by a production with empty left-hand graph part, adding fV(VR) and fNA(NAR) to G *)
Theorem fagt_9_15_c1_aux_step:
  !sGp tGp sNAp tNAp sEAp tEAp typ VR NAR sG tG sNA tNA sEA tEA tya V NA V' NA' fV fNA dv.
    mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR {} NAR {} /\
    mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V {} NA {} /\
    V' = V UNION IMAGE fV VR /\ NA' = NA UNION IMAGE fNA NAR /\
    mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V' {} NA' {} /\
    is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    (!v1 v2. v1 IN VR /\ v2 IN VR /\ fV v1 = fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN NAR /\ e2 IN NAR /\ fNA e1 = fNA e2 ==> e1 = e2) /\
    (!v. v IN VR ==> fV v NOTIN V /\ mm_fn tya (fV v) = mm_fn typ v) /\
    (!e. e IN NAR ==> fNA e NOTIN NA /\ mm_fn tya (fNA e) = mm_fn typ e /\
         mm_fn sNA (fNA e) = fV (mm_fn sNAp e) /\ mm_fn tNA (fNA e) = dv (mm_fn tNAp e)) ==>
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {},
       mm_ty mm_T typ (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}))
      (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {},
       mm_ty mm_T typ (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}))
      (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR {} NAR {},
       mm_ty mm_T typ (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR {} NAR {}))
      (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}))
      (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}))
      (c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V NA)
      (c915_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}) fV fNA dv)
      (c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V NA)
      (c915_ob mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ {} {},
       (c915_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) {} {} {} {}) fV fNA dv,
        c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V NA))
      ((AGraphs_ATG mm_sig mm_SD I mm_TG).id (c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V NA))
      (c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V' NA')
      (c915_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR {} NAR {}) fV fNA dv)
      (c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V NA,
       (c915_mor mm_D (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V {} NA {}) (\v. v) (\e. e) (\x. x),
        c915_ob mm_D (sG,tG,sNA,tNA,sEA,tEA) tya V' NA'))
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ {} {} {} {}` by simp[mm_ok_def] >>
  `mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) tya {} {} {} {}` by simp[mm_ok_def] >>
  qabbrev_tac `Fp = (sGp,tGp,sNAp,tNAp,sEAp,tEAp)` >>
  qabbrev_tac `Fa = (sG,tG,sNA,tNA,sEA,tEA)` >>
  qabbrev_tac `C = AGraphs_ATG mm_sig mm_SD I mm_TG` >>
  `is_alg mm_sig mm_T /\ is_alg mm_sig mm_D` by simp[fagt_9_6_u1_aux_alg] >>
  `is_category C` by
    (qunabbrev_tac `C` >> irule (cj 1 fagt_9_14_aux_adh) >>
     simp[fagt_9_6_u1_aux_norm]) >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_T.carrier s1) (mm_T.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_D.carrier s1) (mm_D.carrier s2)` by
    simp[fagt_9_6_u1_aux_disj] >>
  `is_hom mm_sig mm_D mm_D (\s x. if x IN mm_D.carrier s then (\x. x) x else ARB)` by
    simp[fagt_B_11_c1_aux_7] >>
  `is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
     (mm_gr mm_T Fp {} {} {} {}, mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {}))
     (mm_gr mm_T Fp {} {} {} {}, mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {}))
     (mm_gr mm_T Fp VR {} NAR {}, mm_ty mm_T typ (mm_gr mm_T Fp VR {} NAR {}))
     (mm_inc mm_T (mm_gr mm_T Fp {} {} {} {})) (mm_inc mm_T (mm_gr mm_T Fp {} {} {} {}))` by
    (irule fagt_9_6_u1_aux_prod >> simp[]) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
     (mm_gr mm_T Fp {} {} {} {}, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {}))
     (mm_gr mm_D Fa V {} NA {}, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V {} NA {}))
     (c915_mor mm_T (mm_gr mm_T Fp {} {} {} {}) fV fNA dv)` by
    (qunabbrev_tac `Fp` >> qunabbrev_tac `Fa` >> irule fagt_9_15_c1_aux_mor >> simp[]) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
     (mm_gr mm_T Fp VR {} NAR {}, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VR {} NAR {}))
     (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}, mm_D)
     (mm_ty mm_D tya (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}))
     (c915_mor mm_T (mm_gr mm_T Fp VR {} NAR {}) fV fNA dv)` by
    (qunabbrev_tac `Fp` >> qunabbrev_tac `Fa` >> irule fagt_9_15_c1_aux_mor >> simp[] >>
     fs[mm_ok_def]) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG
     (mm_gr mm_D Fa V {} NA {}, mm_D) (mm_ty mm_D tya (mm_gr mm_D Fa V {} NA {}))
     (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}, mm_D)
     (mm_ty mm_D tya (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}))
     (c915_mor mm_D (mm_gr mm_D Fa V {} NA {}) (\v. v) (\e. e) (\x. x))` by
    (qunabbrev_tac `Fp` >> qunabbrev_tac `Fa` >> irule fagt_9_15_c1_aux_mor >> simp[] >>
     fs[mm_ok_def]) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `!AG1 t1 AG2 t2 h. is_typed_attr_gmor mm_sig mm_SD I mm_TG AG1 t1 AG2 t2 h ==>
     ((AG1,t1),(h,(AG2,t2))) IN C.hom (AG1,t1) (AG2,t2) /\ (AG1,t1) IN C.obj /\
     (AG2,t2) IN C.obj` by
    (rpt gen_tac >> strip_tac >> qunabbrev_tac `C` >>
     ASM_SIMP_TAC std_ss [fagt_4_11_c8_aux_hom] >>
     fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_8_def, fagt_A_5_def]) >>
  `is_M_typed_mor mm_sig mm_SD I mm_TG
     (mm_gr mm_T Fp {} {} {} {}, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {}))
     (mm_gr mm_T Fp VR {} NAR {}, mm_T) (mm_ty mm_T typ (mm_gr mm_T Fp VR {} NAR {}))
     (mm_inc mm_T (mm_gr mm_T Fp {} {} {} {}))` by fs[fagt_9_1_def] >>
  `apo (mm_gr mm_T Fp {} {} {} {}, mm_T) (mm_gr mm_T Fp VR {} NAR {}, mm_T)
       (mm_gr mm_D Fa V {} NA {}, mm_D) (mm_inc mm_T (mm_gr mm_T Fp {} {} {} {}))
       (c915_mor mm_T (mm_gr mm_T Fp {} {} {} {}) fV fNA dv)
       (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}, mm_D)
       (c915_mor mm_D (mm_gr mm_D Fa V {} NA {}) (\v. v) (\e. e) (\x. x))
       (c915_mor mm_T (mm_gr mm_T Fp VR {} NAR {}) fV fNA dv)` by
    (qunabbrev_tac `Fp` >> qunabbrev_tac `Fa` >> irule fagt_9_15_c1_aux_apo >> simp[] >>
     metis_tac[]) >>
  PURE_REWRITE_TAC[fagt_9_2_def, c915_ob_def] >>
  qabbrev_tac `K0 = ((mm_gr mm_T Fp {} {} {} {}, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {}))` >>
  qabbrev_tac `R0 = ((mm_gr mm_T Fp VR {} NAR {}, mm_T), mm_ty mm_T typ (mm_gr mm_T Fp VR {} NAR {}))` >>
  qabbrev_tac `G0 = ((mm_gr mm_D Fa V {} NA {}, mm_D), mm_ty mm_D tya (mm_gr mm_D Fa V {} NA {}))` >>
  qabbrev_tac `H0 = ((mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}, mm_D),
                     mm_ty mm_D tya (mm_gr mm_D Fa (V UNION IMAGE fV VR) {} (NA UNION IMAGE fNA NAR) {}))` >>
  `C.id K0 = (K0,(mm_inc mm_T (mm_gr mm_T Fp {} {} {} {}),K0))` by
    simp[Abbr `C`, Abbr `K0`, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, mm_inc_def] >>
  qabbrev_tac `kk = (K0,(c915_mor mm_T (mm_gr mm_T Fp {} {} {} {}) fV fNA dv :
     (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el),G0))` >>
  `kk IN C.hom K0 G0 /\ K0 IN C.obj /\ G0 IN C.obj` by
    (simp[Abbr `kk`, Abbr `K0`, Abbr `G0`] >> metis_tac[]) >>
  `is_pushout C (K0,G0,K0,G0) (kk, C.id K0) (kk, C.id G0)` by metis_tac[fagt_4_27] >>
  `is_pushout C (K0,K0,G0,G0) (C.id K0, kk) (C.id G0, kk)` by metis_tac[fagt_2_27_aux_6] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (simp[Abbr `kk`] >> metis_tac[])
  >- (qpat_x_assum `C.id K0 = _` (fn th => REWRITE_TAC [GSYM th]) >> simp[Abbr `kk`] >>
      metis_tac[])
  >> qunabbrev_tac `C` >>
  qunabbrev_tac `kk` >> qunabbrev_tac `K0` >> qunabbrev_tac `R0` >> qunabbrev_tac `G0` >>
  qunabbrev_tac `H0` >>
  irule (cj 2 fagt_8_12_aux_typed) >> fs[fagt_8_7_mor_def, fagt_8_7_def] >> metis_tac[]
QED

(* aux for 9.15-c1: the attribute maps of all graphs of the claim: mname, noOfPars of node 1 and cname of node 4 *)
Definition c915_Fa_def:
  c915_Fa =
    (([] : (mm_el # mm_el) list), ([] : (mm_el # mm_el) list),
     [(MM_it 2,MM_it 1); (MM_it 3,MM_it 1); (MM_it 5,MM_it 4)],
     [(MM_it 2,MM_val c915_add); (MM_it 3,MM_val (V_nat 0)); (MM_it 5,MM_val c915_nat)],
     ([] : (mm_el # mm_el) list), ([] : (mm_el # mm_el) list))
End

(* aux for 9.15-c1: the typing of all graphs of the claim: node 1 a Method, node 4 a Class *)
Definition c915_ty_def:
  c915_ty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_ena T_mname); (MM_it 3,MM_ena T_noOfPars);
     (MM_it 4,MM_vg T_Class); (MM_it 5,MM_ena T_cname)]
End

(* aux for 9.15-c1: S, no graph nodes or edges, over D *)
Definition c915_S_def:
  c915_S = c915_ob mm_D c915_Fa c915_ty {} {}
End

(* aux for 9.15-c1: AG_1, the Method node v with mname(v) = add and noOfPars(v) = 0 *)
Definition c915_AG1_def:
  c915_AG1 = c915_ob mm_D c915_Fa c915_ty {MM_it 1} {MM_it 2; MM_it 3}
End

(* aux for 9.15-c1: AG_2, AG_1 plus the Class node c with cname(c) = Nat *)
Definition c915_AG2_def:
  c915_AG2 = c915_ob mm_D c915_Fa c915_ty {MM_it 1; MM_it 4} {MM_it 2; MM_it 3; MM_it 5}
End

(* aux for 9.15-c1: AG_1', only the Class node c with cname(c) = Nat *)
Definition c915_AG1p_def:
  c915_AG1p = c915_ob mm_D c915_Fa c915_ty {MM_it 4} {MM_it 5}
End

(* aux for 9.15-c1: the constant zero of D *)
Theorem fagt_9_15_c1_aux_zero:
  fagt_8_5_c2.opfn DS_zero [] = V_nat 0
Proof
  simp[fagt_8_5_c2_def] >> IF_CASES_TAC >- simp[dsig_opfn_def] >>
  pop_assum mp_tac >> simp[] >> disch_then (qspec_then `DS_nat` mp_tac) >> simp[dsig_def]
QED

(* aux for 9.15-c1: the values of the variable terms under the evaluation c915_dv *)
Theorem fagt_9_15_c1_aux_dvval:
  c915_dv mm_vm = MM_val c915_add /\ c915_dv mm_vptype = MM_val c915_nat /\
  c915_dv mm_zero = MM_val (V_nat 0)
Proof
  simp[c915_dv_def, mm_vm_def, mm_vptype_def, mm_zero_def, mm_untm_def, fagt_B_14_def,
       c915_asg_def, fagt_9_15_c1_aux_zero]
QED

(* aux for 9.15-c1: unfolding for the side conditions of the steps *)
val c915_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
               REWRITE_RULE [fagt_9_6_u1_aux_car, IN_IMAGE] fagt_9_6_u1_aux_terms,
               fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def, c915_add_def, c915_nat_def,
               fagt_9_15_c1_aux_dvval, fagt_9_15_c1_aux_dvhom,
               DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.15-c1: the tactic for one step by fagt_9_15_c1_aux_step *)
val c915_step_tac =
  PURE_REWRITE_TAC[c915_S_def, c915_AG1_def, c915_AG2_def, c915_AG1p_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
    mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
    mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def] >>
  PURE_REWRITE_TAC[mm_addMethod_F_def, mm_addClass_F_def, c915_Fa_def] >>
  irule fagt_9_15_c1_aux_step >>
  simp(c915_ty_def :: mm_addMethod_typ_def :: mm_addClass_typ_def :: c915_ss) >>
  rw[EXTENSION] >> metis_tac[];

(* aux for 9.15-c1: S => AG_1 by addMethod with m mapped to add *)
Theorem fagt_9_15_c1_aux_s1:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addMethod_L,mm_addMethod_tL) (mm_addMethod_K,mm_addMethod_tK)
    (mm_addMethod_R,mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
    c915_S (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv) c915_S
    (c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {},
     (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_S))
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) c915_AG1
    (c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv)
    (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1))
Proof
  c915_step_tac
QED

(* aux for 9.15-c1: AG_1 => AG_2 by addClass with ptype mapped to Nat *)
Theorem fagt_9_15_c1_aux_s2:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
    (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
    c915_AG1 (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv) c915_AG1
    (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
     (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_AG1))
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1) c915_AG2
    (c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv)
    (c915_AG1, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
                  (\v. v) (\e. e) (\x. x), c915_AG2))
Proof
  c915_step_tac
QED

(* aux for 9.15-c1: S => AG_1' by addClass with ptype mapped to Nat *)
Theorem fagt_9_15_c1_aux_s3:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
    (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
    c915_S (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv) c915_S
    (c915_ob mm_T mm_addClass_F mm_addClass_typ {} {},
     (c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv, c915_S))
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_S) c915_AG1p
    (c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv)
    (c915_S, (c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x), c915_AG1p))
Proof
  c915_step_tac
QED

(* aux for 9.15-c1: AG_1' => AG_2 by addMethod with m mapped to add *)
Theorem fagt_9_15_c1_aux_s4:
  attr_dpo_step mm_sig mm_SD I mm_TG mm_T
    (mm_addMethod_L,mm_addMethod_tL) (mm_addMethod_K,mm_addMethod_tK)
    (mm_addMethod_R,mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
    c915_AG1p (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv) c915_AG1p
    (c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {},
     (c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv, c915_AG1p))
    ((AGraphs_ATG mm_sig mm_SD I mm_TG).id c915_AG1p) c915_AG2
    (c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv)
    (c915_AG1p, (c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 4} {} {MM_it 5} {})
                   (\v. v) (\e. e) (\x. x), c915_AG2))
Proof
  c915_step_tac
QED

(* aux for 9.15-c1: the facts of a DPO step used below: the match, comatch and the hom f, g are homs *)
Theorem fagt_9_15_c1_aux_stephom:
  !SIG Sd zc TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    (((GL,Alg),tL),(m,G)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Alg),tL) G /\
    (((GR,Alg),tR),(n,H)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GR,Alg),tR) H /\
    ((GL,Alg),tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((GR,Alg),tR) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    G IN (AGraphs_ATG SIG Sd zc TG).obj /\ H IN (AGraphs_ATG SIG Sd zc TG).obj /\
    D IN (AGraphs_ATG SIG Sd zc TG).obj
Proof
  rw[fagt_9_2_def, fagt_2_16_def]
QED

(* aux for 9.15-c1: the evaluation c915_dv maps each carrier of mm_T into that of mm_D *)
Theorem fagt_9_15_c1_aux_dvin:
  !s x. x IN mm_T.carrier s ==> c915_dv x IN mm_D.carrier s
Proof
  rpt strip_tac >> assume_tac fagt_9_15_c1_aux_dvhom >> fs[fagt_B_8_def] >>
  first_x_assum drule >> simp[]
QED

(* aux for 9.15-c1: a match from a graph with no items, followed by an inclusion, is that match *)
Theorem fagt_9_15_c1_aux_compinc:
  !Q R Fp typ Fa fV fNA.
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((mm_gr mm_T Fp {} {} {} {},mm_T),mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {})) Q R
      (Q,(c915_mor mm_D (mm_gr mm_D Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),R))
      (((mm_gr mm_T Fp {} {} {} {},mm_T),mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {})),(c915_mor mm_T (mm_gr mm_T Fp {} {} {} {}) fV fNA c915_dv,Q)) =
    (((mm_gr mm_T Fp {} {} {} {},mm_T),mm_ty mm_T typ (mm_gr mm_T Fp {} {} {} {})),(c915_mor mm_T (mm_gr mm_T Fp {} {} {} {}) fV fNA c915_dv,R))
Proof
  rpt gen_tac >> PairCases_on `Fp` >> PairCases_on `Fa` >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c915_mor_def, egmor_comp_def, c915_ob_def,
       fagt_9_15_c1_aux_gr, FUN_EQ_THM] >>
  rw[] >> gvs[PULL_EXISTS] >> metis_tac[fagt_9_15_c1_aux_dvin]
QED

(* Claim 9.15-c1 p192 l31 | deps: Ex 9.6, Thm 9.14, Def 9.12, Def 9.2, Ex 8.5, Ex 8.9 | proof: own *)
Theorem fagt_9_15_c1:
  ?m1 D1 k1 f1 n1 g1 m2 D2 k2 f2 n2 g2 m2' D2' k2' f2' n2' g2' m1' D1' k1' f1' n1' g1'.
    SND m1 (MM_sort DS_string) mm_vm = MM_val c915_add /\
    SND m2 (MM_sort DS_string) mm_vptype = MM_val c915_nat /\
    attr_seq_indep mm_sig mm_SD I mm_TG mm_addMethod mm_addClass c915_S
      (m1,D1,k1,f1,c915_AG1,n1,g1) (m2,D2,k2,f2,c915_AG2,n2,g2) /\
    SND m2' (MM_sort DS_string) mm_vptype = MM_val c915_nat /\
    SND m1' (MM_sort DS_string) mm_vm = MM_val c915_add /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
      (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
      c915_S m2' D2' k2' f2' c915_AG1p n2' g2' /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addMethod_L,mm_addMethod_tL) (mm_addMethod_K,mm_addMethod_tK)
      (mm_addMethod_R,mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
      c915_AG1p m1' D1' k1' f1' c915_AG2 n1' g1' /\
    attr_par_indep mm_sig mm_SD I mm_TG mm_addMethod mm_addClass c915_S
      (m1,D1,k1,f1,c915_AG1,n1,g1) (m2',D2',k2',f2',c915_AG1p,n2',g2')
Proof
  assume_tac fagt_9_15_c1_aux_s1 >> assume_tac fagt_9_15_c1_aux_s2 >>
  assume_tac fagt_9_15_c1_aux_s3 >> assume_tac fagt_9_15_c1_aux_s4 >>
  `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by
    (irule (cj 1 fagt_9_14_aux_adh) >> simp[fagt_9_6_u1_aux_norm]) >>
  qabbrev_tac `C = AGraphs_ATG mm_sig mm_SD I mm_TG` >>
  qabbrev_tac `(mA = c915_mor mm_T mm_addMethod_L (\v. v) (\e. e) c915_dv :
     (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))` >>
  qabbrev_tac `(mC = c915_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. MM_it 5) c915_dv :
     (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))` >>
  qabbrev_tac `(nA = c915_mor mm_T mm_addMethod_R (\v. v) (\e. e) c915_dv :
     (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))` >>
  qabbrev_tac `(nC = c915_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. MM_it 5) c915_dv :
     (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))` >>
  qabbrev_tac `KA = c915_ob mm_T mm_addMethod_F mm_addMethod_typ {} {}` >>
  qabbrev_tac `KC = c915_ob mm_T mm_addClass_F mm_addClass_typ {} {}` >>
  qexistsl_tac [`mA`, `c915_S`, `(KA,(mA,c915_S))`, `C.id c915_S`, `nA`,
    `(c915_S,(c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),c915_AG1))`,
    `mC`, `c915_AG1`, `(KC,(mC,c915_AG1))`, `C.id c915_AG1`, `nC`,
    `(c915_AG1,(c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 1} {} {MM_it 2; MM_it 3} {})
        (\v. v) (\e. e) (\x. x),c915_AG2))`,
    `mC`, `c915_S`, `(KC,(mC,c915_S))`, `C.id c915_S`, `nC`,
    `(c915_S,(c915_mor mm_D (mm_gr mm_D c915_Fa {} {} {} {}) (\v. v) (\e. e) (\x. x),c915_AG1p))`,
    `mA`, `c915_AG1p`, `(KA,(mA,c915_AG1p))`, `C.id c915_AG1p`, `nA`,
    `(c915_AG1p,(c915_mor mm_D (mm_gr mm_D c915_Fa {MM_it 4} {} {MM_it 5} {})
        (\v. v) (\e. e) (\x. x),c915_AG2))`] >>
  imp_res_tac fagt_9_15_c1_aux_stephom >>
  `SND mA (MM_sort DS_string) mm_vm = MM_val c915_add /\
   SND mC (MM_sort DS_string) mm_vptype = MM_val c915_nat` by
    simp[Abbr `mA`, Abbr `mC`, c915_mor_def, fagt_9_6_u1_aux_terms, fagt_9_15_c1_aux_dvval] >>
  `!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==> C.comp A B B (C.id B) f = f` by
    fs[fagt_2_10_def] >>
  ASM_REWRITE_TAC[mm_addMethod_def, mm_addClass_def, fagt_9_12_def, fagt_9_12_seq_def] >>
  rpt conj_tac
  >- (qexistsl_tac [`(((mm_addMethod_R,mm_T),mm_addMethod_tR),(nA,c915_AG1))`,
                    `(((mm_addClass_L,mm_T),mm_addClass_tL),(mC,c915_S))`] >>
      ASM_SIMP_TAC std_ss [] >> conj_tac >- metis_tac[] >>
      qunabbrev_tac `C` >> qunabbrev_tac `mC` >>
      REWRITE_TAC[mm_addClass_L_def, mm_addClass_tL_def, c915_S_def, c915_AG1_def, c915_ob_def] >>
      REWRITE_TAC[fagt_9_15_c1_aux_compinc])
  >> qexistsl_tac [`(((mm_addMethod_L,mm_T),mm_addMethod_tL),(mA,c915_S))`,
                   `(((mm_addClass_L,mm_T),mm_addClass_tL),(mC,c915_S))`] >>
  ASM_SIMP_TAC std_ss [] >> qunabbrev_tac `C` >> fs[] >> metis_tac[]
QED
