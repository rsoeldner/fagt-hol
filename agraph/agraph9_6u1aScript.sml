Theory agraph9_6u1a

Ancestors agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 algB_16 algB_15 algB_11on algB_11c1 algB_8 algB_7 algB_1 catA_1 alist list pred_set

(* aux for 9.6-u1: the variables X of the productions *)
Datatype:
  mm_var = MV_n | MV_x | MV_y | MV_m | MV_p | MV_ptype | MV_P1 | MV_P2 | MV_k
End

(* aux for 9.6-u1: one element type for sorts, type-graph items, graph items, data values and terms *)
Datatype:
  mm_el = MM_sort dsig_sort | MM_vg ex89_vg | MM_eg ex89_eg | MM_ena ex89_ena
        | MM_eea ex89_eea | MM_it num | MM_val dsig_val
        | MM_tm ((dsig_op, dsig_sort, mm_var) sigma_term)
End

(* aux for 9.6-u1: the sort of DSIG under MM_sort *)
Definition mm_unsort_def:
  mm_unsort (MM_sort s) = s
End

(* aux for 9.6-u1: the term under MM_tm *)
Definition mm_untm_def:
  mm_untm (MM_tm t) = t
End

(* aux for 9.6-u1: the value under MM_val *)
Definition mm_unval_def:
  mm_unval (MM_val v) = v
End

(* aux for 9.6-u1: DSIG of Ex 8.5 with its sorts renamed by MM_sort *)
Definition mm_sig_def:
  mm_sig =
    <| sorts := IMAGE MM_sort dsig.sorts ;
       ops := \(w,s). if (?w0 s0. w = MAP MM_sort w0 /\ s = MM_sort s0)
                      then dsig.ops (MAP mm_unsort w, mm_unsort s) else EMPTY |>
End

(* aux for 9.6-u1: the data sorts of DSIG under MM_sort *)
Definition mm_SD_def:
  mm_SD = IMAGE MM_sort dsig_SD
End

(* aux for 9.6-u1: the type graph ATG of Ex 8.9 under the constructors of mm_el *)
Definition mm_TG_def:
  mm_TG =
    <| VG := IMAGE MM_vg ex89_TG.VG ; EG := IMAGE MM_eg ex89_TG.EG ;
       VD := IMAGE MM_sort ex89_TG.VD ; ENA := IMAGE MM_ena ex89_TG.ENA ;
       EEA := IMAGE MM_eea ex89_TG.EEA ;
       sourceG := (\e. case e of MM_eg g => MM_vg (ex89_TG.sourceG g) | _ => ARB) ;
       targetG := (\e. case e of MM_eg g => MM_vg (ex89_TG.targetG g) | _ => ARB) ;
       sourceNA := (\e. case e of MM_ena a => MM_vg (ex89_TG.sourceNA a) | _ => ARB) ;
       targetNA := (\e. case e of MM_ena a => MM_sort (ex89_TG.targetNA a) | _ => ARB) ;
       sourceEA := (\e. case e of MM_eea a => MM_eg (ex89_TG.sourceEA a) | _ => ARB) ;
       targetEA := (\e. case e of MM_eea a => MM_sort (ex89_TG.targetEA a) | _ => ARB) |>
End

(* aux for 9.6-u1: X = X_nat + X_string + X_pDK *)
Definition mm_X_def:
  mm_X = (\s. case s of
                DS_nat => {MV_n; MV_x; MV_y}
              | DS_string => {MV_m; MV_p; MV_ptype; MV_P1; MV_P2}
              | DS_pDK => {MV_k}
              | DS_char => EMPTY)
End

(* aux for 9.6-u1: the carriers of an algebra over DSIG moved along e *)
Definition mm_lcar_def:
  mm_lcar (e : 'a -> mm_el) (A : ('a, dsig_op, dsig_sort) alg) =
    (\s. case s of MM_sort s0 => IMAGE e (A.carrier s0) | _ => EMPTY)
End

(* aux for 9.6-u1: an algebra over DSIG moved along e, with left inverse d, to one over mm_sig *)
Definition mm_lift_def:
  mm_lift (e : 'a -> mm_el) (d : mm_el -> 'a) (A : ('a, dsig_op, dsig_sort) alg) =
    <| carrier := mm_lcar e A ;
       opfn := (\op args.
         if ?w s. op IN mm_sig.ops (w, s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==> EL i args IN mm_lcar e A (EL i w))
         then e (A.opfn op (MAP d args)) else ARB) |>
End

(* aux for 9.6-u1: the copy of the term algebra T_DSIG(X) *)
Definition mm_T_def:
  mm_T = mm_lift MM_tm mm_untm (term_alg dsig mm_X)
End

(* aux for 9.6-u1: the copy of the algebra D of Ex 8.5 *)
Definition mm_D_def:
  mm_D = mm_lift MM_val mm_unval fagt_8_5_c2
End

(* aux for 9.6-u1: a finite map given by an association list, ARB elsewhere *)
Definition mm_fn_def:
  mm_fn (al : (mm_el # mm_el) list) = (\x. case ALOOKUP al x of SOME y => y | NONE => ARB)
End

(* aux for 9.6-u1: the E-graph with items V, E, NA, EA, maps from the lists F and data nodes over A *)
Definition mm_gr_def:
  mm_gr (A : (mm_el, dsig_op, mm_el) alg) (sG,tG,sNA,tNA,sEA,tEA) V E NA EA =
    <| VG := V ; EG := E ; VD := BIGUNION (IMAGE A.carrier mm_SD) ; ENA := NA ; EEA := EA ;
       sourceG := mm_fn sG ; targetG := mm_fn tG ;
       sourceNA := mm_fn sNA ; targetNA := mm_fn tNA ;
       sourceEA := mm_fn sEA ; targetEA := mm_fn tEA |>
End

(* aux for 9.6-u1: the typing of G given by the list ty, data nodes to their sort *)
Definition mm_ty_def:
  mm_ty (A : (mm_el, dsig_op, mm_el) alg) ty (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) =
    (<| fVG := (\v. if v IN G.VG then mm_fn ty v else ARB) ;
        fVD := (\x. if x IN G.VD then (@s. s IN mm_SD /\ x IN A.carrier s) else ARB) ;
        fEG := (\e. if e IN G.EG then mm_fn ty e else ARB) ;
        fENA := (\e. if e IN G.ENA then mm_fn ty e else ARB) ;
        fEEA := (\e. if e IN G.EEA then mm_fn ty e else ARB) |>,
     (\s x. if x IN A.carrier s then s else ARB))
End

(* aux for 9.6-u1: the inclusion of G into a larger graph, identity on data *)
Definition mm_inc_def:
  mm_inc (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) =
    (egmor_id G, (\s x. if x IN A.carrier s then x else ARB))
End

(* aux for 9.6-u1: the conditions on items, maps and typing that make mm_gr a typed attributed graph *)
Definition mm_ok_def:
  mm_ok (A : (mm_el, dsig_op, mm_el) alg) (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA <=>
    (!v. v IN V ==> mm_fn ty v IN mm_TG.VG) /\
    (!e. e IN E ==>
         mm_fn sG e IN V /\ mm_fn tG e IN V /\ mm_fn ty e IN mm_TG.EG /\
         mm_fn ty (mm_fn sG e) = mm_TG.sourceG (mm_fn ty e) /\
         mm_fn ty (mm_fn tG e) = mm_TG.targetG (mm_fn ty e)) /\
    (!e. e IN NA ==>
         mm_fn sNA e IN V /\ mm_fn ty e IN mm_TG.ENA /\
         mm_fn ty (mm_fn sNA e) = mm_TG.sourceNA (mm_fn ty e) /\
         mm_fn tNA e IN A.carrier (mm_TG.targetNA (mm_fn ty e))) /\
    (!e. e IN EA ==>
         mm_fn sEA e IN E /\ mm_fn ty e IN mm_TG.EEA /\
         mm_fn ty (mm_fn sEA e) = mm_TG.sourceEA (mm_fn ty e) /\
         mm_fn tEA e IN A.carrier (mm_TG.targetEA (mm_fn ty e)))
End

(* aux for 9.6-u1: MAP mm_unsort undoes MAP MM_sort *)
Theorem fagt_9_6_u1_aux_unsort:
  !w. MAP mm_unsort (MAP MM_sort w) = w
Proof
  Induct >> simp[mm_unsort_def]
QED

(* aux for 9.6-u1: the operations of mm_sig are those of DSIG *)
Theorem fagt_9_6_u1_aux_ops:
  (!w s. mm_sig.ops (MAP MM_sort w, MM_sort s) = dsig.ops (w,s)) /\
  (!op w s. op IN mm_sig.ops (w,s) ==>
     ?w0 s0. w = MAP MM_sort w0 /\ s = MM_sort s0 /\ op IN dsig.ops (w0,s0))
Proof
  conj_tac
  >- (simp[mm_sig_def, fagt_9_6_u1_aux_unsort, mm_unsort_def] >> metis_tac[])
  >> simp[mm_sig_def] >> rw[] >> gvs[fagt_9_6_u1_aux_unsort, mm_unsort_def] >> metis_tac[]
QED

(* aux for 9.6-u1: mm_sig is a well-formed signature *)
Theorem fagt_9_6_u1_aux_wf:
  wf_sig mm_sig
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  simp[fagt_B_1_def] >> conj_tac
  >- (rpt strip_tac >> CCONTR_TAC >>
      `?op. op IN mm_sig.ops (w,s)` by metis_tac[MEMBER_NOT_EMPTY] >>
      drule (CONJUNCT2 fagt_9_6_u1_aux_ops) >> strip_tac >> gvs[] >>
      `set w0 SUBSET dsig.sorts /\ s0 IN dsig.sorts` by
        (fs[fagt_B_1_def] >> metis_tac[NOT_IN_EMPTY]) >>
      fs[mm_sig_def, SUBSET_DEF, MEM_MAP] >> metis_tac[])
  >> rpt strip_tac >> simp[DISJOINT_DEF, EXTENSION] >> CCONTR_TAC >> fs[] >>
  imp_res_tac (CONJUNCT2 fagt_9_6_u1_aux_ops) >> gvs[] >>
  `(w0,s0) <> (w0',s0')` by (CCONTR_TAC >> gvs[]) >>
  fs[fagt_B_1_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 9.6-u1: an algebra over DSIG moved along an injection is an algebra over mm_sig *)
Theorem fagt_9_6_u1_aux_lift:
  !(e : 'a -> mm_el) d A.
    is_alg dsig A /\ (!x. d (e x) = x) ==> is_alg mm_sig (mm_lift e d A)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_alg _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  simp[fagt_B_7_def] >> rpt conj_tac
  >- (Cases >> simp[mm_lift_def, mm_lcar_def, mm_sig_def] >> metis_tac[NOT_IN_EMPTY, IMAGE_EMPTY])
  >- (rpt strip_tac >>
      `(mm_lift e d A).opfn op args = e (A.opfn op (MAP d args))` by
        (simp[mm_lift_def] >> rw[] >> fs[mm_lift_def] >> metis_tac[]) >>
      pop_assum SUBST1_TAC >>
      drule (CONJUNCT2 fagt_9_6_u1_aux_ops) >> strip_tac >> gvs[] >>
      simp[mm_lift_def, mm_lcar_def] >> qexists_tac `A.opfn op (MAP d args)` >> simp[] >>
      first_x_assum irule >> qexists_tac `w0` >> simp[] >>
      rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >>
      simp[mm_lift_def, mm_lcar_def, EL_MAP] >> strip_tac >> simp[])
  >> rpt strip_tac >> simp[mm_lift_def] >> rw[] >> fs[mm_lift_def] >> metis_tac[]
QED

(* aux for 9.6-u1: the carriers of mm_T and mm_D *)
Theorem fagt_9_6_u1_aux_car:
  (!s. mm_T.carrier (MM_sort s) = IMAGE MM_tm ((term_alg dsig mm_X).carrier s)) /\
  (!s. mm_D.carrier (MM_sort s) = IMAGE MM_val (fagt_8_5_c2.carrier s)) /\
  (!x. (!s. x <> MM_sort s) ==> mm_T.carrier x = {} /\ mm_D.carrier x = {})
Proof
  simp[mm_T_def, mm_D_def, mm_lift_def, mm_lcar_def] >> rpt strip_tac >>
  Cases_on `x` >> fs[]
QED

(* aux for 9.6-u1: mm_T and mm_D are algebras over mm_sig *)
Theorem fagt_9_6_u1_aux_alg:
  is_alg mm_sig mm_T /\ is_alg mm_sig mm_D
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  `is_alg dsig (term_alg dsig mm_X)` by simp[fagt_B_16_aux_alg] >>
  simp[mm_T_def, mm_D_def] >> conj_tac >> irule fagt_9_6_u1_aux_lift >>
  simp[mm_untm_def, mm_unval_def]
QED

(* aux for 9.6-u1: the carriers of mm_T and of mm_D at distinct data sorts are disjoint *)
Theorem fagt_9_6_u1_aux_disj:
  (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_T.carrier s1) (mm_T.carrier s2)) /\
  (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (mm_D.carrier s1) (mm_D.carrier s2))
Proof
  simp[mm_SD_def, PULL_EXISTS, fagt_9_6_u1_aux_car] >>
  simp[DISJOINT_DEF, EXTENSION, PULL_EXISTS, fagt_B_15_def, fagt_B_13_def] >>
  rpt strip_tac >> CCONTR_TAC >> gvs[] >>
  gvs[fagt_8_5_c2_def, dsig_carrier_def, dsig_SD_def]
QED

(* aux for 9.6-u1: facts on the type graph used for typings *)
Theorem fagt_9_6_u1_aux_tg:
  mm_TG.VD = mm_SD /\
  (!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
  (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD) /\
  mm_SD SUBSET mm_sig.sorts
Proof
  simp[mm_TG_def, ex89_TG_def, mm_SD_def, dsig_SD_def, mm_sig_def, dsig_def, PULL_EXISTS] >>
  rw[] >> simp[]
QED

(* aux for 9.6-u1: mm_TG is an attributed type graph over mm_sig with zc = I *)
Theorem fagt_9_6_u1_aux_atg:
  is_attr_type_graph mm_sig mm_SD I mm_TG
Proof
  `wf_sig mm_sig` by simp[fagt_9_6_u1_aux_wf] >>
  `is_alg mm_sig (final_alg_on I mm_sig)` by simp[final_alg_on_is_alg] >>
  simp[fagt_8_7_atg_def, fagt_8_4_def, fagt_9_6_u1_aux_tg] >> rpt conj_tac
  >- simp[INJ_DEF]
  >- (simp[fagt_8_1_def, mm_TG_def, ex89_TG_def, PULL_EXISTS] >> rw[] >> simp[])
  >- (`!s. s IN mm_SD ==> s IN mm_sig.sorts` by metis_tac[fagt_9_6_u1_aux_tg, SUBSET_DEF] >>
      simp[EXTENSION, PULL_EXISTS, final_alg_on_carrier] >> gen_tac >> eq_tac >> rw[] >>
      gvs[final_alg_on_carrier] >> qexistsl_tac [`{x}`, `x`] >> simp[final_alg_on_carrier])
  >> rpt strip_tac >>
  `s1 IN mm_sig.sorts /\ s2 IN mm_sig.sorts` by metis_tac[fagt_9_6_u1_aux_tg, SUBSET_DEF] >>
  simp[final_alg_on_carrier]
QED

(* aux for 9.6-u1: the hypotheses on the signature and type graph that Thm 10.18 and Thm 11.14 take *)
Theorem fagt_9_6_u1_aux_norm:
  INFINITE univ(:mm_el) /\ wf_sig mm_sig /\ is_attr_type_graph mm_sig mm_SD I mm_TG /\
  (!s. s IN mm_sig.sorts ==> I s = s) /\
  DISJOINT mm_sig.sorts (mm_TG.VG UNION mm_TG.EG UNION mm_TG.ENA UNION mm_TG.EEA) /\
  DISJOINT mm_TG.VG mm_TG.EG /\ DISJOINT mm_TG.VG mm_TG.ENA /\ DISJOINT mm_TG.VG mm_TG.EEA /\
  DISJOINT mm_TG.EG mm_TG.ENA /\ DISJOINT mm_TG.EG mm_TG.EEA /\ DISJOINT mm_TG.ENA mm_TG.EEA
Proof
  simp[fagt_9_6_u1_aux_wf, fagt_9_6_u1_aux_atg] >> conj_tac
  >- (mp_tac (INST_TYPE [alpha |-> ``:num``, beta |-> ``:mm_el``] INFINITE_INJ) >>
      disch_then (qspecl_then [`MM_it`, `univ(:num)`, `univ(:mm_el)`] mp_tac) >>
      simp[INJ_DEF])
  >> simp[mm_sig_def, mm_TG_def, DISJOINT_DEF, EXTENSION, PULL_EXISTS] >>
  rpt conj_tac >> rpt gen_tac >> CCONTR_TAC >> gvs[]
QED

(* aux for 9.6-u1: the typing of a data node is the sort of its carrier *)
Theorem fagt_9_6_u1_aux_sel:
  !(A : (mm_el, dsig_op, mm_el) alg) s x.
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    s IN mm_SD /\ x IN A.carrier s ==>
    (@s'. s' IN mm_SD /\ x IN A.carrier s') = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> CCONTR_TAC >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 9.6-u1: mm_gr with mm_ok is a typed attributed graph over mm_TG *)
Theorem fagt_9_6_u1_aux_obj:
  !(A : (mm_el, dsig_op, mm_el) alg) Fm ty V E NA EA.
    is_alg mm_sig A /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    mm_ok A Fm ty V E NA EA ==>
    ((mm_gr A Fm V E NA EA, A), mm_ty A ty (mm_gr A Fm V E NA EA)) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  rpt gen_tac >> PairCases_on `Fm` >> strip_tac >>
  `wf_sig mm_sig` by simp[fagt_9_6_u1_aux_wf] >>
  `is_attr_graph mm_sig mm_SD mm_TG (final_alg_on I mm_sig)` by
    metis_tac[fagt_9_6_u1_aux_atg, fagt_8_7_atg_def] >>
  `mm_SD SUBSET mm_sig.sorts` by simp[fagt_9_6_u1_aux_tg] >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD` by simp[fagt_9_6_u1_aux_tg] >>
  `!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD` by simp[fagt_9_6_u1_aux_tg] >>
  `is_attr_graph mm_sig mm_SD (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA) A` by
    (fs[mm_ok_def] >> simp[fagt_8_4_def, fagt_8_1_def, mm_gr_def, PULL_EXISTS] >>
     metis_tac[]) >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt conj_tac
  >- (fs[mm_ok_def] >>
      simp[fagt_8_1_egmor_def, mm_ty_def] >>
      simp[mm_gr_def, PULL_EXISTS, fagt_9_6_u1_aux_tg] >> rpt conj_tac >> rpt strip_tac >>
      simp[] >> metis_tac[])
  >- (simp[mm_ty_def] >>
      mp_tac (ISPECL [``I : mm_el -> mm_el``, ``mm_sig``, ``A : (mm_el, dsig_op, mm_el) alg``]
                final_alg_on_hom) >> simp[])
  >> simp[mm_ty_def, mm_gr_def, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 9.6-u1: the inclusion of a subgraph with the same maps and typing is an M-morphism of AGraphs_ATG *)
Theorem fagt_9_6_u1_aux_incl:
  !(A : (mm_el, dsig_op, mm_el) alg) Fm ty V E NA EA V' E' NA' EA'.
    is_alg mm_sig A /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    mm_ok A Fm ty V E NA EA /\ mm_ok A Fm ty V' E' NA' EA' /\
    V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
    is_M_typed_mor mm_sig mm_SD I mm_TG
      (mm_gr A Fm V E NA EA, A) (mm_ty A ty (mm_gr A Fm V E NA EA))
      (mm_gr A Fm V' E' NA' EA', A) (mm_ty A ty (mm_gr A Fm V' E' NA' EA'))
      (mm_inc A (mm_gr A Fm V E NA EA)) /\
    SND (mm_inc A (mm_gr A Fm V E NA EA)) = (\s x. if x IN A.carrier s then x else ARB)
Proof
  rpt gen_tac >> PairCases_on `Fm` >> strip_tac >>
  simp[mm_inc_def] >>
  `((mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA, A),
    mm_ty A ty (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V' E' NA' EA', A),
    mm_ty A ty (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by metis_tac[fagt_9_6_u1_aux_obj] >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `is_hom mm_sig A A (\s x. if x IN A.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_10_def] >>
  `is_attr_gmor mm_sig mm_SD (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA) A
     (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V' E' NA' EA') A
     (egmor_id (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA))
     (\s x. if x IN A.carrier s then x else ARB)` by
    (fs[fagt_8_6_def, fagt_8_4_mor_def] >>
     simp[fagt_8_1_egmor_def, egmor_id_def] >>
     `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
      (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
     simp[mm_gr_def] >> fs[SUBSET_DEF, mm_ok_def] >> rpt conj_tac >> rpt strip_tac >>
     simp[] >> fs[mm_gr_def] >> rw[] >> metis_tac[]) >>
  rpt conj_tac
  >- simp[fagt_8_6_def]
  >- (simp[fagt_8_6_def, mm_ty_def, egmor_comp_def, egmor_id_def,
           egmor_component_equality, FUN_EQ_THM] >>
      simp[mm_gr_def] >> rw[] >> fs[SUBSET_DEF] >> metis_tac[])
  >- simp[fagt_8_6_def]
  >> simp[egmor_id_def, mm_gr_def, INJ_DEF, BIJ_DEF, SURJ_DEF] >> rw[] >> fs[SUBSET_DEF] >>
  metis_tac[]
QED
