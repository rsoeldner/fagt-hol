Theory agraph10_20c1c1d

Ancestors agraph10_20c1c1c agraph10_20c1c1b agraph10_20c1c2a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2e agraph10_16c2b agraph10_16c2a agraph10_16c2j agraph10_13 agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c9 agraph4_11c8 agraph8_5c2 algB_11on algB_11c1 algB_8 algB_7 catA_1 pred_set

(* aux for 10.20-c1: the types of the data of a typed graph over mm_TG are the sorts *)
Theorem fagt_10_20_c1_aux_c1_tyd:
  !G d t.
    ((G,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj ==>
    is_attr_graph mm_sig mm_SD G d /\ is_egmor G mm_TG (FST t) /\
    G.VD = BIGUNION (IMAGE d.carrier mm_SD) /\
    (!s x. s IN mm_SD /\ x IN d.carrier s ==> (FST t).fVD x = s) /\
    SND t = (\s x. if x IN d.carrier s then s else ARB)
Proof
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE[fagt_B_8_def]) >>
  `!s x. x IN d.carrier s ==> SND t s x = s` by
    (rpt strip_tac >>
     `SND t s x IN (final_alg_on I mm_sig).carrier s` by metis_tac[] >>
     Cases_on `s IN mm_sig.sorts` >> fs[final_alg_on_def]) >>
  rpt conj_tac
  >- fs[fagt_8_4_def]
  >- metis_tac[]
  >> simp[FUN_EQ_THM] >> rw[]
QED

(* aux for 10.20-c1: the map between the items u, v, w, x of two graphs, the identity on data *)
Definition c1020a_mp_def:
  c1020a_mp (d : (mm_el, dsig_op, mm_el) alg) (u,v,w,x) (u',v',w',x') =
    (<| fVG := (\y. if y = u then u' else if y = v then v' else if y = w then w' else ARB) ;
        fVD := (\y. if y IN BIGUNION (IMAGE d.carrier mm_SD) then y else ARB) ;
        fEG := (\y. ARB) ; fENA := (\y. if y = x then x' else ARB) ; fEEA := (\y. ARB) |>
       : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor,
     (\s y. if y IN d.carrier s then y else ARB))
End

(* aux for 10.20-c1: one Method u, Classes v and w, one noOfPars edge x with value a *)
Definition c1020a_rd_def:
  c1020a_rd (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
      (tt : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) (u,v,w,x) a <=>
    G.VG = {u; v; w} /\ G.EG = {} /\ G.ENA = {x} /\ G.EEA = {} /\ u <> v /\ u <> w /\
    G.sourceNA x = u /\ G.targetNA x = a /\
    tt.fVG u = MM_vg T_Method /\ tt.fVG v = MM_vg T_Class /\ tt.fVG w = MM_vg T_Class /\
    tt.fENA x = MM_ena T_noOfPars
End

(* aux for 10.20-c1: the map of items is a morphism of graphs *)
Theorem fagt_10_20_c1_aux_c1_mpeg:
  !G d tt G' tt' u v w x a u' v' w' x'.
    c1020a_rd G tt (u,v,w,x) a /\ c1020a_rd G' tt' (u',v',w',x') a /\ (v = w ==> v' = w') /\
    G.VD = BIGUNION (IMAGE d.carrier mm_SD) /\ G'.VD = G.VD /\ a IN G.VD ==>
    is_egmor G G' (FST (c1020a_mp d (u,v,w,x) (u',v',w',x')))
Proof
  rpt gen_tac >> simp_tac bool_ss [c1020a_rd_def, c1020a_mp_def, fagt_8_1_egmor_def, pairTheory.FST] >>
  strip_tac >> qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >>
  asm_simp_tac (srw_ss()) [] >> rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 10.20-c1: the map of items is a morphism of typed attributed graphs *)
Theorem fagt_10_20_c1_aux_c1_mphom:
  !G d t G' t' u v w x a u' v' w' x'.
    ((G,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    ((G',d),t') IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    c1020a_rd G (FST t) (u,v,w,x) a /\ c1020a_rd G' (FST t') (u',v',w',x') a /\ (v = w ==> v' = w') ==>
    (((G,d),t),(c1020a_mp d (u,v,w,x) (u',v',w',x'),((G',d),t'))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((G,d),t) ((G',d),t')
Proof
  rpt strip_tac >>
  imp_res_tac fagt_10_20_c1_aux_c1_tyd >>
  `is_hom mm_sig d d (\s y. if y IN d.carrier s then y else ARB)` by
    (irule fagt_B_11_c1_aux_7 >> fs[fagt_8_4_def]) >>
  `a IN G.VD` by
    (`wf_egraph G` by (qpat_x_assum `is_attr_graph _ _ G _` mp_tac >> simp_tac bool_ss [fagt_8_4_def]) >>
     `!e. e IN G.ENA ==> G.targetNA e IN G.VD` by metis_tac[fagt_8_1_def] >>
     `x IN G.ENA /\ G.targetNA x = a` by
       (qpat_x_assum `c1020a_rd G _ _ _` mp_tac >> simp_tac bool_ss [c1020a_rd_def, IN_INSERT]) >>
     metis_tac[]) >>
  `is_egmor G G' (FST (c1020a_mp d (u,v,w,x) (u',v',w',x')))` by
    (irule fagt_10_20_c1_aux_c1_mpeg >> asm_rewrite_tac[] >> metis_tac[]) >>
  `(AGraphs mm_sig mm_SD).comp (G,d) (G',d) (mm_TG,final_alg_on I mm_sig) t'
      (c1020a_mp d (u,v,w,x) (u',v',w',x')) = t` by
    (rpt (qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).obj` kall_tac) >>
     qpat_x_assum `is_egmor G mm_TG _` (strip_assume_tac o REWRITE_RULE[fagt_8_1_egmor_def]) >>
     rpt (qpat_x_assum `is_egmor _ _ _` kall_tac) >>
     `!y. y IN BIGUNION (IMAGE d.carrier mm_SD) ==> (FST t').fVD y = (FST t).fVD y` by
       (simp[] >> metis_tac[]) >>
     `!y. y NOTIN BIGUNION (IMAGE d.carrier mm_SD) ==> (FST t).fVD y = ARB` by metis_tac[] >>
     rewrite_tac[c1020a_mp_def] >> qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >>
     Cases_on `t` >> Cases_on `t'` >> fs[c1020a_rd_def, fagt_8_6_def] >>
     simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
     rpt conj_tac >> rpt gen_tac >> rw[] >> fs[] >> metis_tac[]) >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >>
  rewrite_tac[c1020a_mp_def] >> qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >>
  `!s y. s IN mm_SD /\ y IN d.carrier s ==> y IN vd` by (simp[Abbr `vd`] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >> res_tac >> simp[]
QED

(* aux for 10.20-c1: the maps of items compose to the identity *)
Theorem fagt_10_20_c1_aux_c1_mpid:
  !G d t G' t' u v w x a u' v' w' x'.
    c1020a_rd G (FST t) (u,v,w,x) a /\ c1020a_rd G' (FST t') (u',v',w',x') a /\ (v = w <=> v' = w') /\
    G.VD = BIGUNION (IMAGE d.carrier mm_SD) ==>
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp ((G,d),t) ((G',d),t') ((G,d),t)
      (((G',d),t'),(c1020a_mp d (u',v',w',x') (u,v,w,x),((G,d),t)))
      (((G,d),t),(c1020a_mp d (u,v,w,x) (u',v',w',x'),((G',d),t'))) =
    (AGraphs_ATG mm_sig mm_SD I mm_TG).id ((G,d),t)
Proof
  rpt strip_tac >>
  rewrite_tac[c1020a_mp_def] >> qabbrev_tac `vd = BIGUNION (IMAGE d.carrier mm_SD)` >>
  simp[fagt_10_20_c1_aux_xcomp, fagt_8_8_def, fagt_A_5_def, fagt_8_6_def,
       egmor_comp_def, egmor_id_def, FUN_EQ_THM] >>
  fs[c1020a_rd_def] >> Cases_on `v' = w'` >> gvs[] >> rpt conj_tac >> rpt gen_tac >> rw[] >> gvs[]
QED

(* aux for 10.20-c1: the map of items is an isomorphism *)
Theorem fagt_10_20_c1_aux_c1_mpiso:
  !G d t G' t' u v w x a u' v' w' x'.
    ((G,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    ((G',d),t') IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
    c1020a_rd G (FST t) (u,v,w,x) a /\ c1020a_rd G' (FST t') (u',v',w',x') a /\ (v = w <=> v' = w') ==>
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) ((G,d),t) ((G',d),t')
      (((G,d),t),(c1020a_mp d (u,v,w,x) (u',v',w',x'),((G',d),t')))
Proof
  rpt strip_tac >> imp_res_tac fagt_10_20_c1_aux_c1_tyd >>
  rewrite_tac[fagt_A_9_def] >> asm_rewrite_tac[] >>
  conj_tac >- (irule fagt_10_20_c1_aux_c1_mphom >> metis_tac[]) >>
  qexists_tac `(((G',d),t'),(c1020a_mp d (u',v',w',x') (u,v,w,x),((G,d),t)))` >>
  conj_tac >- (irule fagt_10_20_c1_aux_c1_mphom >> metis_tac[]) >>
  conj_tac >> irule fagt_10_20_c1_aux_c1_mpid >> metis_tac[]
QED

(* aux for 10.20-c1: the graph Q' of the join read on its items *)
Theorem fagt_10_20_c1_aux_c1_rdQ:
  !d c2 a b e p1 q1 p2 q2.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    ?G t. c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {MM_it 10} {} =
            ((G,d),t) /\
      ((G,d),t) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
      c1020a_rd G (FST t) (MM_it 1,MM_it 2,c2,MM_it 10) a
Proof
  rpt strip_tac >> rewrite_tac[c1020a_ob_def, pairTheory.PAIR_EQ] >>
  drule fagt_10_20_c1_aux_c1_okQ >> strip_tac >>
  irule_at Any EQ_REFL >> irule_at Any EQ_REFL >> conj_tac
  >- (irule fagt_9_6_u1_aux_obj >> asm_rewrite_tac[]) >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  asm_rewrite_tac[] >>
  fs[c1020a_vals_def, c1020a_rd_def, fagt_9_15_c1_aux_gr, mm_ty_def, fagt_10_20_c1_aux_c1_tyt]
QED

(* aux for 10.20-c1: a match of addParameter given by the values of its items and of the terms *)
Definition c1020a_mt_def:
  c1020a_mt (m : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor # (mm_el -> mm_el -> mm_el))
      u v x dv <=>
    FST m = <| fVG := (\y. if y = MM_it 1 then u else if y = MM_it 2 then v else ARB) ;
               fVD := (\y. if y IN BIGUNION (IMAGE mm_T.carrier mm_SD) then dv y else ARB) ;
               fEG := (\y. ARB) ; fENA := (\y. if y = MM_it 4 then x else ARB) ; fEEA := (\y. ARB) |> /\
    SND m = (\s y. if y IN mm_T.carrier s then dv y else ARB)
End

(* aux for 10.20-c1: every match of addParameter has this form *)
Theorem fagt_10_20_c1_aux_c1_mt:
  !m G d t.
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m,((G,d),t))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) ((G,d),t) ==>
    ?dv. is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
      c1020a_mt m ((FST m).fVG (MM_it 1)) ((FST m).fVG (MM_it 2)) ((FST m).fENA (MM_it 4)) dv /\
      G.targetNA ((FST m).fENA (MM_it 4)) = dv mm_vn /\
      (FST t).fENA ((FST m).fENA (MM_it 4)) = MM_ena T_noOfPars
Proof
  rpt strip_tac >>
  `?tl tl'. mm_addParameter_tL = (tl,tl') /\ ?tg tg'. t = (tg,tg')` by metis_tac[pairTheory.PAIR] >>
  drule fagt_10_16_c2_aux_b_mor >> strip_tac >> fs[] >>
  `f = m` by fs[] >> BasicProvers.VAR_EQ_TAC >>
  rename1 `is_egmor mm_addParameter_L G (FST m)` >>
  qpat_assum `is_hom mm_sig mm_T d _` (strip_assume_tac o MATCH_MP fagt_10_20_c1_aux_c2_dv) >>
  qexists_tac `dv` >>
  `mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_L.ENA = {MM_it 4} /\
   mm_addParameter_L.EG = {} /\ mm_addParameter_L.EEA = {} /\
   mm_addParameter_L.targetNA (MM_it 4) = mm_vn /\
   mm_addParameter_L.VD = BIGUNION (IMAGE mm_T.carrier mm_SD) /\
   (FST mm_addParameter_tL).fENA (MM_it 4) = MM_ena T_noOfPars` by
    (rpt (pop_assum kall_tac) >>
     simp[mm_addParameter_tL_def, mm_ty_def, mm_addParameter_typ_def,
          mm_addParameter_L_def, mm_addParameter_F_def, mm_gr_def, mm_fn_def]) >>
  `mm_vn IN mm_T.carrier (MM_sort DS_nat) /\ MM_sort DS_nat IN mm_SD` by
    simp[fagt_9_6_u1_aux_terms, mm_SD_def, dsig_SD_def] >>
  `!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST m).fVD x = dv x` by
    (rpt strip_tac >> res_tac >> asm_simp_tac std_ss []) >>
  qpat_x_assum `is_egmor mm_addParameter_L G _` (strip_assume_tac o REWRITE_RULE[fagt_8_1_egmor_def]) >>
  rpt conj_tac
  >- (qpat_x_assum `SND m = _` (rewrite_tac o single o GSYM) >> first_assum ACCEPT_TAC)
  >- (rewrite_tac[c1020a_mt_def] >> conj_tac
      >- (`!y. y IN BIGUNION (IMAGE mm_T.carrier mm_SD) ==> (FST m).fVD y = dv y` by
            (simp_tac (srw_ss()) [PULL_EXISTS] >> metis_tac[]) >>
          qabbrev_tac `vt = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
          rewrite_tac[egmor_component_equality] >> simp_tac (srw_ss()) [FUN_EQ_THM] >>
          rpt conj_tac >> rpt gen_tac >> rw[] >> fs[])
      >> first_assum ACCEPT_TAC)
  >- (`(FST m).fVD (mm_addParameter_L.targetNA (MM_it 4)) = G.targetNA ((FST m).fENA (MM_it 4))` by
        (first_x_assum irule >> asm_simp_tac (srw_ss()) []) >>
      metis_tac[])
  >> `MM_it 4 IN mm_addParameter_L.ENA` by asm_simp_tac (srw_ss()) [] >> metis_tac[pairTheory.FST]
QED
