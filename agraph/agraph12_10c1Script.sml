Theory agraph12_10c1

Ancestors agraph12_8 agraph12_2c3 agraph12_2c2 agraph9_6u1 agraph9_6u1a agraph9_21c3 agraph4_11c8 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11c1 catA_1 alist list pred_set

(* aux for 12.10-c1: the right-hand side R of addParameter as an object; its Method node is MM_it 1 *)
Definition c1210_R_def:
  c1210_R = ((mm_addParameter_R, mm_T), mm_addParameter_tR)
End

(* aux for 12.10-c1: P, one Method node MM_it 1, data part T_DSIG(X) as in R *)
Definition c1210_PG_def:
  c1210_PG = mm_gr mm_T mm_addParameter_F {MM_it 1} ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 12.10-c1 *)
Definition c1210_P_def:
  c1210_P = ((c1210_PG, mm_T), mm_ty mm_T mm_addParameter_typ c1210_PG)
End

(* aux for 12.10-c1: the types of S_2, R plus a second Method node MM_it 11 *)
Definition c1210_typ2_def:
  c1210_typ2 = mm_addParameter_typ ++ [(MM_it 11, MM_vg T_Method)]
End

(* aux for 12.10-c1: the graph of S_2 *)
Definition c1210_S2G_def:
  c1210_S2G = mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3; MM_it 11}
                {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
End

(* aux for 12.10-c1 *)
Definition c1210_S2_def:
  c1210_S2 = ((c1210_S2G, mm_T), mm_ty mm_T c1210_typ2 c1210_S2G)
End

(* aux for 12.10-c1: p : P -> S_2, the Method node to MM_it 11, identity on data *)
Definition c1210_pt_def:
  c1210_pt =
    (<| fVG := (\x. if x = MM_it 1 then MM_it 11 else ARB) ;
        fVD := (\x. if x IN c1210_PG.VD then x else ARB) ;
        fEG := (\e : mm_el. (ARB : mm_el)) ; fENA := (\e : mm_el. (ARB : mm_el)) ;
        fEEA := (\e : mm_el. (ARB : mm_el)) |>,
     (\s x. if x IN mm_T.carrier s then x else ARB))
End

(* aux for 12.10-c1 *)
Definition c1210_p2_def:
  c1210_p2 = (c1210_P, (c1210_pt, c1210_S2))
End

(* aux for 12.10-c1: the items and types of R *)
Theorem fagt_12_10_c1_aux_R:
  mm_addParameter_R.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_addParameter_R.EG = {MM_it 5; MM_it 6} /\
  mm_addParameter_R.ENA = {MM_it 7; MM_it 8; MM_it 9} /\
  mm_addParameter_R.EEA = {MM_it 10} /\
  (FST mm_addParameter_tR).fVG (MM_it 1) = MM_vg T_Method /\
  (FST mm_addParameter_tR).fVG (MM_it 2) = MM_vg T_Class /\
  (FST mm_addParameter_tR).fVG (MM_it 3) = MM_vg T_Parameter /\
  (FST mm_addParameter_tR).fEG (MM_it 5) = MM_eg T_param /\
  (FST mm_addParameter_tR).fEG (MM_it 6) = MM_eg T_type /\
  (FST mm_addParameter_tR).fENA (MM_it 7) = MM_ena T_noOfPars /\
  (FST mm_addParameter_tR).fENA (MM_it 8) = MM_ena T_pname /\
  (FST mm_addParameter_tR).fENA (MM_it 9) = MM_ena T_kind /\
  (FST (SND c1210_P)).fVG (MM_it 1) = MM_vg T_Method /\
  c1210_PG.EG = {} /\ c1210_PG.ENA = {} /\ c1210_PG.EEA = {} /\
  c1210_PG.VG = {MM_it 1}
Proof
  simp[mm_addParameter_tR_def, mm_addParameter_R_def, mm_ty_def, mm_gr_def, mm_fn_def,
       mm_addParameter_typ_def, c1210_P_def, c1210_PG_def, mm_addParameter_F_def]
QED

(* aux for 12.10-c1: a morphism of AGraphs_ATG preserves the types of graph items *)
Theorem fagt_12_10_c1_aux_ty:
  !SIG Sd zc TG G A t G' A' t' M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((G,A),t) ((G',A'),t') ==>
    ?m. M = (((G,A),t),(m,((G',A'),t'))) /\
        is_egmor G G' (FST m) /\
        (!v. v IN G.VG ==> (FST t').fVG ((FST m).fVG v) = (FST t).fVG v) /\
        (!e. e IN G.EG ==> (FST t').fEG ((FST m).fEG e) = (FST t).fEG e) /\
        (!e. e IN G.ENA ==> (FST t').fENA ((FST m).fENA e) = (FST t).fENA e) /\
        (!e. e IN G.EEA ==> (FST t').fEEA ((FST m).fEEA e) = (FST t).fEEA e)
Proof
  rpt gen_tac >> simp[fagt_12_2_c2_aux_hom] >> strip_tac >> simp[] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `_ = t` (SUBST_ALL_TAC o SYM) >> simp[egmor_comp_def]
QED

(* aux for 12.10-c1: s, p for S_1 = R: the identity of R and the inclusion of P *)
Definition c1210_s1_def:
  c1210_s1 = (c1210_R, (mm_inc mm_T mm_addParameter_R, c1210_R))
End

(* aux for 12.10-c1 *)
Definition c1210_p1_def:
  c1210_p1 = (c1210_P, (mm_inc mm_T c1210_PG, c1210_R))
End

(* aux for 12.10-c1: s for S_2, the inclusion of R *)
Definition c1210_s2_def:
  c1210_s2 = (c1210_R, (mm_inc mm_T mm_addParameter_R, c1210_S2))
End

(* aux for 12.10-c1: the side conditions of mm_gr for P, R and S_2 *)
Theorem fagt_12_10_c1_aux_ok:
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1} {} {} {} /\
  mm_ok mm_T mm_addParameter_F mm_addParameter_typ {MM_it 1; MM_it 2; MM_it 3}
    {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10} /\
  mm_ok mm_T mm_addParameter_F c1210_typ2 {MM_it 1; MM_it 2; MM_it 3}
    {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10} /\
  mm_ok mm_T mm_addParameter_F c1210_typ2 {MM_it 1; MM_it 2; MM_it 3; MM_it 11}
    {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
Proof
  simp[mm_addParameter_F_def, mm_addParameter_typ_def, c1210_typ2_def, mm_ok_def, mm_fn_def,
       mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, DISJ_IMP_THM, FORALL_AND_THM,
       SUBSET_DEF]
QED

(* aux for 12.10-c1: the typing of R does not see the extra entry of c1210_typ2 *)
Theorem fagt_12_10_c1_aux_ty2:
  mm_ty mm_T c1210_typ2 mm_addParameter_R = mm_addParameter_tR
Proof
  simp[mm_addParameter_tR_def, mm_ty_def, mm_addParameter_R_def, mm_gr_def,
       mm_addParameter_F_def, c1210_typ2_def, mm_fn_def, mm_addParameter_typ_def,
       egmor_component_equality, FUN_EQ_THM] >> rw[] >> simp[]
QED

(* aux for 12.10-c1: an M-morphism injective on data nodes and data is in the hom-set, M'_1 and M'_2 *)
Theorem fagt_12_10_c1_aux_mhom:
  !AG1 t1 AG2 t2 m.
    is_M_typed_mor mm_sig mm_SD I mm_TG AG1 t1 AG2 t2 m /\
    INJ (FST m).fVD (FST AG1).VD (FST AG2).VD /\
    (!s. INJ (SND m s) ((SND AG1).carrier s) ((SND AG2).carrier s)) ==>
    ((AG1,t1),(m,(AG2,t2))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (AG1,t1) (AG2,t2) /\
    ((AG1,t1),(m,(AG2,t2))) IN agM0 mm_sig mm_SD I mm_TG /\
    ((AG1,t1),(m,(AG2,t2))) IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt gen_tac >> strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `((AG1,t1),(m,(AG2,t2))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (AG1,t1) (AG2,t2)` by
    (simp[fagt_4_11_c8_aux_hom] >> fs[fagt_8_10_typed_def]) >>
  fs[fagt_8_10_typed_def, fagt_8_10_def] >>
  simp[agM0_def, agM2_def, inj_amor_def]
QED

(* aux for 12.10-c1: the inclusions built by mm_inc are injective on data nodes and data *)
Theorem fagt_12_10_c1_aux_incinj:
  !Fm V E NA EA V' E' NA' EA'.
    INJ (FST (mm_inc mm_T (mm_gr mm_T Fm V E NA EA))).fVD
        (mm_gr mm_T Fm V E NA EA).VD (mm_gr mm_T Fm V' E' NA' EA').VD /\
    !s. INJ (SND (mm_inc mm_T (mm_gr mm_T Fm V E NA EA)) s) (mm_T.carrier s) (mm_T.carrier s)
Proof
  rpt gen_tac >> PairCases_on `Fm` >>
  simp[mm_inc_def, egmor_id_def, mm_gr_def, INJ_DEF]
QED

(* aux for 12.10-c1: an inclusion of mm_gr graphs over addParameter's maps is a morphism in M'_1 and M'_2 *)
Theorem fagt_12_10_c1_aux_inc:
  !ty V E NA EA V' E' NA' EA'.
    mm_ok mm_T mm_addParameter_F ty V E NA EA /\
    mm_ok mm_T mm_addParameter_F ty V' E' NA' EA' /\
    V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
    let G = mm_gr mm_T mm_addParameter_F V E NA EA ;
        G' = mm_gr mm_T mm_addParameter_F V' E' NA' EA' ;
        M = (((G,mm_T), mm_ty mm_T ty G), (mm_inc mm_T G, ((G',mm_T), mm_ty mm_T ty G')))
    in M IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((G,mm_T), mm_ty mm_T ty G)
              ((G',mm_T), mm_ty mm_T ty G') /\
       M IN agM0 mm_sig mm_SD I mm_TG /\ M IN agM2 mm_sig mm_SD I mm_TG
Proof
  rpt gen_tac >> strip_tac >> simp[] >>
  irule fagt_12_10_c1_aux_mhom >> simp[fagt_12_10_c1_aux_incinj] >>
  irule (cj 1 fagt_9_6_u1_aux_incl) >>
  simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj]
QED

(* aux for 12.10-c1: R, P and S_2 are objects *)
Theorem fagt_12_10_c1_aux_objs:
  c1210_R IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1210_P IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1210_S2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  simp[c1210_R_def, c1210_P_def, c1210_S2_def, c1210_PG_def, c1210_S2G_def,
       mm_addParameter_R_def, mm_addParameter_tR_def] >>
  rpt conj_tac >> irule fagt_9_6_u1_aux_obj >>
  simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, fagt_12_10_c1_aux_ok]
QED

(* aux for 12.10-c1: instances of aux_inc for R in R, P in R, R in S_2, P in S_2 *)
Theorem fagt_12_10_c1_aux_incs:
  let M = (AGraphs_ATG mm_sig mm_SD I mm_TG) ; A0 = agM0 mm_sig mm_SD I mm_TG ;
      A2 = agM2 mm_sig mm_SD I mm_TG in
  c1210_s1 IN M.hom c1210_R c1210_R /\ c1210_s1 IN A0 /\ c1210_s1 IN A2 /\
  c1210_p1 IN M.hom c1210_P c1210_R /\ c1210_p1 IN A0 /\ c1210_p1 IN A2 /\
  c1210_s2 IN M.hom c1210_R c1210_S2 /\ c1210_s2 IN A0 /\ c1210_s2 IN A2
Proof
  assume_tac fagt_12_10_c1_aux_ok >>
  `c1210_s1 = (c1210_R, (mm_inc mm_T mm_addParameter_R, c1210_R)) /\
   c1210_p1 = (c1210_P, (mm_inc mm_T c1210_PG, c1210_R)) /\
   c1210_s2 = (c1210_R, (mm_inc mm_T mm_addParameter_R, c1210_S2))`
    by simp[c1210_s1_def, c1210_p1_def, c1210_s2_def] >>
  `c1210_R = ((mm_addParameter_R, mm_T), mm_ty mm_T mm_addParameter_typ mm_addParameter_R) /\
   c1210_P = ((c1210_PG, mm_T), mm_ty mm_T mm_addParameter_typ c1210_PG) /\
   c1210_S2 = ((c1210_S2G, mm_T), mm_ty mm_T c1210_typ2 c1210_S2G) /\
   mm_ty mm_T mm_addParameter_typ mm_addParameter_R =
     mm_ty mm_T c1210_typ2 mm_addParameter_R`
    by simp[c1210_R_def, c1210_P_def, c1210_S2_def, mm_addParameter_tR_def,
            fagt_12_10_c1_aux_ty2] >>
  qpat_x_assum `mm_ty _ _ _ = _` (assume_tac o REWRITE_RULE [mm_addParameter_R_def] o SYM) >>
  pop_assum (fn c1210_ty2_gr => ASM_REWRITE_TAC[] >>
  REWRITE_TAC[mm_addParameter_R_def, c1210_PG_def, c1210_S2G_def] >>
  qspecl_then [`c1210_typ2`, `{MM_it 1; MM_it 2; MM_it 3}`, `{MM_it 5; MM_it 6}`,
    `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`, `{MM_it 1; MM_it 2; MM_it 3}`,
    `{MM_it 5; MM_it 6}`, `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`]
    (assume_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF, fagt_12_10_c1_aux_ok, LET_THM])
    fagt_12_10_c1_aux_inc >>
  qspecl_then [`mm_addParameter_typ`, `{MM_it 1; MM_it 2; MM_it 3}`, `{MM_it 5; MM_it 6}`,
    `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`, `{MM_it 1; MM_it 2; MM_it 3}`,
    `{MM_it 5; MM_it 6}`, `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`]
    (assume_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF, fagt_12_10_c1_aux_ok, LET_THM])
    fagt_12_10_c1_aux_inc >>
  qspecl_then [`mm_addParameter_typ`, `{MM_it 1}`, `{}`, `{}`, `{}`,
    `{MM_it 1; MM_it 2; MM_it 3}`, `{MM_it 5; MM_it 6}`, `{MM_it 7; MM_it 8; MM_it 9}`,
    `{MM_it 10}`]
    (assume_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF, fagt_12_10_c1_aux_ok, LET_THM])
    fagt_12_10_c1_aux_inc >>
  qspecl_then [`c1210_typ2`, `{MM_it 1; MM_it 2; MM_it 3}`, `{MM_it 5; MM_it 6}`,
    `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`, `{MM_it 1; MM_it 2; MM_it 3; MM_it 11}`,
    `{MM_it 5; MM_it 6}`, `{MM_it 7; MM_it 8; MM_it 9}`, `{MM_it 10}`]
    (assume_tac o REWRITE_RULE [c1210_ty2_gr] o
     SIMP_RULE (srw_ss()) [SUBSET_DEF, fagt_12_10_c1_aux_ok, LET_THM])
    fagt_12_10_c1_aux_inc >>
  simp[])
QED

(* aux for 12.10-c1: the graph part of S for s : R -> S, p : P -> S; s injective, S = s(R) with p(1) = s(4), or S = s(R) plus a new node p(1) *)
Definition c1210_shape_def:
  c1210_shape (S : (mm_el, mm_el, mm_el, mm_el, mm_el) egraph) f g <=>
    INJ f.fVG mm_addParameter_R.VG S.VG /\ INJ f.fEG mm_addParameter_R.EG S.EG /\
    INJ f.fENA mm_addParameter_R.ENA S.ENA /\ INJ f.fEEA mm_addParameter_R.EEA S.EEA /\
    S.EG = IMAGE f.fEG mm_addParameter_R.EG /\ S.ENA = IMAGE f.fENA mm_addParameter_R.ENA /\
    S.EEA = IMAGE f.fEEA mm_addParameter_R.EEA /\
    ((g.fVG (MM_it 1) = f.fVG (MM_it 1) /\ S.VG = IMAGE f.fVG mm_addParameter_R.VG) \/
     (g.fVG (MM_it 1) NOTIN IMAGE f.fVG mm_addParameter_R.VG /\
      S.VG = g.fVG (MM_it 1) INSERT IMAGE f.fVG mm_addParameter_R.VG))
End

(* aux for 12.10-c1: every gluing of R and P has the graph part of S_1 or of S_2 *)
Theorem fagt_12_10_c1_aux_cls:
  !Mp S s p.
    (S,s,p) IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P ==>
    c1210_shape (FST (FST S)) (FST (FST (SND s))) (FST (FST (SND p)))
Proof
  rpt gen_tac >> simp[agraph_gluings_def] >> strip_tac >>
  PairCases_on `S'` >>
  `c1210_R = ((mm_addParameter_R, mm_T), mm_addParameter_tR)` by simp[c1210_R_def] >>
  `c1210_P = ((c1210_PG, mm_T), mm_ty mm_T mm_addParameter_typ c1210_PG)` by simp[c1210_P_def] >>
  fs[] >>
  qpat_x_assum `s IN _` (strip_assume_tac o MATCH_MP fagt_12_10_c1_aux_ty) >>
  qpat_x_assum `p IN _` (strip_assume_tac o MATCH_MP fagt_12_10_c1_aux_ty) >>
  gvs[agraph_jsurj_def] >>
  qabbrev_tac `f = FST m` >> qabbrev_tac `g = FST m'` >>
  `c1210_PG.VG = {MM_it 1} /\ c1210_PG.EG = {} /\ c1210_PG.ENA = {} /\ c1210_PG.EEA = {} /\
   (FST (mm_ty mm_T mm_addParameter_typ c1210_PG)).fVG (MM_it 1) = MM_vg T_Method`
    by simp[mm_ty_def, mm_gr_def, mm_fn_def, mm_addParameter_typ_def, c1210_PG_def,
            mm_addParameter_F_def] >>
  `mm_addParameter_R.EEA = {MM_it 10}` by simp[fagt_12_10_c1_aux_R] >>
  gvs[fagt_12_10_c1_aux_R, fagt_8_1_egmor_def] >>
  `S'2.fVG (f.fVG (MM_it 1)) = MM_vg T_Method /\ S'2.fVG (f.fVG (MM_it 2)) = MM_vg T_Class /\
   S'2.fVG (f.fVG (MM_it 3)) = MM_vg T_Parameter /\
   S'2.fEG (f.fEG (MM_it 5)) = MM_eg T_param /\ S'2.fEG (f.fEG (MM_it 6)) = MM_eg T_type /\
   S'2.fENA (f.fENA (MM_it 7)) = MM_ena T_noOfPars /\
   S'2.fENA (f.fENA (MM_it 8)) = MM_ena T_pname /\
   S'2.fENA (f.fENA (MM_it 9)) = MM_ena T_kind` by fs[fagt_12_10_c1_aux_R] >>
  qpat_x_assum `!v. _ ==> S'2.fVG _ = _` kall_tac >>
  qpat_x_assum `!e. _ ==> S'2.fEG _ = _` kall_tac >>
  qpat_x_assum `!e. _ ==> S'2.fENA _ = _` kall_tac >>
  simp[c1210_shape_def, INJ_DEF, EXTENSION] >>
  rpt conj_tac >> rpt strip_tac >>
  gvs[fagt_12_10_c1_aux_R] >>
  TRY (rfs[] >> NO_TAC) >>
  TRY (eq_tac >> strip_tac >> gvs[] >> metis_tac[]) >>
  `g.fVG (MM_it 1) <> f.fVG (MM_it 2) /\ g.fVG (MM_it 1) <> f.fVG (MM_it 3)` by
    (rpt strip_tac >>
     qpat_x_assum `S'2.fVG (g.fVG _) = _` mp_tac >> asm_rewrite_tac[] >> simp[]) >>
  Cases_on `g.fVG (MM_it 1) = f.fVG (MM_it 1)`
  >- (disj1_tac >> simp[] >> gen_tac >> eq_tac >> strip_tac >> gvs[] >> metis_tac[])
  >> disj2_tac >> rpt conj_tac
  >- (gen_tac >> strip_tac >> rpt strip_tac >> gvs[])
  >> gen_tac >> eq_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 12.10-c1: p : P -> S_2 is an M-morphism of AGraphs_ATG *)
Theorem fagt_12_10_c1_aux_pt:
  is_M_typed_mor mm_sig mm_SD I mm_TG
    (c1210_PG, mm_T) (mm_ty mm_T mm_addParameter_typ c1210_PG)
    (c1210_S2G, mm_T) (mm_ty mm_T c1210_typ2 c1210_S2G) c1210_pt
Proof
  assume_tac fagt_12_10_c1_aux_objs >>
  fs[c1210_P_def, c1210_S2_def] >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7, fagt_9_6_u1_aux_alg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_10_def] >>
  `is_attr_gmor mm_sig mm_SD c1210_PG mm_T c1210_S2G mm_T (FST c1210_pt) (SND c1210_pt)` by
    (fs[fagt_8_6_def, fagt_8_4_mor_def] >>
     simp[fagt_8_1_egmor_def, c1210_pt_def] >>
     simp[c1210_PG_def, c1210_S2G_def, mm_gr_def, mm_addParameter_F_def] >>
     rw[] >> metis_tac[]) >>
  `c1210_pt IN (AGraphs mm_sig mm_SD).hom (c1210_PG,mm_T) (c1210_S2G,mm_T)` by
    (simp[fagt_8_6_def] >> fs[]) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (fs[fagt_8_6_def] >> NO_TAC) >>
  TRY (simp[fagt_8_6_def, mm_ty_def, egmor_comp_def, c1210_pt_def,
            egmor_component_equality, FUN_EQ_THM] >>
       simp[c1210_PG_def, c1210_S2G_def, mm_gr_def, mm_addParameter_F_def, c1210_typ2_def,
            mm_addParameter_typ_def, mm_fn_def] >> rw[] >> gvs[] >> NO_TAC) >>
  simp[c1210_pt_def, c1210_PG_def, c1210_S2G_def, mm_gr_def, mm_addParameter_F_def,
       INJ_DEF, BIJ_DEF, SURJ_DEF] >> rw[] >> metis_tac[]
QED

(* aux for 12.10-c1: p : P -> S_2 is in the hom-set, M'_1 and M'_2 *)
Theorem fagt_12_10_c1_aux_p2:
  c1210_p2 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_P c1210_S2 /\
  c1210_p2 IN agM0 mm_sig mm_SD I mm_TG /\ c1210_p2 IN agM2 mm_sig mm_SD I mm_TG
Proof
  simp[c1210_p2_def, c1210_P_def, c1210_S2_def] >>
  irule fagt_12_10_c1_aux_mhom >> simp[fagt_12_10_c1_aux_pt] >>
  simp[c1210_pt_def, c1210_PG_def, c1210_S2G_def, mm_gr_def, mm_addParameter_F_def, INJ_DEF] >>
  rw[] >> metis_tac[]
QED

(* Claim 12.10-c1 p244 l35 | deps: Def 12.8, Ex 9.6, Fig 12.1 | proof: own *)
Theorem fagt_12_10_c1:
  !Mp. Mp = agM0 mm_sig mm_SD I mm_TG \/ Mp = agM2 mm_sig mm_SD I mm_TG ==>
    (!S s p. (S,s,p) IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P ==>
             c1210_shape (FST (FST S)) (FST (FST (SND s))) (FST (FST (SND p)))) /\
    (c1210_R, c1210_s1, c1210_p1) IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P /\
    (FST (FST (SND c1210_p1))).fVG (MM_it 1) = (FST (FST (SND c1210_s1))).fVG (MM_it 1) /\
    (c1210_S2, c1210_s2, c1210_p2) IN agraph_gluings mm_sig mm_SD I mm_TG Mp c1210_R c1210_P /\
    (FST (FST (SND c1210_p2))).fVG (MM_it 1) <> (FST (FST (SND c1210_s2))).fVG (MM_it 1)
Proof
  gen_tac >> disch_tac >>
  assume_tac fagt_12_10_c1_aux_objs >> assume_tac fagt_12_10_c1_aux_p2 >>
  assume_tac (SIMP_RULE std_ss [LET_THM] fagt_12_10_c1_aux_incs) >>
  `(FST (FST (SND c1210_p1))).fVG (MM_it 1) = MM_it 1 /\
   (FST (FST (SND c1210_s1))).fVG (MM_it 1) = MM_it 1 /\
   (FST (FST (SND c1210_s2))).fVG (MM_it 1) = MM_it 1 /\
   (FST (FST (SND c1210_p2))).fVG (MM_it 1) = MM_it 11` by
    simp[c1210_p1_def, c1210_s1_def, c1210_s2_def, c1210_p2_def, c1210_pt_def, mm_inc_def,
         egmor_id_def, c1210_PG_def, mm_gr_def, mm_addParameter_F_def, fagt_12_10_c1_aux_R] >>
  rpt conj_tac
  >- metis_tac[fagt_12_10_c1_aux_cls]
  >- (simp[agraph_gluings_def] >>
      `c1210_p1 IN Mp` by (qpat_x_assum `_ \/ _` strip_assume_tac >> gvs[]) >>
      gvs[] >>
      simp[agraph_jsurj_def, c1210_s1_def, c1210_R_def, mm_inc_def, egmor_id_def] >>
      metis_tac[])
  >- simp[]
  >- (simp[agraph_gluings_def] >>
      `c1210_p2 IN Mp` by (qpat_x_assum `_ \/ _` strip_assume_tac >> gvs[]) >>
      gvs[] >>
      simp[agraph_jsurj_def, c1210_s2_def, c1210_p2_def, c1210_R_def, c1210_S2_def,
           c1210_P_def, c1210_PG_def, c1210_S2G_def, mm_inc_def, egmor_id_def,
           c1210_pt_def, mm_gr_def, mm_addParameter_F_def, fagt_12_10_c1_aux_R,
           mm_addParameter_R_def] >> rw[] >>
      simp[RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >> gvs[])
  >> simp[]
QED
