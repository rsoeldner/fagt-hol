Theory agraph11_3c5

Ancestors algB_11on agraph11_3c4 agraph11_3c3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.3-c5: f_G of alpha, removing the tags of G *)
Definition untag_G_def:
  untag_G (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg) =
    <| fVG := (\a. if a IN tcar TG.VG A then telt a else ARB) ;
       fVD := (\a. if a IN tcar TG.VD A then telt a else ARB) ;
       fEG := (\a. if a IN tcar TG.EG A then telt a else ARB) ;
       fENA := (\a. if a IN tcar TG.ENA A then telt a else ARB) ;
       fEEA := (\a. if a IN tcar TG.EEA A then telt a else ARB) |>
End

(* aux for 11.3-c5: f_D of alpha *)
Definition untag_D_def:
  untag_D (DSIG : ('o, 's) alg_sig) (A : ('s, 'o + 's agsig_op, 's) alg) =
    \s a. if a IN finv_Dcar DSIG A s then telt a else ARB
End

(* aux for 11.3-c5: alpha_P : G(F(P)) -> P *)
Definition gfa_def:
  gfa DSIG TG P =
    (gobj DSIG TG (fobj DSIG TG P),
     ((untag_G TG (fobj DSIG TG P), untag_D DSIG (fobj DSIG TG P)), P))
End

(* aux for 11.3-c5: f_G of the inverse of alpha, tagging by the type *)
Definition retag_G_def:
  retag_G (G : ('s, 's, 's, 's, 's) egraph)
          (fT : ('s, 's, 's, 's, 's, 's, 's, 's, 's, 's) egmor) =
    <| fVG := (\x. if x IN G.VG then tagp (fT.fVG x, x) else ARB) ;
       fVD := (\x. if x IN G.VD then tagp (fT.fVD x, x) else ARB) ;
       fEG := (\x. if x IN G.EG then tagp (fT.fEG x, x) else ARB) ;
       fENA := (\x. if x IN G.ENA then tagp (fT.fENA x, x) else ARB) ;
       fEEA := (\x. if x IN G.EEA then tagp (fT.fEEA x, x) else ARB) |>
End

(* aux for 11.3-c5: f_D of the inverse of alpha *)
Definition retag_D_def:
  retag_D (D : ('s, 'o, 's) alg) = \s x. if x IN D.carrier s then tagp (s, x) else ARB
End

(* aux for 11.3-c5: the inverse of alpha_P *)
Definition gfa_inv_def:
  gfa_inv DSIG TG P =
    (P, ((retag_G (FST (FST P)) (FST (SND P)), retag_D (SND (FST P))),
         gobj DSIG TG (fobj DSIG TG P)))
End

(* aux for 11.3-c5: a data value is typed by its sort *)
Theorem fagt_11_3_c5_aux_dt:
  !DSIG Sd zc TG G D t s x.
    is_typed_attr_graph DSIG Sd zc TG (G, D) t /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    s IN Sd /\ x IN D.carrier s ==>
    (FST t).fVD x = s /\ SND t s x = s /\ x IN G.VD /\ s IN DSIG.sorts
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  `s IN DSIG.sorts` by fs[SUBSET_DEF] >>
  `SND t s x IN (final_alg_on zc DSIG).carrier s` by fs[fagt_B_8_def] >>
  fs[fagt_B_11_def] >>
  rfs[final_alg_on_carrier] >> simp[PULL_EXISTS] >> metis_tac[]
QED

(* aux for 11.3-c5: the carriers of G(F(P)) *)
Theorem fagt_11_3_c5_aux_car:
  !DSIG Sd zc TG G D t.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_typed_attr_graph DSIG Sd zc TG (G, D) (t : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor # ('s -> 's -> 's)) ==>
    tcar TG.VG (falg DSIG TG G D (FST t)) = IMAGE (\x. tagp ((FST t).fVG x, x)) G.VG /\
    tcar TG.EG (falg DSIG TG G D (FST t)) = IMAGE (\x. tagp ((FST t).fEG x, x)) G.EG /\
    tcar TG.ENA (falg DSIG TG G D (FST t)) = IMAGE (\x. tagp ((FST t).fENA x, x)) G.ENA /\
    tcar TG.EEA (falg DSIG TG G D (FST t)) = IMAGE (\x. tagp ((FST t).fEEA x, x)) G.EEA /\
    tcar TG.VD (falg DSIG TG G D (FST t)) = IMAGE (\x. tagp ((FST t).fVD x, x)) G.VD /\
    !s. finv_Dcar DSIG (falg DSIG TG G D (FST t)) s = IMAGE (\x. tagp (s, x)) (D.carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_3_c1_aux_typ >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `is_attr_graph DSIG Sd G D` by fs[fagt_8_7_def, fagt_8_6_def] >>
  `!s. s IN TG.VD ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\
       s NOTIN TG.EEA /\ s IN DSIG.sorts` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `!s. s NOTIN DSIG.sorts ==> D.carrier s = {}` by fs[fagt_B_7_def] >>
  fs[fagt_8_1_egmor_def] >>
  `!s. (s IN TG.EG ==> s NOTIN TG.VG) /\ (s IN TG.ENA ==> s NOTIN TG.VG /\ s NOTIN TG.EG) /\
       (s IN TG.EEA ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA)` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `!s. s IN DSIG.sorts ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\
       s NOTIN TG.EEA` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `!s x. s IN Sd /\ x IN D.carrier s ==>
         (FST t).fVD x = s /\ SND t s x = s /\ x IN G.VD /\ s IN DSIG.sorts` by
    (rpt gen_tac >> strip_tac >>
     qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`G`,`D`,`t`,`s`,`x`] mp_tac fagt_11_3_c5_aux_dt >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  rpt conj_tac >> TRY gen_tac >>
  simp[EXTENSION, tcar_def, finv_Dcar_def, falg_def, PULL_EXISTS] >>
  rw[] >> eq_tac >> strip_tac >> gvs[] >>
  TRY (qpat_x_assum `_ IN fcar _ _ _ _ _` mp_tac >> simp[fcar_def] >>
       strip_tac >> gvs[]) >>
  TRY (irule_at Any EQ_REFL) >> simp[fcar_def] >>
  metis_tac[]
QED

(* aux for 11.3-c5: alpha_P is a morphism G(F(P)) -> P *)
Theorem fagt_11_3_c5_aux_hom:
  !(DSIG : ('o, 's) alg_sig) Sd zc TG (G : ('s,'s,'s,'s,'s) egraph) (D : ('s,'o,'s) alg) t.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_typed_attr_graph DSIG Sd zc TG (G, D) (t : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor # ('s -> 's -> 's)) ==>
    gfa DSIG TG ((G,D),t) IN (AGraphs_ATG DSIG Sd zc TG).hom
      (gobj DSIG TG (fobj DSIG TG ((G,D),t))) ((G,D),t)
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN TG.VD /\ x IN D.carrier s ==> (FST t).fVD x = s /\ x IN G.VD /\
         SND t s x = s` by
    metis_tac[fagt_11_3_c5_aux_dt] >>
  drule_all fagt_11_3_c5_aux_car >> strip_tac >>
  `wf_egraph G` by metis_tac[fagt_11_3_c1_aux_typ] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`, `G`, `D`, `t`] mp_tac fagt_11_3_c1 >>
  impl_tac >- fs[tgdisj_def] >> strip_tac >>
  `is_attr_type_graph DSIG Sd zc TG` by fs[fagt_8_7_def] >>
  `is_typed_attr_graph DSIG Sd zc TG
     (finv_G TG (falg DSIG TG G D (FST t)), finv_D DSIG (falg DSIG TG G D (FST t)))
     (finv_t DSIG TG (falg DSIG TG G D (FST t)))` by metis_tac[fagt_11_3_c3] >>
  drule fagt_11_3_c1_aux_typ >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qabbrev_tac `A = falg DSIG TG G D (FST t)` >>
  simp[fagt_8_8_def, fagt_A_5_def, gfa_def, gobj_def, fobj_def] >>
  fs[fagt_8_7_def] >>
  `is_hom DSIG D (final_alg_on zc DSIG) (SND t) /\ is_egmor G TG (FST t)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (simp[fagt_8_6_def, fagt_8_4_mor_def] >> fs[fagt_8_6_def] >>
      fs[fagt_8_4_mor_def] >> rpt conj_tac
      >- (fs[fagt_8_1_egmor_def] >>
          simp[fagt_8_1_egmor_def, finv_G_def, untag_G_def, PULL_EXISTS] >>
          qpat_x_assum `wf_egraph G` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
          rw[] >> gvs[] >> metis_tac[])
      >- (`is_alg DSIG D` by fs[fagt_B_8_def] >>
          simp[fagt_B_8_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
          >- (rpt strip_tac >>
              qpat_x_assum `!s. finv_Dcar _ _ _ = _`
                (fn th => fs[finv_D_def, untag_D_def, th]) >> gvs[])
          >- (rpt strip_tac >>
              qpat_x_assum `!s. finv_Dcar _ _ _ = _`
                (fn th => fs[finv_D_def, untag_D_def, th]) >>
              rw[] >> metis_tac[])
          >> rpt strip_tac >>
          `set w SUBSET DSIG.sorts /\ s IN DSIG.sorts` by
            metis_tac[fagt_11_3_c3_aux_uniq] >>
          `(@s'. ?w'. op IN DSIG.ops (w',s')) = s` by
            metis_tac[fagt_11_3_c3_aux_sel] >>
          `!i. i < LENGTH w ==> ?y. EL i args = tagp (EL i w, y) /\
                                    y IN D.carrier (EL i w)` by
            (rpt strip_tac >> first_x_assum drule >> simp[finv_D_def] >>
             metis_tac[]) >>
          `!i. i < LENGTH w ==> telt (EL i args) IN D.carrier (EL i w) /\
               untag_D DSIG A (EL i w) (EL i args) = telt (EL i args)` by
            (rpt strip_tac >> first_x_assum drule >> strip_tac >>
             simp[untag_D_def]) >>
          `(finv_D DSIG A).opfn op args = tagp (s, A.opfn (INL op) (MAP telt args))` by
            (simp[finv_D_def] >> IF_CASES_TAC >> fs[finv_D_def] >> metis_tac[]) >>
          `A.opfn (INL op) (MAP telt args) = D.opfn op (MAP telt args)` by
            (first_x_assum irule >> simp[EL_MAP] >>
             qexistsl_tac [`s`, `w`] >> simp[EL_MAP]) >>
          `D.opfn op (MAP telt args) IN D.carrier s` by
            (fs[fagt_B_7_def] >> first_x_assum irule >> simp[EL_MAP] >>
             qexists_tac `w` >> simp[EL_MAP]) >>
          simp[untag_D_def] >> AP_TERM_TAC >>
          simp[LIST_EQ_REWRITE, EL_MAP])
      >> rpt strip_tac >> fs[finv_D_def] >> gvs[] >>
         `(FST t).fVD x' = s /\ x' IN G.VD` by metis_tac[] >>
         simp[untag_G_def, untag_D_def] >> metis_tac[])
  >> simp[fagt_8_6_def, egmor_comp_def, finv_t_def, untag_G_def, untag_D_def,
          FUN_EQ_THM, finv_G_def, finv_D_def] >>
     `!s x. x IN D.carrier s ==> SND t s x = s` by
       (rpt strip_tac >>
        `SND t s x IN (final_alg_on zc DSIG).carrier s` by fs[fagt_B_8_def] >>
        fs[fagt_B_11_def] >>
        `s IN DSIG.sorts` by
          (CCONTR_TAC >> `is_alg DSIG D` by fs[fagt_B_8_def] >>
           `D.carrier s = {}` by fs[fagt_B_7_def] >> fs[]) >>
        `zc s = s` by metis_tac[] >>
        qpat_x_assum `SND t s x IN _` mp_tac >>
        drule_then (qspec_then `zc` assume_tac) final_alg_on_carrier >> simp[]) >>
     rw[] >> gvs[] >> fs[fagt_8_1_egmor_def] >>
     metis_tac[]
QED

(* aux for 11.3-c5: the inverse of alpha_P is a morphism P -> G(F(P)) *)
Theorem fagt_11_3_c5_aux_inv:
  !(DSIG : ('o, 's) alg_sig) Sd zc TG (G : ('s,'s,'s,'s,'s) egraph) (D : ('s,'o,'s) alg) t.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_typed_attr_graph DSIG Sd zc TG (G, D) t ==>
    gfa_inv DSIG TG ((G,D),t) IN (AGraphs_ATG DSIG Sd zc TG).hom
      ((G,D),t) (gobj DSIG TG (fobj DSIG TG ((G,D),t)))
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN TG.VD /\ x IN D.carrier s ==> (FST t).fVD x = s /\ x IN G.VD /\
         SND t s x = s` by metis_tac[fagt_11_3_c5_aux_dt] >>
  drule_all fagt_11_3_c5_aux_car >> strip_tac >>
  `wf_egraph G` by metis_tac[fagt_11_3_c1_aux_typ] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`, `G`, `D`, `t`] mp_tac fagt_11_3_c1 >>
  impl_tac >- fs[tgdisj_def] >> strip_tac >>
  `is_attr_type_graph DSIG Sd zc TG` by fs[fagt_8_7_def] >>
  `is_typed_attr_graph DSIG Sd zc TG
     (finv_G TG (falg DSIG TG G D (FST t)), finv_D DSIG (falg DSIG TG G D (FST t)))
     (finv_t DSIG TG (falg DSIG TG G D (FST t)))` by metis_tac[fagt_11_3_c3] >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qabbrev_tac `A = falg DSIG TG G D (FST t)` >>
  simp[fagt_8_8_def, fagt_A_5_def, gfa_inv_def, gobj_def, fobj_def] >>
  fs[fagt_8_7_def] >>
  `is_hom DSIG D (final_alg_on zc DSIG) (SND t) /\ is_egmor G TG (FST t)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `!s x. x IN D.carrier s ==> SND t s x = s` by
       (rpt strip_tac >>
        `SND t s x IN (final_alg_on zc DSIG).carrier s` by fs[fagt_B_8_def] >>
        fs[fagt_B_11_def] >>
        `s IN DSIG.sorts` by
          (CCONTR_TAC >> `is_alg DSIG D` by fs[fagt_B_8_def] >>
           `D.carrier s = {}` by fs[fagt_B_7_def] >> fs[]) >>
        `zc s = s` by metis_tac[] >>
        qpat_x_assum `SND t s x IN _` mp_tac >>
        drule_then (qspec_then `zc` assume_tac) final_alg_on_carrier >> simp[]) >>
  conj_tac
  >- (fs[fagt_8_6_def, fagt_8_4_mor_def] >> rpt conj_tac
      >- (qpat_x_assum `is_egmor G TG _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
          qpat_x_assum `wf_egraph G` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
          simp[fagt_8_1_egmor_def, retag_G_def, finv_G_def] >> rw[] >> gvs[])
      >- (`is_alg DSIG D /\ is_alg DSIG (finv_D DSIG A)` by fs[fagt_B_8_def] >>
          simp[fagt_B_8_def] >> rpt conj_tac
          >- (rpt strip_tac >> fs[retag_D_def, finv_D_def])
          >- simp[retag_D_def]
          >> rpt strip_tac >>
          `set w SUBSET DSIG.sorts /\ s IN DSIG.sorts` by metis_tac[fagt_11_3_c3_aux_uniq] >>
          `(@s'. ?w'. op IN DSIG.ops (w',s')) = s` by metis_tac[fagt_11_3_c3_aux_sel] >>
          `D.opfn op args IN D.carrier s` by
            (fs[fagt_B_7_def] >> first_x_assum irule >> qexists_tac `w` >> simp[]) >>
          `GENLIST (\i. retag_D D (EL i w) (EL i args)) (LENGTH w) =
           MAP2 (\s x. tagp (s,x)) w args` by
            simp[LIST_EQ_REWRITE, EL_MAP2, retag_D_def] >>
          `MAP telt (MAP2 (\s x. tagp (s,x)) w args) = args` by
            simp[LIST_EQ_REWRITE, EL_MAP, EL_MAP2] >>
          `A.opfn (INL op) args = D.opfn op args` by
            (first_x_assum irule >> qexistsl_tac [`s`, `w`] >> simp[]) >>
          simp[retag_D_def, finv_D_def] >>
          IF_CASES_TAC >> simp[] >> pop_assum mp_tac >> simp[] >>
          disch_then (qspecl_then [`w`, `s`] mp_tac) >> simp[EL_MAP2] >>
          strip_tac >> pop_assum (qspec_then `EL i args` mp_tac) >> gvs[EL_MAP2])
      >> rpt strip_tac >> simp[retag_G_def, retag_D_def] >> metis_tac[])
  >> `?tG tD. t = (tG, tD)` by metis_tac[pairTheory.PAIR] >> gvs[] >>
     qpat_x_assum `is_egmor G TG _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
     `!s x. x NOTIN D.carrier s ==> tD s x = ARB` by fs[fagt_B_8_def] >>
     simp[fagt_8_6_def, egmor_comp_def, finv_t_def, retag_G_def, retag_D_def,
          egmor_component_equality, FUN_EQ_THM] >>
     rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 11.3-c5: alpha_P after its inverse is the identity of P *)
Theorem fagt_11_3_c5_aux_id1:
  !(DSIG : ('o, 's) alg_sig) Sd zc TG (G : ('s,'s,'s,'s,'s) egraph) (D : ('s,'o,'s) alg) t.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_typed_attr_graph DSIG Sd zc TG (G, D) t ==>
    (AGraphs_ATG DSIG Sd zc TG).comp ((G,D),t) (gobj DSIG TG (fobj DSIG TG ((G,D),t))) ((G,D),t)
      (gfa DSIG TG ((G,D),t)) (gfa_inv DSIG TG ((G,D),t)) =
    (AGraphs_ATG DSIG Sd zc TG).id ((G,D),t)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_11_3_c5_aux_car >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qabbrev_tac `A = falg DSIG TG G D (FST t)` >>
  simp[fagt_8_8_def, fagt_A_5_def, gfa_def, gfa_inv_def, gobj_def, fobj_def,
       fagt_8_6_def, egmor_comp_def, egmor_id_def, egmor_component_equality,
       FUN_EQ_THM, untag_G_def, untag_D_def, retag_G_def, retag_D_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 11.3-c5: the inverse after alpha_P is the identity of G(F(P)) *)
Theorem fagt_11_3_c5_aux_id2:
  !(DSIG : ('o, 's) alg_sig) Sd zc TG (G : ('s,'s,'s,'s,'s) egraph) (D : ('s,'o,'s) alg) t.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_typed_attr_graph DSIG Sd zc TG (G, D) t ==>
    (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG (fobj DSIG TG ((G,D),t))) ((G,D),t)
      (gobj DSIG TG (fobj DSIG TG ((G,D),t)))
      (gfa_inv DSIG TG ((G,D),t)) (gfa DSIG TG ((G,D),t)) =
    (AGraphs_ATG DSIG Sd zc TG).id (gobj DSIG TG (fobj DSIG TG ((G,D),t)))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_11_3_c5_aux_car >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qabbrev_tac `A = falg DSIG TG G D (FST t)` >>
  simp[fagt_8_8_def, fagt_A_5_def, gfa_def, gfa_inv_def, gobj_def, fobj_def,
       fagt_8_6_def, egmor_comp_def, egmor_id_def, egmor_component_equality,
       FUN_EQ_THM, untag_G_def, untag_D_def, retag_G_def, retag_D_def,
       finv_G_def, finv_D_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 11.3-c5: naturality of alpha *)
Theorem fagt_11_3_c5_aux_nat:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s,'s,'s,'s,'s) egraph) P Q M.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ tgdisj DSIG TG /\ TG.VD = Sd /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\ M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG (fobj DSIG TG P)) P Q M (gfa DSIG TG P) =
    (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG (fobj DSIG TG P))
      (gobj DSIG TG (fobj DSIG TG Q)) Q (gfa DSIG TG Q)
      (gmor DSIG TG (fobj DSIG TG P) (fobj DSIG TG Q) (fmor TG M))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >> gvs[] >>
  `!s x. s IN TG.VD /\ x IN D1.carrier s ==> (FST t1).fVD x = s /\ x IN G1.VD` by
    metis_tac[fagt_11_3_c5_aux_dt] >>
  `!s x. s IN TG.VD /\ x IN D2.carrier s ==> (FST t2).fVD x = s /\ x IN G2.VD` by
    metis_tac[fagt_11_3_c5_aux_dt] >>
  `!s x. x IN D1.carrier s ==> fD s x IN D2.carrier s` by fs[fagt_B_8_def] >>
  qspecl_then [`DSIG`, `TG.VD`, `zc`, `TG`, `G1`, `D1`, `t1`] mp_tac fagt_11_3_c5_aux_car >>
  simp[] >> strip_tac >>
  qspecl_then [`DSIG`, `TG.VD`, `zc`, `TG`, `G2`, `D2`, `t2`] mp_tac fagt_11_3_c5_aux_car >>
  simp[] >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qpat_x_assum `is_egmor G1 G2 _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  simp[fagt_8_8_def, fagt_A_5_def, gfa_def, gmor_def, gobj_def, fobj_def,
       fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM,
       finv_G_def] >> rpt conj_tac >>
  `!s. (s IN TG.EG ==> s NOTIN TG.VG) /\ (s IN TG.ENA ==> s NOTIN TG.VG /\ s NOTIN TG.EG) /\
       (s IN TG.EEA ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA) /\
       (s IN TG.VD ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s NOTIN TG.EEA)` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >>
     `TG.VD SUBSET DSIG.sorts` by metis_tac[fagt_11_3_c3_aux_atg] >>
     fs[SUBSET_DEF] >> metis_tac[]) >>
  `is_alg DSIG D1` by fs[fagt_B_8_def] >>
  `!s. s NOTIN DSIG.sorts ==> D1.carrier s = {}` by fs[fagt_B_7_def] >>
  `!s x. x IN D1.carrier s ==> s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s NOTIN TG.EEA` by
    (rpt gen_tac >> strip_tac >> `s IN DSIG.sorts` by metis_tac[NOT_IN_EMPTY] >>
     fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  `!x. x IN G1.VD ==> ?s. s IN TG.VD /\ x IN D1.carrier s` by
    (qpat_x_assum `is_typed_attr_graph _ _ _ _ (G1,D1) _` mp_tac >>
     simp[fagt_8_7_def, fagt_8_6_def, fagt_8_4_def, PULL_EXISTS] >> metis_tac[]) >>
  qpat_x_assum `is_typed_attr_graph _ _ _ _ (G1,D1) _` (strip_assume_tac o
    SIMP_RULE (srw_ss()) [fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_typed_attr_graph _ _ _ _ (G2,D2) _` (strip_assume_tac o
    SIMP_RULE (srw_ss()) [fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def]) >>
  qpat_x_assum `!s x s' x'. _` (fn th => assume_tac th >> RULE_ASSUM_TAC (REWRITE_RULE [th]) >>
    assume_tac th) >>
  rpt (qpat_x_assum `!s. s IN DSIG.sorts ==> zc s = s` kall_tac) >>
  rpt strip_tac >> rw[untag_G_def, ginv_G_def, untag_D_def, ginv_D_def, finv_D_def] >>
  rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `is_hom _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN (AGraphs_ATG _ _ _ _).hom _ _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_sourceG _ e) = _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_targetG _ e) = _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_sourceNA _ e) = _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_targetNA _ e) = _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_sourceEA _ e) = _` kall_tac) >>
  rpt (qpat_x_assum `!e. _ ==> _ (egraph_targetEA _ e) = _` kall_tac) >>
  rw[fmor_def, fmap_def, falg_def, fcar_def] >>
  rpt (qpat_x_assum `tcar _ _ = _` kall_tac) >>
  rpt (qpat_x_assum `!s. finv_Dcar _ _ _ = _` kall_tac) >>
  qpat_x_assum `!s x s' x'. _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >>
    REWRITE_TAC [th] >> assume_tac th) >>
  fs[fmor_def, fmap_def, fcar_def] >> rw[] >> gvs[] >> metis_tac[]
QED

(* Claim 11.3-c5 p223 l3 | deps: Claim 11.3-c1, Claim 11.3-c2, Claim 11.3-c3, Claim 11.3-c4 | proof: own *)
Theorem fagt_11_3_c5:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    (!P. P IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
       iso (AGraphs_ATG DSIG Sd zc TG) (gobj DSIG TG (fobj DSIG TG P)) P (gfa DSIG TG P)) /\
    (!P Q M. M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
       (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG (fobj DSIG TG P)) P Q M (gfa DSIG TG P) =
       (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG (fobj DSIG TG P))
         (gobj DSIG TG (fobj DSIG TG Q)) Q (gfa DSIG TG Q)
         (gmor DSIG TG (fobj DSIG TG P) (fobj DSIG TG Q) (fmor TG M)))
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG /\ TG.VD = Sd` by
    (fs[tgdisj_def] >> metis_tac[fagt_11_3_c3_aux_atg]) >>
  conj_tac
  >- (rpt strip_tac >>
      `?G D t. P = ((G,D),t)` by metis_tac[pairTheory.PAIR] >>
      gvs[] >>
      `is_typed_attr_graph DSIG TG.VD zc TG (G,D) t` by
        fs[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def] >>
      simp[fagt_A_9_def] >>
      `gfa DSIG TG ((G,D),t) IN (AGraphs_ATG DSIG TG.VD zc TG).hom
         (gobj DSIG TG (fobj DSIG TG ((G,D),t))) ((G,D),t)` by
        metis_tac[fagt_11_3_c5_aux_hom] >>
      rpt conj_tac >> TRY (fs[fagt_8_8_def, fagt_A_5_def] >> NO_TAC) >>
      qexists_tac `gfa_inv DSIG TG ((G,D),t)` >> rpt conj_tac
      >- (irule fagt_11_3_c5_aux_inv >> simp[])
      >- (irule fagt_11_3_c5_aux_id1 >> simp[])
      >> irule fagt_11_3_c5_aux_id2 >> simp[])
  >> rpt strip_tac >> irule fagt_11_3_c5_aux_nat >> gvs[]
QED
