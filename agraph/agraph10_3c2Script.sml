Theory agraph10_3c2

Ancestors agraph8_14 agraph8_14Aux agraph10_2 agraph9_2 agraph9_1 agraph4_11c9 agraph4_11c8
  agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_2b algB_8 catA_1b catA_1 pred_set

(* aux for 10.3-c2: a two-sided inverse in AGraphs_ATG is in M *)
Theorem fagt_10_3_c2_aux_isoM:
  !SIG Sd zc TG G G' i j.
    INJ zc SIG.sorts UNIV /\ G IN (AGraphs_ATG SIG Sd zc TG).obj /\ G' IN (AGraphs_ATG SIG Sd zc TG).obj /\
    i IN (AGraphs_ATG SIG Sd zc TG).hom G G' /\ j IN (AGraphs_ATG SIG Sd zc TG).hom G' G /\
    (AGraphs_ATG SIG Sd zc TG).comp G G' G j i = (AGraphs_ATG SIG Sd zc TG).id G /\
    (AGraphs_ATG SIG Sd zc TG).comp G' G G' i j = (AGraphs_ATG SIG Sd zc TG).id G' ==>
    i IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >> irule fagt_4_11_c9_aux_isoM >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G`,`G'`] >> simp[fagt_A_9_def] >> metis_tac[]
QED

(* aux for 10.3-c2: identities of AGraphs_ATG are in M *)
Theorem fagt_10_3_c2_aux_idM:
  !SIG Sd zc TG G.
    INJ zc SIG.sorts UNIV /\ G IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (AGraphs_ATG SIG Sd zc TG).id G IN (AGraphs_ATG SIG Sd zc TG).hom G G /\
    (AGraphs_ATG SIG Sd zc TG).id G IN atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `(AGraphs_ATG SIG Sd zc TG).id G IN (AGraphs_ATG SIG Sd zc TG).hom G G` by
    fs[fagt_2_10_def] >>
  simp[] >> irule fagt_10_3_c2_aux_isoM >> simp[] >>
  qexistsl_tac [`G`,`G`,`(AGraphs_ATG SIG Sd zc TG).id G`] >> fs[fagt_2_10_def]
QED

(* aux for 10.3-c2: both pushout-side morphisms of a typed DPO step are in M *)
Theorem fagt_10_3_c2_aux_dpo:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
   A0 GL tL GK tK GR tR l r G m D k f H n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_dpo_step SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    D IN (AGraphs_ATG SIG Sd zc TG).obj /\ G IN (AGraphs_ATG SIG Sd zc TG).obj /\
    H IN (AGraphs_ATG SIG Sd zc TG).obj /\
    f IN (AGraphs_ATG SIG Sd zc TG).hom D G /\ g IN (AGraphs_ATG SIG Sd zc TG).hom D H /\
    f IN atg_M SIG Sd zc TG /\ g IN atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_9_2_def, fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `((((GK,A0),tK),(l,((GL,A0),tL)))) IN atg_M SIG Sd zc TG /\
   ((((GK,A0),tK),(r,((GR,A0),tR)))) IN atg_M SIG Sd zc TG` by
    simp[fagt_4_11_c8_aux_memM] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c9 >> ASM_REWRITE_TAC [] >> strip_tac >>
  `f IN atg_M SIG Sd zc TG` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> _`
       (qspecl_then [`((GK,A0),tK)`,`((GL,A0),tL)`,`D`,`G`,
                     `(((GK,A0),tK),l,(GL,A0),tL)`,`k`,`f`,`(((GL,A0),tL),m,G)`] mp_tac) >>
     ASM_REWRITE_TAC [] >> metis_tac[]) >>
  `g IN atg_M SIG Sd zc TG` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ _ ==> _`
       (qspecl_then [`((GK,A0),tK)`,`((GR,A0),tR)`,`D`,`H`,
                     `(((GK,A0),tK),r,(GR,A0),tR)`,`k`,`g`,`(((GR,A0),tR),n,H)`] mp_tac) >>
     ASM_REWRITE_TAC [] >> metis_tac[]) >>
  rpt (qpat_x_assum `is_pushout _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_A_17_def])) >>
  ASM_REWRITE_TAC []
QED

(* aux for 10.3-c2: both legs of a derived span (Def 10.2) are in M *)
Theorem fagt_10_3_c2_aux_span:
  INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
  INFINITE univ(:'ena) /\ INFINITE univ(:'eea) ==>
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) ts G0 D' Gn d0 d1.
    attr_derived_span SIG Sd zc TG ts G0 D' Gn d0 d1 ==>
    INJ zc SIG.sorts UNIV ==>
    G0 IN (AGraphs_ATG SIG Sd zc TG).obj /\ D' IN (AGraphs_ATG SIG Sd zc TG).obj /\
    Gn IN (AGraphs_ATG SIG Sd zc TG).obj /\
    d0 IN (AGraphs_ATG SIG Sd zc TG).hom D' G0 /\ d1 IN (AGraphs_ATG SIG Sd zc TG).hom D' Gn /\
    d0 IN atg_M SIG Sd zc TG /\ d1 IN atg_M SIG Sd zc TG
Proof
  strip_tac >> ho_match_mp_tac fagt_10_2_ind >> rpt conj_tac
  >- (rpt gen_tac >> rpt (disch_then strip_assume_tac) >> metis_tac[fagt_10_3_c2_aux_idM])
  >- (rpt gen_tac >> rpt (disch_then strip_assume_tac) >> rpt conj_tac >>
      TRY (metis_tac[fagt_10_3_c2_aux_idM]) >>
      irule fagt_10_3_c2_aux_isoM >> metis_tac[])
  >- (rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
      drule_all fagt_10_3_c2_aux_dpo >> simp[])
  >> rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  qpat_x_assum `INJ zc _ _ ==> _` (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  drule_all fagt_10_3_c2_aux_dpo >> strip_tac >>
  qpat_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  `d3 IN atg_M SIG Sd zc TG /\ d2 IN atg_M SIG Sd zc TG` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c9 >> ASM_REWRITE_TAC [] >>
     strip_tac >> metis_tac[]) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c8 >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (fs[fagt_2_10_def] >> NO_TAC) >> metis_tac[]
QED

(* aux for 10.3-c2: an image equals an intersection when every matching pair is hit *)
Theorem fagt_10_3_c2_aux_img:
  !c a1 fb d2 d3 Ds As Bs.
    (!y. y IN Ds ==> d2 y IN As /\ d3 y IN Bs /\ c y = a1 (d2 y) /\ c y = fb (d3 y)) /\
    (!a b. a IN As /\ b IN Bs /\ a1 a = fb b ==> ?y. y IN Ds /\ d2 y = a) ==>
    IMAGE c Ds = IMAGE a1 As INTER IMAGE fb Bs
Proof
  rw[EXTENSION] >> metis_tac[]
QED

(* aux for 10.3-c2: in a pullback along M every matching pair is hit, by comparison with Fact 8.14 *)
Theorem fagt_10_3_c2_aux_cmp:
  !SIG Sd zc TG (DA : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tD DnA tn DA' t' GA tG
   m1 mf m2 m3.
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((DA,tD),(DnA,tn),(DA',t'),(GA,tG))
      (((DA',t'),(m1,(GA,tG))), ((DnA,tn),(mf,(GA,tG))))
      (((DA,tD),(m3,(DnA,tn))), ((DA,tD),(m2,(DA',t')))) /\
    ((DnA,tn),(mf,(GA,tG))) IN atg_M SIG Sd zc TG ==>
    (!a b. a IN (FST DA').VG /\ b IN (FST DnA).VG /\ (FST m1).fVG a = (FST mf).fVG b ==>
           ?y. y IN (FST DA).VG /\ (FST m2).fVG y = a) /\
    (!a b. a IN (FST DA').VD /\ b IN (FST DnA).VD /\ (FST m1).fVD a = (FST mf).fVD b ==>
           ?y. y IN (FST DA).VD /\ (FST m2).fVD y = a) /\
    (!a b. a IN (FST DA').EG /\ b IN (FST DnA).EG /\ (FST m1).fEG a = (FST mf).fEG b ==>
           ?y. y IN (FST DA).EG /\ (FST m2).fEG y = a) /\
    (!a b. a IN (FST DA').ENA /\ b IN (FST DnA).ENA /\ (FST m1).fENA a = (FST mf).fENA b ==>
           ?y. y IN (FST DA).ENA /\ (FST m2).fENA y = a) /\
    (!a b. a IN (FST DA').EEA /\ b IN (FST DnA).EEA /\ (FST m1).fEEA a = (FST mf).fEEA b ==>
           ?y. y IN (FST DA).EEA /\ (FST m2).fEEA y = a) /\
    (!s a b. a IN (SND DA').carrier s /\ b IN (SND DnA).carrier s /\ SND m1 s a = SND mf s b ==>
           ?y. y IN (SND DA).carrier s /\ SND m2 s y = a)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `is_typed_attr_gmor SIG Sd zc TG DA' t' GA tG m1 /\
   is_M_typed_mor SIG Sd zc TG DnA tn GA tG mf` by
    fs[fagt_A_22_def, fagt_4_11_c8_aux_hom, fagt_4_11_c8_aux_memM] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`DA'`,`t'`,`DnA`,`tn`,`GA`,`tG`,`mf`,`m1`]
    mp_tac (CONJUNCT2 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qpat_x_assum `is_pullback (AGraphs_ATG SIG Sd zc TG) ((AG0,t0),_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  qpat_x_assum `is_pullback _ ((DA,tD),_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  first_x_assum (qspecl_then [`(AG0,t0)`,
     `((AG0,t0),(g,(DnA,tn)))`,
     `((AG0,t0),(f,(DA',t')))`] mp_tac) >>
  impl_tac >- (ASM_REWRITE_TAC [] >> metis_tac[]) >>
  disch_then (qx_choose_then `xx` strip_assume_tac o
               CONJUNCT1 o SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `xx IN (AGraphs_ATG SIG Sd zc TG).hom _ _`
    (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
  rename1 `is_typed_attr_gmor SIG Sd zc TG AG0 t0 DA tD mu` >>
  qpat_x_assum `xx = _` SUBST_ALL_TAC >>
  qpat_x_assum `_ = ((AG0,t0),f,DA',t')` mp_tac >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >> strip_tac >>
  `is_attr_gmor SIG Sd (FST AG0) (SND AG0) (FST DA) (SND DA) (FST mu) (SND mu)` by
    fs[fagt_8_7_mor_def, fagt_8_6_def] >>
  `(!p. p IN (FST AG0).VG ==> (FST m2).fVG ((FST mu).fVG p) = (FST f).fVG p) /\
   (!p. p IN (FST AG0).VD ==> (FST m2).fVD ((FST mu).fVD p) = (FST f).fVD p) /\
   (!p. p IN (FST AG0).EG ==> (FST m2).fEG ((FST mu).fEG p) = (FST f).fEG p) /\
   (!p. p IN (FST AG0).ENA ==> (FST m2).fENA ((FST mu).fENA p) = (FST f).fENA p) /\
   (!p. p IN (FST AG0).EEA ==> (FST m2).fEEA ((FST mu).fEEA p) = (FST f).fEEA p) /\
   (!s p. p IN (SND AG0).carrier s ==> SND m2 s (SND mu s p) = SND f s p)` by
    (qpat_x_assum `_ = f` (SUBST1_TAC o SYM) >> simp[egmor_comp_def]) >>
  qpat_x_assum `is_attr_gmor _ _ (FST AG0) _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def]) >>
  qpat_x_assum `apb _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [apb_def, epb_def, fagt_8_14_aux_spb]) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`?p. p IN (FST AG0).VG /\ (FST f).fVG p = a` by metis_tac[] >>
      qexists_tac `(FST mu).fVG p` >> metis_tac[])
  >- (`a IN (FST AG0).VD` by metis_tac[] >>
      `(FST f).fVD a = a` by
        (qpat_x_assum `(FST f).fVD = _` (fn th => REWRITE_TAC [th]) >>
         BETA_TAC >> metis_tac[]) >>
      qexists_tac `(FST mu).fVD a` >> metis_tac[])
  >- (`?p. p IN (FST AG0).EG /\ (FST f).fEG p = a` by metis_tac[] >>
      qexists_tac `(FST mu).fEG p` >> metis_tac[])
  >- (`?p. p IN (FST AG0).ENA /\ (FST f).fENA p = a` by metis_tac[] >>
      qexists_tac `(FST mu).fENA p` >> metis_tac[])
  >- (`?p. p IN (FST AG0).EEA /\ (FST f).fEEA p = a` by metis_tac[] >>
      qexists_tac `(FST mu).fEEA p` >> metis_tac[])
  >> `a IN (SND AG0).carrier s` by metis_tac[] >>
  `SND f s a = a` by
    (qpat_x_assum `SND f = _` (fn th => REWRITE_TAC [th]) >> BETA_TAC >> metis_tac[]) >>
  qexists_tac `SND mu s a` >> metis_tac[]
QED

(* aux for 10.3-c2: the commuting square of a pullback, componentwise *)
Theorem fagt_10_3_c2_aux_sq:
  !SIG Sd zc TG DA tD DnA tn DA' t' GA tG m1 mf m2 m3.
    INJ zc SIG.sorts UNIV /\
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((DA,tD),(DnA,tn),(DA',t'),(GA,tG))
      (((DA',t'),(m1,(GA,tG))), ((DnA,tn),(mf,(GA,tG))))
      (((DA,tD),(m3,(DnA,tn))), ((DA,tD),(m2,(DA',t')))) ==>
    (!y. y IN (FST DA).VG ==> (FST m2).fVG y IN (FST DA').VG /\ (FST m3).fVG y IN (FST DnA).VG /\
         (FST m1).fVG ((FST m2).fVG y) = (FST mf).fVG ((FST m3).fVG y)) /\
    (!y. y IN (FST DA).VD ==> (FST m2).fVD y IN (FST DA').VD /\ (FST m3).fVD y IN (FST DnA).VD /\
         (FST m1).fVD ((FST m2).fVD y) = (FST mf).fVD ((FST m3).fVD y)) /\
    (!y. y IN (FST DA).EG ==> (FST m2).fEG y IN (FST DA').EG /\ (FST m3).fEG y IN (FST DnA).EG /\
         (FST m1).fEG ((FST m2).fEG y) = (FST mf).fEG ((FST m3).fEG y)) /\
    (!y. y IN (FST DA).ENA ==> (FST m2).fENA y IN (FST DA').ENA /\ (FST m3).fENA y IN (FST DnA).ENA /\
         (FST m1).fENA ((FST m2).fENA y) = (FST mf).fENA ((FST m3).fENA y)) /\
    (!y. y IN (FST DA).EEA ==> (FST m2).fEEA y IN (FST DA').EEA /\ (FST m3).fEEA y IN (FST DnA).EEA /\
         (FST m1).fEEA ((FST m2).fEEA y) = (FST mf).fEEA ((FST m3).fEEA y)) /\
    (!s y. y IN (SND DA).carrier s ==> SND m2 s y IN (SND DA').carrier s /\
         SND m3 s y IN (SND DnA).carrier s /\
         SND m1 s (SND m2 s y) = SND mf s (SND m3 s y))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `INJ _ _ _` (fn th => fs[fagt_A_22_def, MATCH_MP (GEN_ALL fagt_4_11_c8_aux_hom) th]) >>
  qpat_x_assum `_ = _` mp_tac >>
  simp[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >> strip_tac >>
  fs[fagt_8_7_mor_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def,
     egmor_comp_def, FUN_EQ_THM, egmor_component_equality] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt conj_tac >>
  TRY (first_x_assum irule >> simp[] >> NO_TAC) >> metis_tac[]
QED

(* aux for 10.3-c2: the pullback object is the intersection of the two subobjects *)
Theorem fagt_10_3_c2_aux_inter:
  !SIG Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
   (DA : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tD DnA tn DA' t' GA tG m1 mf m2 m3.
    ((DnA,tn),(mf,(GA,tG))) IN atg_M SIG Sd zc TG /\
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((DA,tD),(DnA,tn),(DA',t'),(GA,tG))
      (((DA',t'),(m1,(GA,tG))), ((DnA,tn),(mf,(GA,tG))))
      (((DA,tD),(m3,(DnA,tn))), ((DA,tD),(m2,(DA',t')))) ==>
    IMAGE (\y. (FST m1).fVG ((FST m2).fVG y)) (FST DA).VG =
      IMAGE (FST m1).fVG (FST DA').VG INTER IMAGE (FST mf).fVG (FST DnA).VG /\
    IMAGE (\y. (FST m1).fVD ((FST m2).fVD y)) (FST DA).VD =
      IMAGE (FST m1).fVD (FST DA').VD INTER IMAGE (FST mf).fVD (FST DnA).VD /\
    IMAGE (\y. (FST m1).fEG ((FST m2).fEG y)) (FST DA).EG =
      IMAGE (FST m1).fEG (FST DA').EG INTER IMAGE (FST mf).fEG (FST DnA).EG /\
    IMAGE (\y. (FST m1).fENA ((FST m2).fENA y)) (FST DA).ENA =
      IMAGE (FST m1).fENA (FST DA').ENA INTER IMAGE (FST mf).fENA (FST DnA).ENA /\
    IMAGE (\y. (FST m1).fEEA ((FST m2).fEEA y)) (FST DA).EEA =
      IMAGE (FST m1).fEEA (FST DA').EEA INTER IMAGE (FST mf).fEEA (FST DnA).EEA /\
    !s. IMAGE (\y. SND m1 s (SND m2 s y)) ((SND DA).carrier s) =
        IMAGE (SND m1 s) ((SND DA').carrier s) INTER IMAGE (SND mf s) ((SND DnA).carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`DA`,`tD`,`DnA`,`tn`,`DA'`,`t'`,`GA`,`tG`,`m1`,`mf`,`m2`,`m3`]
    mp_tac fagt_10_3_c2_aux_cmp >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`DA`,`tD`,`DnA`,`tn`,`DA'`,`t'`,`GA`,`tG`,`m1`,`mf`,`m2`,`m3`]
    mp_tac fagt_10_3_c2_aux_sq >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  rpt conj_tac >> TRY gen_tac >>
  irule fagt_10_3_c2_aux_img
  >- (qexistsl_tac [`(FST m2).fVG`,`(FST m3).fVG`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`(FST m2).fVD`,`(FST m3).fVD`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`(FST m2).fEG`,`(FST m3).fEG`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`(FST m2).fENA`,`(FST m3).fENA`] >> simp[] >> metis_tac[])
  >- (qexistsl_tac [`(FST m2).fEEA`,`(FST m3).fEEA`] >> simp[] >> metis_tac[])
  >> qexistsl_tac [`SND m2 s`,`SND m3 s`] >> simp[] >> metis_tac[]
QED

(* Claim 10.3-c2 p209 l19 | deps: Def 10.2, Def 8.10, Fact 2.23 | proof: own *)
Theorem fagt_10_3_c2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) ts G0 d0
   (DA : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tD DnA tn DA' t' GA tG
   m1 mf m2 m3 A0 GL tL GK tK GR tR l r m k Gn1 n g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    attr_derived_span SIG Sd zc TG ts G0 (DA',t') (GA,tG) d0 ((DA',t'),(m1,(GA,tG))) /\
    attr_dpo_step SIG Sd zc TG A0 (GL,tL) (GK,tK) (GR,tR) l r
      (GA,tG) m (DnA,tn) k ((DnA,tn),(mf,(GA,tG))) Gn1 n g /\
    is_pullback (AGraphs_ATG SIG Sd zc TG) ((DA,tD),(DnA,tn),(DA',t'),(GA,tG))
      (((DA',t'),(m1,(GA,tG))), ((DnA,tn),(mf,(GA,tG))))
      (((DA,tD),(m3,(DnA,tn))), ((DA,tD),(m2,(DA',t')))) ==>
    ((DA,tD),(m2,(DA',t'))) IN atg_M SIG Sd zc TG /\
    ((DA,tD),(m3,(DnA,tn))) IN atg_M SIG Sd zc TG /\
    (AGraphs_ATG SIG Sd zc TG).comp (DA,tD) (DA',t') (GA,tG)
      ((DA',t'),(m1,(GA,tG))) ((DA,tD),(m2,(DA',t'))) IN atg_M SIG Sd zc TG /\
    IMAGE (\y. (FST m1).fVG ((FST m2).fVG y)) (FST DA).VG =
      IMAGE (FST m1).fVG (FST DA').VG INTER IMAGE (FST mf).fVG (FST DnA).VG /\
    IMAGE (\y. (FST m1).fVD ((FST m2).fVD y)) (FST DA).VD =
      IMAGE (FST m1).fVD (FST DA').VD INTER IMAGE (FST mf).fVD (FST DnA).VD /\
    IMAGE (\y. (FST m1).fEG ((FST m2).fEG y)) (FST DA).EG =
      IMAGE (FST m1).fEG (FST DA').EG INTER IMAGE (FST mf).fEG (FST DnA).EG /\
    IMAGE (\y. (FST m1).fENA ((FST m2).fENA y)) (FST DA).ENA =
      IMAGE (FST m1).fENA (FST DA').ENA INTER IMAGE (FST mf).fENA (FST DnA).ENA /\
    IMAGE (\y. (FST m1).fEEA ((FST m2).fEEA y)) (FST DA).EEA =
      IMAGE (FST m1).fEEA (FST DA').EEA INTER IMAGE (FST mf).fEEA (FST DnA).EEA /\
    (!s. IMAGE (\y. SND m1 s (SND m2 s y)) ((SND DA).carrier s) =
         IMAGE (SND m1 s) ((SND DA').carrier s) INTER IMAGE (SND mf s) ((SND DnA).carrier s)) /\
    (AGraphs_ATG SIG Sd zc TG).comp (DA,tD) (DA',t') G0 d0 ((DA,tD),(m2,(DA',t')))
      IN atg_M SIG Sd zc TG /\
    (AGraphs_ATG SIG Sd zc TG).comp (DA,tD) (DnA,tn) Gn1 g ((DA,tD),(m3,(DnA,tn)))
      IN atg_M SIG Sd zc TG
Proof
  rpt gen_tac >> strip_tac >>
  `attr_derived_span SIG Sd zc TG
     (SNOC ((A0,(GL,tL),(GK,tK),(GR,tR),l,r),((GA,tG),m,(DnA,tn),k,
            ((DnA,tn),(mf,(GA,tG))),Gn1,n,g)) ts)
     G0 (DA,tD) Gn1
     ((AGraphs_ATG SIG Sd zc TG).comp (DA,tD) (DA',t') G0 d0 ((DA,tD),(m2,(DA',t'))))
     ((AGraphs_ATG SIG Sd zc TG).comp (DA,tD) (DnA,tn) Gn1 g ((DA,tD),(m3,(DnA,tn))))` by
    (irule (List.nth (CONJUNCTS fagt_10_2_rules, 3)) >> metis_tac[]) >>
  qspecl_then [] mp_tac (INST_TYPE [alpha |-> ``:'o``] fagt_10_3_c2_aux_span) >>
  ASM_REWRITE_TAC [] >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_9_2_def, fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  qpat_x_assum `!SIG Sd zc TG ts. _` (fn h =>
    rpt (qpat_x_assum `attr_derived_span _ _ _ _ _ _ _ _ _ _` (fn th =>
      qpat_assum `INJ zc _ _` (fn hz => strip_assume_tac (MATCH_MP (MATCH_MP h th) hz))))) >>
  drule_all fagt_10_3_c2_aux_dpo >> strip_tac >>
  `((DA,tD),(m2,(DA',t'))) IN atg_M SIG Sd zc TG /\
   ((DA,tD),(m3,(DnA,tn))) IN atg_M SIG Sd zc TG` by
    (qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c9 >> ASM_REWRITE_TAC [] >>
     strip_tac >> metis_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`DA`,`tD`,`DnA`,`tn`,`DA'`,`t'`,`GA`,`tG`,`m1`,`mf`,`m2`,`m3`]
    mp_tac fagt_10_3_c2_aux_inter >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  ASM_REWRITE_TAC [] >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c8 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (fn th => irule (cj 3 th)) >>
  ASM_REWRITE_TAC [] >> metis_tac[]
QED
