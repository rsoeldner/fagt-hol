Theory hlr4_25g

Ancestors hlr4_25f hlr4_25e hlr4_25d hlr4_25c hlr4_25b hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: membership in the class of injective net morphisms *)
Theorem fagt_4_25_aux_47:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (f : ('p,'p,'t,'t) ptmor).
    (A,(f,B)) IN ahlnets_M <=> wf_ahlnet A /\ wf_ahlnet B /\ inj_ahlmor A B f
Proof
  simp[ahlnets_M_def]
QED

(* aux for 4.25: composition and decomposition of injective net morphisms *)
Theorem fagt_4_25_aux_48:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (C : ('aa,'oo,'p,'ss,'t,'vv) ahlnet)
     (f : ('p,'p,'t,'t) ptmor) (g : ('p,'p,'t,'t) ptmor).
    ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al C /\ is_ahlmor A B f /\ is_ahlmor B C g ==>
    (inj_ahlmor A B f /\ inj_ahlmor B C g ==> inj_ahlmor A C (ahlmor_comp A g f)) /\
    (inj_ahlmor A C (ahlmor_comp A g f) ==> inj_ahlmor A B f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ahlmor A C (ahlmor_comp A g f)` by
    (mp_tac fagt_4_25_aux_cat >>
     simp_tac bool_ss [fagt_2_10_def, fagt_4_25_aux_51] >> metis_tac[]) >>
  `(!p. p IN A.places ==> (ahlmor_comp A g f).fP p = g.fP (f.fP p)) /\
   (!t. t IN A.trans ==> (ahlmor_comp A g f).fT t = g.fT (f.fT t))` by
    simp[ahlmor_comp_def, restrict_def] >>
  `(!p. p IN A.places ==> f.fP p IN B.places) /\
   (!t. t IN A.trans ==> f.fT t IN B.trans)` by
    fs[fagt_4_25_aux_3] >>
  asm_rewrite_tac[fagt_4_25_u1_inj_def] >> rpt strip_tac
  >- (qpat_x_assum `!p1 p2. p1 IN A.places /\ _ ==> _` irule >>
      asm_rewrite_tac[] >>
      qpat_x_assum `!p1 p2. p1 IN B.places /\ _ ==> _` irule >>
      metis_tac[])
  >- (qpat_x_assum `!t1 t2. t1 IN A.trans /\ _ ==> _` irule >>
      asm_rewrite_tac[] >>
      qpat_x_assum `!t1 t2. t1 IN B.trans /\ _ ==> _` irule >>
      metis_tac[])
  >- (qpat_x_assum `!p1 p2. p1 IN A.places /\ _ ==> _` irule >>
      asm_rewrite_tac[] >> metis_tac[])
  >> qpat_x_assum `!t1 t2. t1 IN A.trans /\ _ ==> _` irule >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 4.25: isomorphisms of nets are injective *)
Theorem fagt_4_25_aux_49:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B i.
    iso (AHLNets sp al) A B i ==> ahl_ob sp al A /\ ahl_ob sp al B /\ inj_ahlmor A B i
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_25_aux_36 >> rewrite_tac[fagt_2_15_aux_3, BIJ_DEF, INJ_DEF] >>
  strip_tac >>
  `ahl_ob sp al A /\ ahl_ob sp al B /\ is_ahlmor A B i` by
    fs[fagt_A_9_def, fagt_4_25_aux_51] >>
  asm_simp_tac bool_ss [fagt_4_25_u1_inj_def]
QED

(* aux for 4.25: objects of AHLNets sp al are well formed *)
Theorem fagt_4_25_aux_50:
  ahl_ob sp al N ==> wf_ahlnet N
Proof
  simp[ahl_ob_def]
QED

(* aux for 4.25: ((AHLNets sp al), M) with M the injective morphisms is a weak
   adhesive HLR category (Def 4.13) *)
Theorem fagt_4_25_aux_weak:
  INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (AHLNets sp al : (('p,'p,'t,'t) ptmor, ('aa,'oo,'p,'ss,'t,'vv) ahlnet) cat))
    ahlnets_M
Proof
  strip_tac >> rewrite_tac[fagt_4_13_def] >> rpt conj_tac
  (* 1 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      simp[fagt_11_11_aux_4] >> irule fagt_4_25_aux_43 >> simp[])
  (* 2 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1, fagt_11_11_aux_5] >> strip_tac >>
      gvs[] >> fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      imp_res_tac fagt_4_25_aux_49 >>
      `inj_ahlmor A' B (ahlmor_comp A' f' i')` by
        metis_tac[fagt_4_25_aux_48, fagt_4_25_aux_42, fagt_4_25_aux_50] >>
      metis_tac[fagt_4_25_aux_48, fagt_4_25_aux_42, fagt_4_25_aux_50])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      metis_tac[fagt_4_25_aux_48, fagt_4_25_aux_50])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      metis_tac[fagt_4_25_aux_48, fagt_4_25_aux_50])
  (* 3 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_25_aux_51] >>
      qspecl_then [`A`,`B`,`Cc`,`f'`,`f''`] mp_tac fagt_4_25_aux_35 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(Cc,(f''',D))`,`(B,(g',D))`] >>
      simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      qspecl_then [`B`,`Cc`,`D`,`f'`,`f''`] mp_tac fagt_4_25_aux_39 >>
      (impl_tac >- (asm_rewrite_tac[] >> metis_tac[fagt_4_25_aux_42])) >>
      strip_tac >>
      qexistsl_tac [`A`,`(A,(f''',B))`,`(A,(g',Cc))`] >>
      simp[fagt_11_11_aux_7])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
      gvs[] >> fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      `ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al Cc /\ ahl_ob sp al D` by
        fs[fagt_2_16_def, fagt_4_25_aux_51] >>
      metis_tac[fagt_4_25_aux_44, fagt_4_25_aux_50])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_11 >> strip_tac >>
      gvs[] >> fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
      `ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al Cc /\ ahl_ob sp al D` by
        fs[fagt_2_22_def, fagt_4_25_aux_51] >>
      metis_tac[fagt_4_25_aux_45, fagt_4_25_aux_50])
  (* 4 *)
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[] >> fs[fagt_4_25_aux_47, fagt_4_25_aux_51] >>
  rewrite_tac[fagt_4_13_wvk_def, fagt_11_11_aux_6] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> simp_tac bool_ss [fagt_11_11_aux_1] >> strip_tac >>
  gvs[] >>
  fs[fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7, fagt_4_25_aux_47,
     fagt_4_25_aux_51] >>
  irule fagt_4_25_aux_46 >> asm_rewrite_tac[] >>
  qexistsl_tac [`A`,`f`,`f0`,`m0`] >> asm_rewrite_tac[]
QED
