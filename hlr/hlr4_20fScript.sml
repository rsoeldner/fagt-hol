Theory hlr4_20f

Ancestors hlr4_20e hlr4_20d hlr4_20c hlr4_20b hlr4_20a hlr4_20 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.20: membership in the class of injective net morphisms *)
Theorem fagt_4_20_aux_47:
  !(A : ('p,'t) enet) (B : ('p,'t) enet) (f : ('p,'p,'t,'t) enmor).
    (A,(f,B)) IN enets_M <=> wf_enet A /\ wf_enet B /\ inj_enmor A B f
Proof
  simp[enets_M_def]
QED

(* aux for 4.20: composition and decomposition of injective net morphisms *)
Theorem fagt_4_20_aux_48:
  !(A : ('p,'t) enet) (B : ('p,'t) enet) (C : ('p,'t) enet)
     (f : ('p,'p,'t,'t) enmor) (g : ('p,'p,'t,'t) enmor).
    wf_enet A /\ wf_enet B /\ wf_enet C /\ is_enmor A B f /\ is_enmor B C g ==>
    (inj_enmor A B f /\ inj_enmor B C g ==> inj_enmor A C (enmor_comp A g f)) /\
    (inj_enmor A C (enmor_comp A g f) ==> inj_enmor A B f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_enmor A C (enmor_comp A g f)` by
    (mp_tac fagt_4_20_aux_cat >>
     simp_tac bool_ss [fagt_2_10_def, fagt_4_20_aux_1] >> metis_tac[]) >>
  `(!p. p IN A.places ==> (enmor_comp A g f).fP p = g.fP (f.fP p)) /\
   (!t. t IN A.trans ==> (enmor_comp A g f).fT t = g.fT (f.fT t))` by
    simp[enmor_comp_def, restrict_def] >>
  `(!p. p IN A.places ==> f.fP p IN B.places) /\
   (!t. t IN A.trans ==> f.fT t IN B.trans)` by
    fs[fagt_4_20_u1_enmor_def] >>
  asm_rewrite_tac[fagt_4_20_u1_inj_def] >> rpt strip_tac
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

(* aux for 4.20: isomorphisms of nets are injective *)
Theorem fagt_4_20_aux_49:
  !(A : ('p,'t) enet) B i.
    iso ElemNets A B i ==> wf_enet A /\ wf_enet B /\ inj_enmor A B i
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_20_aux_36 >> rewrite_tac[fagt_2_15_aux_3, BIJ_DEF, INJ_DEF] >>
  strip_tac >>
  `wf_enet A /\ wf_enet B /\ is_enmor A B i` by
    fs[fagt_A_9_def, fagt_4_20_aux_1] >>
  asm_simp_tac bool_ss [fagt_4_20_u1_inj_def]
QED

(* aux for 4.20: (ElemNets, M) with M the injective morphisms is a weak
   adhesive HLR category (Def 4.13) *)
Theorem fagt_4_20_aux_weak:
  INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
    enets_M
Proof
  strip_tac >> rewrite_tac[fagt_4_13_def] >> rpt conj_tac
  (* 1 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_20_aux_47] >>
      simp[fagt_11_11_aux_4] >> irule fagt_4_20_aux_43 >> simp[])
  (* 2 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1, fagt_11_11_aux_5] >> strip_tac >>
      gvs[] >> fs[fagt_4_20_aux_47, fagt_4_20_aux_1] >>
      imp_res_tac fagt_4_20_aux_49 >>
      `inj_enmor A' B (enmor_comp A' f' i')` by
        metis_tac[fagt_4_20_aux_48, fagt_4_20_aux_42] >>
      metis_tac[fagt_4_20_aux_48, fagt_4_20_aux_42])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_20_aux_47, fagt_4_20_aux_1] >>
      metis_tac[fagt_4_20_aux_48])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_20_aux_47, fagt_4_20_aux_1] >>
      metis_tac[fagt_4_20_aux_48])
  (* 3 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_20_aux_1] >>
      qspecl_then [`A`,`B`,`Cc`,`f'`,`f''`] mp_tac fagt_4_20_aux_35 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(Cc,(f''',D))`,`(B,(g',D))`] >>
      simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_20_aux_47, fagt_4_20_aux_1] >>
      qspecl_then [`B`,`Cc`,`D`,`f'`,`f''`] mp_tac fagt_4_20_aux_39 >>
      (impl_tac >- (asm_rewrite_tac[] >> metis_tac[fagt_4_20_aux_42])) >>
      strip_tac >>
      qexistsl_tac [`A`,`(A,(f''',B))`,`(A,(g',Cc))`] >>
      simp[fagt_11_11_aux_7])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
      gvs[] >> fs[fagt_4_20_aux_47] >>
      `wf_enet A /\ wf_enet B /\ wf_enet Cc /\ wf_enet D` by
        fs[fagt_2_16_def, fagt_4_20_aux_1] >>
      metis_tac[fagt_4_20_aux_44])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_11 >> strip_tac >>
      gvs[] >> fs[fagt_4_20_aux_47] >>
      `wf_enet A /\ wf_enet B /\ wf_enet Cc /\ wf_enet D` by
        fs[fagt_2_22_def, fagt_4_20_aux_1] >>
      metis_tac[fagt_4_20_aux_45])
  (* 4 *)
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[] >> fs[fagt_4_20_aux_47] >>
  rewrite_tac[fagt_4_13_wvk_def, fagt_11_11_aux_6] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> simp_tac bool_ss [fagt_11_11_aux_1] >> strip_tac >>
  gvs[] >>
  fs[fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7, fagt_4_20_aux_47,
     fagt_4_20_aux_1] >>
  irule fagt_4_20_aux_46 >> asm_rewrite_tac[] >>
  qexistsl_tac [`A`,`f`,`f0`,`m0`] >> asm_rewrite_tac[]
QED

(* Fact 4.20 p91 l26 | deps: Def 4.20-u1, Def 4.9, Def 4.13, Def 4.1 | proof: own *)
Theorem fagt_4_20:
  (INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
   is_weak_adhesive_hlr_category
     (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
     enets_M) /\
  ((?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
   ~is_adhesive_hlr_category
      (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
      enets_M)
Proof
  conj_tac
  >- metis_tac[fagt_4_20_aux_weak]
  >> disch_then (ACCEPT_TAC o MATCH_MP fagt_4_20_aux_13)
QED
