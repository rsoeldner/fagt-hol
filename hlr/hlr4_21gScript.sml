Theory hlr4_21g

Ancestors hlr4_21f hlr4_21e hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: membership in the class of injective net morphisms *)
Theorem fagt_4_21_aux_47:
  !(A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (f : ('p,'p,'t,'t) ptmor).
    (A,(f,B)) IN ptnets_M <=> wf_ptnet A /\ wf_ptnet B /\ inj_ptmor A B f
Proof
  simp[ptnets_M_def]
QED

(* aux for 4.21: composition and decomposition of injective net morphisms *)
Theorem fagt_4_21_aux_48:
  !(A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (C : ('p,'t) ptnet)
     (f : ('p,'p,'t,'t) ptmor) (g : ('p,'p,'t,'t) ptmor).
    wf_ptnet A /\ wf_ptnet B /\ wf_ptnet C /\ is_ptmor A B f /\ is_ptmor B C g ==>
    (inj_ptmor A B f /\ inj_ptmor B C g ==> inj_ptmor A C (ptmor_comp A g f)) /\
    (inj_ptmor A C (ptmor_comp A g f) ==> inj_ptmor A B f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ptmor A C (ptmor_comp A g f)` by
    (mp_tac fagt_4_21_aux_cat >>
     simp_tac bool_ss [fagt_2_10_def, fagt_4_21_aux_51] >> metis_tac[]) >>
  `(!p. p IN A.places ==> (ptmor_comp A g f).fP p = g.fP (f.fP p)) /\
   (!t. t IN A.trans ==> (ptmor_comp A g f).fT t = g.fT (f.fT t))` by
    simp[ptmor_comp_def, restrict_def] >>
  `(!p. p IN A.places ==> f.fP p IN B.places) /\
   (!t. t IN A.trans ==> f.fT t IN B.trans)` by
    fs[fagt_4_21_u1_ptmor_def] >>
  asm_rewrite_tac[fagt_4_21_u1_inj_def] >> rpt strip_tac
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

(* aux for 4.21: isomorphisms of nets are injective *)
Theorem fagt_4_21_aux_49:
  !(A : ('p,'t) ptnet) B i.
    iso PTNets A B i ==> wf_ptnet A /\ wf_ptnet B /\ inj_ptmor A B i
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_4_21_aux_36 >> rewrite_tac[fagt_2_15_aux_3, BIJ_DEF, INJ_DEF] >>
  strip_tac >>
  `wf_ptnet A /\ wf_ptnet B /\ is_ptmor A B i` by
    fs[fagt_A_9_def, fagt_4_21_aux_51] >>
  asm_simp_tac bool_ss [fagt_4_21_u1_inj_def]
QED

(* aux for 4.21: (PTNets, M) with M the injective morphisms is a weak
   adhesive HLR category (Def 4.13) *)
Theorem fagt_4_21_aux_weak:
  INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat))
    ptnets_M
Proof
  strip_tac >> rewrite_tac[fagt_4_13_def] >> rpt conj_tac
  (* 1 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_21_aux_47] >>
      simp[fagt_11_11_aux_4] >> irule fagt_4_21_aux_43 >> simp[])
  (* 2 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1, fagt_11_11_aux_5] >> strip_tac >>
      gvs[] >> fs[fagt_4_21_aux_47, fagt_4_21_aux_51] >>
      imp_res_tac fagt_4_21_aux_49 >>
      `inj_ptmor A' B (ptmor_comp A' f' i')` by
        metis_tac[fagt_4_21_aux_48, fagt_4_21_aux_42] >>
      metis_tac[fagt_4_21_aux_48, fagt_4_21_aux_42])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_21_aux_47, fagt_4_21_aux_51] >>
      metis_tac[fagt_4_21_aux_48])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_21_aux_47, fagt_4_21_aux_51] >>
      metis_tac[fagt_4_21_aux_48])
  (* 3 *)
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_21_aux_51] >>
      qspecl_then [`A`,`B`,`Cc`,`f'`,`f''`] mp_tac fagt_4_21_aux_35 >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(Cc,(f''',D))`,`(B,(g',D))`] >>
      simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      fs[fagt_4_21_aux_47, fagt_4_21_aux_51] >>
      qspecl_then [`B`,`Cc`,`D`,`f'`,`f''`] mp_tac fagt_4_21_aux_39 >>
      (impl_tac >- (asm_rewrite_tac[] >> metis_tac[fagt_4_21_aux_42])) >>
      strip_tac >>
      qexistsl_tac [`A`,`(A,(f''',B))`,`(A,(g',Cc))`] >>
      simp[fagt_11_11_aux_7])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
      gvs[] >> fs[fagt_4_21_aux_47] >>
      `wf_ptnet A /\ wf_ptnet B /\ wf_ptnet Cc /\ wf_ptnet D` by
        fs[fagt_2_16_def, fagt_4_21_aux_51] >>
      metis_tac[fagt_4_21_aux_44])
  >- (rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_11 >> strip_tac >>
      gvs[] >> fs[fagt_4_21_aux_47] >>
      `wf_ptnet A /\ wf_ptnet B /\ wf_ptnet Cc /\ wf_ptnet D` by
        fs[fagt_2_22_def, fagt_4_21_aux_51] >>
      metis_tac[fagt_4_21_aux_45])
  (* 4 *)
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[] >> fs[fagt_4_21_aux_47] >>
  rewrite_tac[fagt_4_13_wvk_def, fagt_11_11_aux_6] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> simp_tac bool_ss [fagt_11_11_aux_1] >> strip_tac >>
  gvs[] >>
  fs[fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7, fagt_4_21_aux_47,
     fagt_4_21_aux_51] >>
  irule fagt_4_21_aux_46 >> asm_rewrite_tac[] >>
  qexistsl_tac [`A`,`f`,`f0`,`m0`] >> asm_rewrite_tac[]
QED
