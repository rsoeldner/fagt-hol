Theory agraph4_11c9

Ancestors agraph4_11c8 agraph8_14 agraph8_12 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_2b graph2_2 catA_1b catA_1 hlr4_4 pred_set

(* aux for 4.11-c9: a slice of a category is a category *)
Theorem fagt_4_11_c9_aux_slice:
  !C X. is_category C /\ X IN C.obj ==> is_category (slice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_5_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 4.11-c9: AGraphs_ATG is a zc category as soon as it has an object *)
Theorem fagt_4_11_c9_aux_cat:
  !SIG Sd zc TG A. A IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    is_category (AGraphs_ATG SIG Sd zc TG)
Proof
  rpt strip_tac >> simp[fagt_8_8_def] >> irule fagt_4_11_c9_aux_slice >>
  simp[fagt_8_12_aux_cat] >>
  fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 4.11-c9: an isomorphism of AGraphs_ATG is in zc M *)
Theorem fagt_4_11_c9_aux_isoM:
  !SIG Sd zc TG A B i. INJ zc SIG.sorts UNIV /\ iso (AGraphs_ATG SIG Sd zc TG) A B i ==>
    i IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >>
  `?Ag At. A = (Ag,At)` by metis_tac[pairTheory.pair_CASES] >>
  `?Bg Bt. B = (Bg,Bt)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  drule fagt_4_11_c8_aux_slice_iso >> strip_tac >>
  simp[atg_M_def] >> metis_tac[]
QED

(* aux for 4.11-c9: pushouts along M exist, with the opposite side in M *)
Theorem fagt_4_11_c9_aux_po:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 'vd) (TG : ('eea,'eg,'ena,'vd,'vg) egraph) A B Cc m f.
    INJ zc SIG.sorts UNIV /\ INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    m IN (AGraphs_ATG SIG Sd zc TG).hom A B /\
    f IN (AGraphs_ATG SIG Sd zc TG).hom A Cc /\ m IN atg_M SIG Sd zc TG ==>
    ?D n g. is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
            n IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >>
  `?AG0 t0. A = (AG0,t0)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG1 t1. B = (AG1,t1)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG2 t2. Cc = (AG2,t2)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  `?mm. m = ((AG0,t0),(mm,(AG1,t1))) /\
        is_M_typed_mor SIG Sd zc TG AG0 t0 AG1 t1 mm` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?ff. f = ((AG0,t0),(ff,(AG2,t2))) /\
        is_typed_attr_gmor SIG Sd zc TG AG0 t0 AG2 t2 ff` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  gvs[] >>
  `is_M_attr_mor SIG Sd AG0 AG1 mm /\ ff IN (AGraphs SIG Sd).hom AG0 AG2` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`AG0`,`AG1`,`AG2`,`mm`,`ff`,`AG3`,`f'`,`g'`]
    mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`AG3`,`f'`,`g'`]
    mp_tac (cj 5 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `t3` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG0`,`t0`,`AG1`,`t1`,`AG2`,`t2`,`mm`,`ff`,`AG3`,`f'`,`g'`,`t3`]
    mp_tac (cj 6 fagt_8_12) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qexistsl_tac [`(AG3,t3)`,`((AG2,t2),(f',(AG3,t3)))`,`((AG1,t1),(g',(AG3,t3)))`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `((AG2,t2),(f',(AG3,t3))) IN (AGraphs_ATG SIG Sd zc TG).hom (AG2,t2) (AG3,t3)` by
    (qpat_x_assum `is_pushout (AGraphs_ATG _ _ _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def])) >>
  qpat_assum `INJ zc _ _` (fn th => fs[MATCH_MP fagt_4_11_c8_aux_hom th]) >>
  simp[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def]
QED

(* aux for 4.11-c9: pullbacks along M exist, with the opposite side in M *)
Theorem fagt_4_11_c9_aux_pb:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 'vd) (TG : ('eea,'eg,'ena,'vd,'vg) egraph) B Cc D f g.
    INJ zc SIG.sorts UNIV /\ f IN (AGraphs_ATG SIG Sd zc TG).hom Cc D /\
    g IN (AGraphs_ATG SIG Sd zc TG).hom B D /\ f IN atg_M SIG Sd zc TG ==>
    ?A f' g'. is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (f,g) (f',g') /\
              f' IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >>
  `?AG1 t1. B = (AG1,t1)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG2 t2. Cc = (AG2,t2)` by metis_tac[pairTheory.pair_CASES] >>
  `?AG3 t3. D = (AG3,t3)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  `?ff. f = ((AG2,t2),(ff,(AG3,t3))) /\
        is_M_typed_mor SIG Sd zc TG AG2 t2 AG3 t3 ff` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?gg. g = ((AG1,t1),(gg,(AG3,t3))) /\
        is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG3 t3 gg` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  gvs[] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`AG1`,`t1`,`AG2`,`t2`,`AG3`,`t3`,`ff`,`gg`]
    mp_tac (cj 2 fagt_8_14) >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qexistsl_tac [`(AG0,t0)`,`((AG0,t0),(f,(AG1,t1)))`,`((AG0,t0),(g,(AG2,t2)))`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def]
QED

(* aux for 4.11-c9: M is closed under pushouts *)
Theorem fagt_4_11_c9_aux_po_cl:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 'vd) (TG : ('eea,'eg,'ena,'vd,'vg) egraph) A B Cc D m f n g.
    INJ zc SIG.sorts UNIV /\ INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
    m IN atg_M SIG Sd zc TG ==>
    n IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >>
  `A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
   Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\ D IN (AGraphs_ATG SIG Sd zc TG).obj /\
   m IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ f IN (AGraphs_ATG SIG Sd zc TG).hom A Cc` by
    (qpat_x_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`B`,`Cc`,`m`,`f`] mp_tac fagt_4_11_c9_aux_po >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`D0`,`n0`,`g0`] strip_assume_tac) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`A`,`B`,`Cc`,`D0`,`D`,`m`,`f`,`n0`,`g0`,`n`,`g`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `x IN atg_M SIG Sd zc TG` by metis_tac[fagt_4_11_c9_aux_isoM] >>
  `D0 IN (AGraphs_ATG SIG Sd zc TG).obj /\ n0 IN (AGraphs_ATG SIG Sd zc TG).hom Cc D0` by
    (qpat_x_assum `is_pushout _ (A,B,Cc,D0) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> ASM_REWRITE_TAC []) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac (cj 3 fagt_4_11_c8) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Cc`,`D0`,`D`,`n0`,`x`] mp_tac) >>
  ASM_REWRITE_TAC []
QED

(* aux for 4.11-c9: M is closed under pullbacks *)
Theorem fagt_4_11_c9_aux_pb_cl:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 'vd) (TG : ('eea,'eg,'ena,'vd,'vg) egraph) A B Cc D f g f' g'.
    INJ zc SIG.sorts UNIV /\ is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (f,g) (f',g') /\
    f IN atg_M SIG Sd zc TG ==>
    f' IN atg_M SIG Sd zc TG
Proof
  rpt strip_tac >>
  `A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
   f IN (AGraphs_ATG SIG Sd zc TG).hom Cc D /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B D` by
    (qpat_x_assum `is_pullback _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >> ASM_REWRITE_TAC []) >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`B`,`Cc`,`D`,`f`,`g`] mp_tac fagt_4_11_c9_aux_pb >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choosel_then [`A0`,`f0`,`g0`] strip_assume_tac) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`A0`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f0`,`g0`,`f'`,`g'`]
    mp_tac (cj 1 fagt_2_27) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  `d IN atg_M SIG Sd zc TG` by metis_tac[fagt_4_11_c9_aux_isoM] >>
  `A0 IN (AGraphs_ATG SIG Sd zc TG).obj /\ f0 IN (AGraphs_ATG SIG Sd zc TG).hom A0 B` by
    (qpat_x_assum `is_pullback _ (A0,B,Cc,D) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >> ASM_REWRITE_TAC []) >>
  `d IN (AGraphs_ATG SIG Sd zc TG).hom A A0` by fs[fagt_A_9_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac (cj 3 fagt_4_11_c8) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`A`,`A0`,`B`,`d`,`f0`] mp_tac) >>
  ASM_REWRITE_TAC []
QED

(* Claim 4.11-c9 p87 l31 | deps: Def 4.9, Def 8.10, Fact 8.12, Fact 8.14, Claim 4.11-c8, Fact 2.27, Claim A.18-c1 | proof: own *)
Theorem fagt_4_11_c9:
  !(SIG : ('o,'s) alg_sig) Sd (zc : 's -> 'vd) (TG : ('eea,'eg,'ena,'vd,'vg) egraph).
    INJ zc SIG.sorts UNIV ==>
    (INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) ==>
     !A B Cc m f.
       A IN (AGraphs_ATG SIG Sd zc TG).obj /\ B IN (AGraphs_ATG SIG Sd zc TG).obj /\
       Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
       m IN (AGraphs_ATG SIG Sd zc TG).hom A B /\ f IN (AGraphs_ATG SIG Sd zc TG).hom A Cc /\
       (m IN atg_M SIG Sd zc TG \/ f IN atg_M SIG Sd zc TG) ==>
       ?D f' g'. is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN (AGraphs_ATG SIG Sd zc TG).obj /\ Cc IN (AGraphs_ATG SIG Sd zc TG).obj /\
       D IN (AGraphs_ATG SIG Sd zc TG).obj /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom Cc D /\ g IN (AGraphs_ATG SIG Sd zc TG).hom B D /\
       (f IN atg_M SIG Sd zc TG \/ g IN atg_M SIG Sd zc TG) ==>
       ?A f' g'. is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (f,g) (f',g')) /\
    (INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) ==>
     !A B Cc D m f n g.
       is_pushout (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (m,f) (n,g) /\
       (m IN atg_M SIG Sd zc TG \/ f IN atg_M SIG Sd zc TG) ==>
       (m IN atg_M SIG Sd zc TG ==> n IN atg_M SIG Sd zc TG) /\
       (f IN atg_M SIG Sd zc TG ==> g IN atg_M SIG Sd zc TG)) /\
    (!A B Cc D f g f' g'.
       is_pullback (AGraphs_ATG SIG Sd zc TG) (A,B,Cc,D) (f,g) (f',g') /\
       (f IN atg_M SIG Sd zc TG \/ g IN atg_M SIG Sd zc TG) ==>
       (f IN atg_M SIG Sd zc TG ==> f' IN atg_M SIG Sd zc TG) /\
       (g IN atg_M SIG Sd zc TG ==> g' IN atg_M SIG Sd zc TG))
Proof
  rpt gen_tac >> disch_tac >> rpt conj_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac
      >- (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`B`,`Cc`,`m`,`f`] mp_tac fagt_4_11_c9_aux_po >>
          impl_tac >- ASM_REWRITE_TAC [] >> metis_tac[])
      >> qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`A`,`Cc`,`B`,`f`,`m`] mp_tac fagt_4_11_c9_aux_po >>
      impl_tac >- ASM_REWRITE_TAC [] >>
      disch_then (qx_choosel_then [`D`,`n`,`g`] strip_assume_tac) >>
      qexistsl_tac [`D`,`g`,`n`] >>
      ONCE_REWRITE_TAC [fagt_2_27_aux_6] >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac
      >- (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`B`,`Cc`,`D`,`f`,`g`] mp_tac fagt_4_11_c9_aux_pb >>
          impl_tac >- ASM_REWRITE_TAC [] >> metis_tac[])
      >> qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Cc`,`B`,`D`,`g`,`f`] mp_tac fagt_4_11_c9_aux_pb >>
      impl_tac >- ASM_REWRITE_TAC [] >>
      disch_then (qx_choosel_then [`A`,`f'`,`g'`] strip_assume_tac) >>
      qexistsl_tac [`A`,`g'`,`f'`] >>
      ONCE_REWRITE_TAC [fagt_2_27_aux_5] >> first_assum ACCEPT_TAC)
  >- (strip_tac >> rpt gen_tac >> disch_then (strip_assume_tac o CONJUNCT1) >>
      conj_tac >> strip_tac
      >- (irule fagt_4_11_c9_aux_po_cl >> ASM_REWRITE_TAC [] >> metis_tac[])
      >> qpat_x_assum `is_pushout _ _ _ _`
           (assume_tac o ONCE_REWRITE_RULE [fagt_2_27_aux_6]) >>
      irule fagt_4_11_c9_aux_po_cl >> ASM_REWRITE_TAC [] >> metis_tac[])
  >> rpt gen_tac >> disch_then (strip_assume_tac o CONJUNCT1) >>
  conj_tac >> strip_tac
  >- (irule fagt_4_11_c9_aux_pb_cl >> metis_tac[])
  >> qpat_x_assum `is_pullback _ _ _ _`
       (assume_tac o ONCE_REWRITE_RULE [fagt_2_27_aux_5]) >>
  irule fagt_4_11_c9_aux_pb_cl >> metis_tac[]
QED
