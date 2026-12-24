Theory hlr4_15c4

Ancestors hlr4_8c1 hlr4_13 hlr4_4 hlr4_1 catA_43c2 catA_43c1 catA_43 catA_4 catA_1b catA_1 graph2_3b graph2_2b graph2_2 pred_set pair

(* aux for 4.15-c4: pasting of two commuting squares *)
Theorem fagt_4_15_c4_aux_paste:
  !(C : ('o,'m) cat) P P1 P2 Q Q1 Q2 p p1 p2 u u1 v v1.
    is_category C /\ P IN C.obj /\ P1 IN C.obj /\ P2 IN C.obj /\
    Q IN C.obj /\ Q1 IN C.obj /\ Q2 IN C.obj /\
    p IN C.hom P Q /\ p1 IN C.hom P1 Q1 /\ p2 IN C.hom P2 Q2 /\
    u IN C.hom P P1 /\ u1 IN C.hom P1 P2 /\
    v IN C.hom Q Q1 /\ v1 IN C.hom Q1 Q2 /\
    C.comp P Q Q1 v p = C.comp P P1 Q1 p1 u /\
    C.comp P1 Q1 Q2 v1 p1 = C.comp P1 P2 Q2 p2 u1 ==>
    C.comp P Q Q2 (C.comp Q Q1 Q2 v1 v) p =
    C.comp P P2 Q2 p2 (C.comp P P1 P2 u1 u)
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp P Q Q2 (C.comp Q Q1 Q2 v1 v) p =
   C.comp P Q1 Q2 v1 (C.comp P Q Q1 v p)` by metis_tac[] >>
  `C.comp P Q1 Q2 v1 (C.comp P P1 Q1 p1 u) =
   C.comp P P1 Q2 (C.comp P1 Q1 Q2 v1 p1) u` by metis_tac[] >>
  `C.comp P P1 Q2 (C.comp P1 P2 Q2 p2 u1) u =
   C.comp P P2 Q2 p2 (C.comp P P1 P2 u1 u)` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 4.15-c4: the comma category is a category *)
Theorem fagt_4_15_c4_aux_cat:
  !A B C Fn Gn Idx.
  is_category A /\ is_category B /\ is_category C /\
  is_functor A C Fn /\ is_functor B C Gn ==>
  is_category (fagt_A_41 A B C Fn Gn Idx)
Proof
  rpt gen_tac >>
  strip_tac >> PURE_ONCE_REWRITE_TAC [fagt_2_10_def] >> rpt conj_tac
  >- (simp[FORALL_PROD, fagt_A_43_aux_id, fagt_A_43_aux_hom] >>
      rpt gen_tac >> strip_tac >> fs[fagt_A_43_aux_obj] >>
      `A.id p_1 IN A.hom p_1 p_1 /\ B.id p_1' IN B.hom p_1' p_1'`
        by fs[fagt_2_10_def] >>
      `Fn.fmor p_1 p_1 (A.id p_1) = C.id (Fn.fobj p_1) /\
       Gn.fmor p_1' p_1' (B.id p_1') = C.id (Gn.fobj p_1') /\
       Fn.fobj p_1 IN C.obj /\ Gn.fobj p_1' IN C.obj` by fs[fagt_A_33_def] >>
      simp[] >> rpt strip_tac >> res_tac >>
      qpat_x_assum `is_category C`
        (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
      metis_tac[])
  >- (simp[FORALL_PROD, fagt_A_43_aux_comp, fagt_A_43_aux_hom] >>
      qx_genl_tac [`a`,`b`,`p`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,
                   `ga`,`gb`,`fa`,`fb`] >>
      strip_tac >> fs[fagt_A_43_aux_obj] >>
      conj_tac >- fs[fagt_2_10_def] >>
      conj_tac >- fs[fagt_2_10_def] >>
      rpt strip_tac >>
      `Fn.fmor a a2 (A.comp a a1 a2 ga fa) =
       C.comp (Fn.fobj a) (Fn.fobj a1) (Fn.fobj a2) (Fn.fmor a1 a2 ga)
         (Fn.fmor a a1 fa) /\
       Gn.fmor b b2 (B.comp b b1 b2 gb fb) =
       C.comp (Gn.fobj b) (Gn.fobj b1) (Gn.fobj b2) (Gn.fmor b1 b2 gb)
         (Gn.fmor b b1 fb)` by fs[fagt_A_33_def] >>
      asm_rewrite_tac[] >>
      qspecl_then [`C`,`Fn.fobj a`,`Fn.fobj a1`,`Fn.fobj a2`,`Gn.fobj b`,
                   `Gn.fobj b1`,`Gn.fobj b2`,`p i`,`p1 i`,`p2 i`,
                   `Fn.fmor a a1 fa`,`Fn.fmor a1 a2 ga`,`Gn.fmor b b1 fb`,
                   `Gn.fmor b1 b2 gb`] mp_tac fagt_4_15_c4_aux_paste >>
      impl_tac >- fs[fagt_A_33_def] >> simp[])
  >- (simp[FORALL_PROD, fagt_A_43_aux_comp, fagt_A_43_aux_hom] >>
      rpt gen_tac >> strip_tac >> fs[fagt_A_43_aux_obj] >>
      fs[fagt_2_10_def]) >>
  simp[FORALL_PROD, fagt_A_43_aux_comp, fagt_A_43_aux_hom, fagt_A_43_aux_id] >>
  rpt gen_tac >> strip_tac >> fs[fagt_A_43_aux_obj] >>
  fs[fagt_2_10_def]
QED

(* aux for 4.15-c4: projections of objects and morphisms of the comma category *)
Theorem fagt_4_15_c4_aux_hom:
  !A B C Fn Gn Idx X Y M.
    M IN (fagt_A_41 A B C Fn Gn Idx).hom X Y ==>
    X IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    FST X IN A.obj /\ FST (SND X) IN B.obj /\
    FST Y IN A.obj /\ FST (SND Y) IN B.obj /\
    FST M IN A.hom (FST X) (FST Y) /\
    SND M IN B.hom (FST (SND X)) (FST (SND Y))
Proof
  rpt gen_tac >> simp[fagt_A_41_def] >> strip_tac >> simp[]
QED

(* aux for 4.15-c4 *)
Theorem fagt_4_15_c4_aux_id:
  (fagt_A_41 A B C Fn Gn Idx).id X = (A.id (FST X), B.id (FST (SND X)))
Proof
  simp[fagt_A_41_def]
QED

(* aux for 4.15-c4: an isomorphism of the comma category is one in each component *)
Theorem fagt_4_15_c4_aux_iso:
  !A B C Fn Gn Idx X Y i.
    iso (fagt_A_41 A B C Fn Gn Idx) X Y i ==>
    iso A (FST X) (FST Y) (FST i) /\
    iso B (FST (SND X)) (FST (SND Y)) (SND i)
Proof
  rpt gen_tac >>
  simp[fagt_A_9_def, fagt_A_43_c1_aux_compg, fagt_4_15_c4_aux_id] >>
  strip_tac >> imp_res_tac fagt_4_15_c4_aux_hom >> asm_rewrite_tac[] >>
  conj_tac >| [qexists_tac `FST j`, qexists_tac `SND j`] >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c4: a pullback may be moved along an isomorphism *)
Theorem fagt_4_15_c4_aux_pbiso:
  !(C : ('o,'m) cat) A A'' B Cc D f g f' g' d.
    is_category C /\
    is_pullback C (A,B,Cc,D) (f,g) (f',g') /\ iso C A'' A d ==>
    is_pullback C (A'',B,Cc,D) (f,g)
      (C.comp A'' A B f' d, C.comp A'' A Cc g' d)
Proof
  rpt strip_tac >>
  `is_category (op_cat C)` by simp[fagt_2_27_aux_1] >>
  `iso (op_cat C) A A'' d` by simp[fagt_2_27_aux_3] >>
  fs[fagt_2_27_aux_2] >>
  qspecl_then [`op_cat C`,`D`,`B`,`Cc`,`A`,`A''`,`g`,`f`,`g'`,`f'`,`d`]
    mp_tac (CONJUNCT2 fagt_A_18_c1) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[fagt_2_27_aux_4]
QED

(* aux for 4.15-c4: Fact A.43-c1 for one span *)
Theorem fagt_4_15_c4_aux_po:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 ma mb fa fb ma' mb' fa' fb'.
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (ma',fa') /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (mb',fb') /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 ma',Fn.fmor a1 a3 fa') ==>
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),
       (a3,b3,comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 ma' fa' mb' fb' p1 p2))
      ((ma,mb),(fa,fb)) ((ma',mb'),(fa',fb'))
Proof
  rpt gen_tac >> MATCH_ACCEPT_TAC fagt_A_43_c1_aux_po
QED

(* aux for 4.15-c4: Fact A.43-c2 for one cospan *)
Theorem fagt_4_15_c4_aux_pb:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 fa fb ga gb fa' fb' ga' gb'.
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (a0,b0,p0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1,b1,p1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2,b2,p2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb') /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') ==>
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a3,b3,comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
      ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb'))
Proof
  rpt gen_tac >> MATCH_ACCEPT_TAC fagt_A_43_c2_aux_pb
QED

(* aux for 4.15-c4: the C-components of a pushout object are determined *)
Theorem fagt_4_15_c4_aux_po_op:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 na,Fn.fmor a1 a3 ga) ==>
    p3 = comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 na ga nb gb p1 p2
Proof
  rpt strip_tac >> fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
  simp[FUN_EQ_THM, comma_po_op_def] >> qx_gen_tac `i` >>
  reverse (Cases_on `i IN Idx`) >- simp[] >> simp[] >>
  CONV_TAC SYM_CONV >> irule SELECT_UNIQUE >> qx_gen_tac `y` >> simp[] >>
  reverse eq_tac >- (strip_tac >> simp[]) >>
  strip_tac >>
  qspecl_then [`C`,`Fn.fobj a0`,`Fn.fobj a1`,`Fn.fobj a2`,`Fn.fobj a3`,
               `Fn.fmor a0 a1 ma`,`Fn.fmor a0 a2 fa`,`Fn.fmor a2 a3 na`,
               `Fn.fmor a1 a3 ga`,`Gn.fobj b3`,`y`,`p3 i`]
    mp_tac fagt_A_43_c1_aux_uniq >>
  impl_tac >- (simp[] >> fs[fagt_A_33_def]) >> simp[]
QED

(* aux for 4.15-c4: the C-components of a pullback object are determined *)
Theorem fagt_4_15_c4_aux_pb_op:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a1,b1,p1) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a2,b2,p2) /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') ==>
    p3 = comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2
Proof
  rpt strip_tac >> fs[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj] >>
  simp[FUN_EQ_THM, comma_pb_op_def] >> qx_gen_tac `i` >>
  reverse (Cases_on `i IN Idx`) >- simp[] >> simp[] >>
  CONV_TAC SYM_CONV >> irule SELECT_UNIQUE >> qx_gen_tac `y` >> simp[] >>
  reverse eq_tac >- (strip_tac >> simp[]) >>
  strip_tac >>
  qspecl_then [`C`,`Gn.fobj b3`,`Gn.fobj b1`,`Gn.fobj b2`,`Gn.fobj b0`,
               `Gn.fmor b2 b0 fb`,`Gn.fmor b1 b0 gb`,`Gn.fmor b3 b1 fb'`,
               `Gn.fmor b3 b2 gb'`,`Fn.fobj a3`,`y`,`p3 i`]
    mp_tac fagt_A_43_c2_aux_uniq >>
  impl_tac >- (simp[] >> fs[fagt_A_33_def]) >> simp[]
QED

(* aux for 4.15-c4: componentwise pushouts give a pushout of the comma category *)
Theorem fagt_4_15_c4_aux_po_lift:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb) /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 na,Fn.fmor a1 a3 ga) ==>
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
      ((ma,mb),(fa,fb)) ((na,nb),(ga,gb))
Proof
  rpt gen_tac >> strip_tac >>
  `p3 = comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 na ga nb gb p1 p2` by
    (qspecl_then [`A`,`B`,`C`,`Fn`,`Gn`,`Idx`,`a0`,`a1`,`a2`,`a3`,`b0`,`b1`,`b2`,`b3`,`p0`,`p1`,`p2`,`p3`,`ma`,`mb`,`fa`,`fb`,`na`,`nb`,`ga`,`gb`]
       mp_tac fagt_4_15_c4_aux_po_op >> asm_rewrite_tac[]) >>
  pop_assum SUBST_ALL_TAC >>
  irule fagt_4_15_c4_aux_po >> asm_rewrite_tac[] >>
  imp_res_tac fagt_4_15_c4_aux_hom >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: componentwise pullbacks give a pullback of the comma category *)
Theorem fagt_4_15_c4_aux_pb_lift:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a1,b1,p1) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a2,b2,p2) /\
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb') /\
    is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb') ==>
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
      ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb'))
Proof
  rpt gen_tac >> strip_tac >>
  `p3 = comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2` by
    (qspecl_then [`A`,`B`,`C`,`Fn`,`Gn`,`Idx`,`a0`,`a1`,`a2`,`a3`,`b0`,`b1`,`b2`,`b3`,`p0`,`p1`,`p2`,`p3`,`fa`,`fb`,`ga`,`gb`,`fa'`,`fb'`,`ga'`,`gb'`]
       mp_tac fagt_4_15_c4_aux_pb_op >> asm_rewrite_tac[]) >>
  pop_assum SUBST_ALL_TAC >>
  irule fagt_4_15_c4_aux_pb >> asm_rewrite_tac[] >>
  imp_res_tac fagt_4_15_c4_aux_hom >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: a pushout of the comma category is componentwise *)
Theorem fagt_4_15_c4_aux_po_proj:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb x u v y u' v'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
      ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) /\
    is_pushout A (a0,a1,a2,x) (ma,fa) (u,v) /\
    is_pushout B (b0,b1,b2,y) (mb,fb) (u',v') /\
    is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj x)
      (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 x u,Fn.fmor a1 x v) ==>
    is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (fagt_A_41 A B C Fn Gn Idx)` by
    (irule fagt_4_15_c4_aux_cat >> asm_rewrite_tac[]) >>
  imp_res_tac fagt_A_43_c1_aux_potype >>
  qabbrev_tac `q = comma_po_op C Fn Gn Idx a1 a2 x b1 b2 y u v u' v' p1 p2` >>
  `is_pushout (fagt_A_41 A B C Fn Gn Idx)
     ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(x,y,q))
     ((ma,mb),(fa,fb)) ((u,u'),(v,v'))` by
    (qunabbrev_tac `q` >> irule fagt_4_15_c4_aux_po >> asm_rewrite_tac[]) >>
  qspecl_then [`(fagt_A_41 A B C Fn Gn Idx)`,`(a0,b0,p0)`,`(a1,b1,p1)`,
               `(a2,b2,p2)`,`(x,y,q)`,`(a3,b3,p3)`,`(ma,mb)`,`(fa,fb)`,
               `(u,u')`,`(v,v')`,`(na,nb)`,`(ga,gb)`]
    mp_tac fagt_2_20_aux_3 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  PairCases_on `d` >>
  drule fagt_4_15_c4_aux_iso >> simp[] >> strip_tac >>
  `na = A.comp a2 x a3 d0 u /\ ga = A.comp a1 x a3 d0 v /\
   nb = B.comp b2 y b3 d1 u' /\ gb = B.comp b1 y b3 d1 v'` by
    (rpt (qpat_x_assum `(fagt_A_41 A B C Fn Gn Idx).comp _ _ _ _ _ = _` mp_tac) >>
     simp[fagt_A_43_c1_aux_comp] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  conj_tac >> irule (CONJUNCT2 fagt_A_18_c1) >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: a pullback of the comma category is componentwise *)
Theorem fagt_4_15_c4_aux_pb_proj:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'
     x u v y u' v'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
      ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) /\
    is_pullback A (x,a1,a2,a0) (fa,ga) (u,v) /\
    is_pullback B (y,b1,b2,b0) (fb,gb) (u',v') /\
    is_pullback C (Gn.fobj y,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
      (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor y b1 u',Gn.fmor y b2 v') ==>
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
    is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (fagt_A_41 A B C Fn Gn Idx)` by
    (irule fagt_4_15_c4_aux_cat >> asm_rewrite_tac[]) >>
  imp_res_tac fagt_A_43_c2_aux_pbtype >>
  qabbrev_tac `q = comma_pb_op C Fn Gn Idx a1 a2 x b1 b2 y u v u' v' p1 p2` >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
     ((x,y,q),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
     ((fa,fb),(ga,gb)) ((u,u'),(v,v'))` by
    (qunabbrev_tac `q` >> irule fagt_4_15_c4_aux_pb >> asm_rewrite_tac[]) >>
  qspecl_then [`(fagt_A_41 A B C Fn Gn Idx)`,`(x,y,q)`,`(a3,b3,p3)`,`(a1,b1,p1)`,
               `(a2,b2,p2)`,`(a0,b0,p0)`,`(fa,fb)`,`(ga,gb)`,
               `(u,u')`,`(v,v')`,`(fa',fb')`,`(ga',gb')`]
    mp_tac (CONJUNCT1 fagt_2_27) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  PairCases_on `d` >>
  drule fagt_4_15_c4_aux_iso >> simp[] >> strip_tac >>
  `fa' = A.comp a3 x a1 u d0 /\ ga' = A.comp a3 x a2 v d0 /\
   fb' = B.comp b3 y b1 u' d1 /\ gb' = B.comp b3 y b2 v' d1` by
    (rpt (qpat_x_assum `(fagt_A_41 A B C Fn Gn Idx).comp _ _ _ _ _ = _` mp_tac) >>
     simp[fagt_A_43_c1_aux_comp] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  conj_tac >> irule fagt_4_15_c4_aux_pbiso >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: components of a morphism between explicit objects *)
Theorem fagt_4_15_c4_aux_hom2:
  !A B C Fn Gn Idx a b p a' b' p' fa fb.
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a,b,p) (a',b',p') ==>
    a IN A.obj /\ b IN B.obj /\ a' IN A.obj /\ b' IN B.obj /\
    fa IN A.hom a a' /\ fb IN B.hom b b'
Proof
  rpt gen_tac >> simp[fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj]
QED

(* aux for 4.15-c4: pushouts over a span whose pushouts F preserves are componentwise *)
Theorem fagt_4_15_c4_aux_po_iff:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    (?x u v. is_pushout A (a0,a1,a2,x) (ma,fa) (u,v)) /\
    (?y u' v'. is_pushout B (b0,b1,b2,y) (mb,fb) (u',v')) /\
    (!x u v. is_pushout A (a0,a1,a2,x) (ma,fa) (u,v) ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj x)
         (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 x u,Fn.fmor a1 x v)) ==>
    (is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
       ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) <=>
     is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
     is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb))
Proof
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
  >- (qspecl_then [`A`,`B`,`C`,`Fn`,`Gn`,`Idx`,`a0`,`a1`,`a2`,`a3`,`b0`,`b1`,
                   `b2`,`b3`,`p0`,`p1`,`p2`,`p3`,`ma`,`mb`,`fa`,`fb`,`na`,`nb`,
                   `ga`,`gb`,`x`,`u`,`v`,`y`,`u'`,`v'`]
        mp_tac fagt_4_15_c4_aux_po_proj >>
      impl_tac >- (asm_rewrite_tac[] >> first_x_assum irule >>
                   asm_rewrite_tac[]) >>
      simp[]) >>
  irule fagt_4_15_c4_aux_po_lift >> asm_rewrite_tac[] >>
  first_x_assum irule >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pullbacks over a cospan whose pullbacks G preserves are componentwise *)
Theorem fagt_4_15_c4_aux_pb_iff:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a1,b1,p1) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a2,b2,p2) /\
    (?x u v. is_pullback A (x,a1,a2,a0) (fa,ga) (u,v)) /\
    (?y u' v'. is_pullback B (y,b1,b2,b0) (fb,gb) (u',v')) /\
    (!y u v. is_pullback B (y,b1,b2,b0) (fb,gb) (u,v) ==>
       is_pullback C (Gn.fobj y,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor y b1 u,Gn.fmor y b2 v)) ==>
    (is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) <=>
     is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb'))
Proof
  rpt gen_tac >> strip_tac >> eq_tac >> strip_tac
  >- (qspecl_then [`A`,`B`,`C`,`Fn`,`Gn`,`Idx`,`a0`,`a1`,`a2`,`a3`,`b0`,`b1`,
                   `b2`,`b3`,`p0`,`p1`,`p2`,`p3`,`fa`,`fb`,`ga`,`gb`,`fa'`,
                   `fb'`,`ga'`,`gb'`,`x`,`u`,`v`,`y`,`u'`,`v'`]
        mp_tac fagt_4_15_c4_aux_pb_proj >>
      impl_tac >- (asm_rewrite_tac[] >> first_x_assum irule >>
                   asm_rewrite_tac[]) >>
      simp[]) >>
  irule fagt_4_15_c4_aux_pb_lift >> asm_rewrite_tac[] >>
  first_x_assum irule >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: preservation of pushouts along M1 does not depend on the leg *)
Theorem fagt_4_15_c4_aux_fsym:
  !A C Fn M1.
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) ==>
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ (m IN M1 \/ f IN M1) ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (first_x_assum irule >> asm_rewrite_tac[]) >>
  irule fagt_2_25_c1_aux_po_swap >> first_x_assum irule >> asm_rewrite_tac[] >>
  irule fagt_2_25_c1_aux_po_swap >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: preservation of pullbacks along M2 does not depend on the leg *)
Theorem fagt_4_15_c4_aux_gsym:
  !B C Gn M2.
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ (f IN M2 \/ g IN M2) ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g'))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (first_x_assum irule >> asm_rewrite_tac[]) >>
  irule fagt_2_25_c1_aux_pb_swap >> first_x_assum irule >> asm_rewrite_tac[] >>
  irule fagt_2_25_c1_aux_pb_swap >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pushouts along M1 x M2 are componentwise *)
Theorem fagt_4_15_c4_aux_po_m:
  !A B C Fn Gn Idx M1 M2 a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    (ma IN M1 /\ mb IN M2 \/ fa IN M1 /\ fb IN M2) ==>
    (is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
       ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) <=>
     is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
     is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb))
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_15_c4_aux_po_iff >> asm_rewrite_tac[] >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  qpat_x_assum `!a0 a1 a2 a3 m f n g. _`
    (assume_tac o MATCH_MP fagt_4_15_c4_aux_fsym) >>
  rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: pullbacks along M1 x M2 are componentwise *)
Theorem fagt_4_15_c4_aux_pb_m:
  !A B C Fn Gn Idx M1 M2 a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a1,b1,p1) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a2,b2,p2) /\
    (fa IN M1 /\ fb IN M2 \/ ga IN M1 /\ gb IN M2) ==>
    (is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) <=>
     is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb'))
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_15_c4_aux_pb_iff >> asm_rewrite_tac[] >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  qpat_x_assum `!b0 b1 b2 b3 f g f' g'. _`
    (assume_tac o MATCH_MP fagt_4_15_c4_aux_gsym) >>
  rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: all pullbacks are componentwise when A and B have them and G preserves them *)
Theorem fagt_4_15_c4_aux_pb_a:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
       ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
       ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a0,b0,p0) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a0,b0,p0) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a1,b1,p1) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a3,b3,p3) (a2,b2,p2) ==>
    (is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) <=>
     is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb'))
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_15_c4_aux_pb_iff >> asm_rewrite_tac[] >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  rpt conj_tac >> rpt gen_tac >> TRY strip_tac >>
  first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: a pushout along M1 x M2 gives pushouts of the components *)
Theorem fagt_4_15_c4_aux_po_fwd:
  !M1 M2 A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 ma mb fa fb na nb ga gb.
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
       ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) ==>
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (ma IN M1 /\ mb IN M2 \/ fa IN M1 /\ fb IN M2) ==>
    is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
     is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb)
Proof
  rpt gen_tac >> strip_tac >> disch_then strip_assume_tac >> imp_res_tac fagt_A_43_c1_aux_potype >>
  `is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
       ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) <=>
     is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
     is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb)` by
    (irule fagt_4_15_c4_aux_po_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: a pullback along M1 x M2 gives pullbacks of the components *)
Theorem fagt_4_15_c4_aux_pb_fwd:
  !M1 M2 A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) ==>
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    (fa IN M1 /\ fb IN M2 \/ ga IN M1 /\ gb IN M2) ==>
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')
Proof
  rpt gen_tac >> strip_tac >> disch_then strip_assume_tac >> imp_res_tac fagt_A_43_c2_aux_pbtype >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) <=>
     is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')` by
    (irule fagt_4_15_c4_aux_pb_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: a pullback gives pullbacks of the components when G preserves all *)
Theorem fagt_4_15_c4_aux_pba_fwd:
  !A B C Fn Gn Idx a0 a1 a2 a3 b0 b1 b2 b3 p0 p1 p2 p3 fa fb ga gb fa' fb' ga' gb'.
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) ==>
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
       ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
       ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')
Proof
  rpt gen_tac >> strip_tac >> disch_then strip_assume_tac >> imp_res_tac fagt_A_43_c2_aux_pbtype >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a3,b3,p3),(a1,b1,p1),(a2,b2,p2),(a0,b0,p0))
       ((fa,fb),(ga,gb)) ((fa',fb'),(ga',gb')) <=>
     is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga') /\
     is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')` by
    (irule fagt_4_15_c4_aux_pb_a >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: M1 x M2 consists of monomorphisms *)
Theorem fagt_4_15_c4_aux_w1:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 ==>
    !X Y f. X IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y IN (fagt_A_41 A B C Fn Gn Idx).obj /\ f IN (fagt_A_41 A B C Fn Gn Idx).hom X Y /\ f IN (M1 CROSS M2) ==>
       mono (fagt_A_41 A B C Fn Gn Idx) X Y f
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 1 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >>
  qx_genl_tac [`a`,`b`,`p`,`a'`,`b'`,`p'`,`fa`,`fb`] >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  irule (cj 1 (GEN_ALL fagt_A_43)) >> asm_rewrite_tac[] >>
  simp_tac std_ss [] >>
  conj_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: M1 x M2 is closed under isomorphisms *)
Theorem fagt_4_15_c4_aux_w2:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 ==>
    !X Y X' Y' f i j.
       X IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y IN (fagt_A_41 A B C Fn Gn Idx).obj /\ X' IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y' IN (fagt_A_41 A B C Fn Gn Idx).obj /\
       f IN (fagt_A_41 A B C Fn Gn Idx).hom X Y /\ f IN (M1 CROSS M2) /\
       iso (fagt_A_41 A B C Fn Gn Idx) X' X i /\ iso (fagt_A_41 A B C Fn Gn Idx) Y Y' j ==>
       (fagt_A_41 A B C Fn Gn Idx).comp X' Y Y' j ((fagt_A_41 A B C Fn Gn Idx).comp X' X Y f i) IN (M1 CROSS M2)
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 2 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_iso >>
  imp_res_tac fagt_4_15_c4_aux_hom >>
  qpat_x_assum `f IN _` mp_tac >>
  simp_tac std_ss [fagt_A_43_c1_aux_compg, IN_CROSS] >> strip_tac >>
  `FST X' IN A.obj /\ FST Y' IN A.obj /\ FST (SND X') IN B.obj /\
   FST (SND Y') IN B.obj` by
    (rpt (qpat_x_assum `iso _ _ _ _` mp_tac) >>
     simp_tac std_ss [fagt_A_9_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  conj_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: M1 x M2 is closed under composition *)
Theorem fagt_4_15_c4_aux_w3:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 ==>
    !X Y Z f g.
       X IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Z IN (fagt_A_41 A B C Fn Gn Idx).obj /\
       f IN (fagt_A_41 A B C Fn Gn Idx).hom X Y /\ g IN (fagt_A_41 A B C Fn Gn Idx).hom Y Z /\ f IN (M1 CROSS M2) /\ g IN (M1 CROSS M2) ==>
       (fagt_A_41 A B C Fn Gn Idx).comp X Y Z g f IN (M1 CROSS M2)
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 3 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom >>
  rpt (qpat_x_assum `_ IN _ CROSS _` mp_tac) >>
  simp_tac std_ss [fagt_A_43_c1_aux_compg, IN_CROSS] >> rpt strip_tac >>
  first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)
QED

(* aux for 4.15-c4: M1 x M2 is closed under decomposition *)
Theorem fagt_4_15_c4_aux_w4:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 ==>
    !X Y Z f g.
       X IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Y IN (fagt_A_41 A B C Fn Gn Idx).obj /\ Z IN (fagt_A_41 A B C Fn Gn Idx).obj /\
       f IN (fagt_A_41 A B C Fn Gn Idx).hom X Y /\ g IN (fagt_A_41 A B C Fn Gn Idx).hom Y Z /\
       (fagt_A_41 A B C Fn Gn Idx).comp X Y Z g f IN (M1 CROSS M2) /\ g IN (M1 CROSS M2) ==>
       f IN (M1 CROSS M2)
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 4 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom >>
  rpt (qpat_x_assum `_ IN _ CROSS _` mp_tac) >>
  simp_tac std_ss [fagt_A_43_c1_aux_compg, IN_CROSS] >> rpt strip_tac
  >- (qpat_x_assum `!A' B' Cc f g. _ ==> f IN M1`
        (qspecl_then [`FST X`,`FST Y`,`FST Z`,`FST f`,`FST g`] mp_tac) >>
      asm_rewrite_tac[]) >>
  qpat_x_assum `!A' B' Cc f g. _ ==> f IN M2`
    (qspecl_then [`FST (SND X)`,`FST (SND Y)`,`FST (SND Z)`,`SND f`,`SND g`]
       mp_tac) >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pushouts along M1 x M2 exist *)
Theorem fagt_4_15_c4_aux_w5:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) ==>
    !X0 X1 X2 m f.
       X0 IN (fagt_A_41 A B C Fn Gn Idx).obj /\ X1 IN (fagt_A_41 A B C Fn Gn Idx).obj /\ X2 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
       m IN (fagt_A_41 A B C Fn Gn Idx).hom X0 X1 /\ f IN (fagt_A_41 A B C Fn Gn Idx).hom X0 X2 /\
       (m IN (M1 CROSS M2) \/ f IN (M1 CROSS M2)) ==>
       ?X3 f' g'. is_pushout (fagt_A_41 A B C Fn Gn Idx) (X0,X1,X2,X3) (m,f) (f',g')
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  simp_tac std_ss [FORALL_PROD, EXISTS_PROD, IN_CROSS] >>
  qx_genl_tac [`a0`,`b0`,`p0`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,`ma`,`mb`,`fa`,`fb`] >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  `?a3 na ga. is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga)` by
    (first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)) >>
  `?b3 nb gb. is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb)` by
    (first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)) >>
  `is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
     (Fn.fmor a0 a1 ma,Fn.fmor a0 a2 fa) (Fn.fmor a2 a3 na,Fn.fmor a1 a3 ga)` by
    (qpat_x_assum `!a0 a1 a2 a3 m f n g. _`
       (irule o MATCH_MP fagt_4_15_c4_aux_fsym) >> asm_rewrite_tac[]) >>
  qexistsl_tac [`a3`,`b3`,
    `comma_po_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 na ga nb gb p1 p2`,
    `na`,`nb`,`ga`,`gb`] >>
  irule fagt_4_15_c4_aux_po >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pullbacks along M1 x M2 exist *)
Theorem fagt_4_15_c4_aux_w6:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    !X1 X2 X0 f g.
       X1 IN (fagt_A_41 A B C Fn Gn Idx).obj /\ X2 IN (fagt_A_41 A B C Fn Gn Idx).obj /\ X0 IN (fagt_A_41 A B C Fn Gn Idx).obj /\
       f IN (fagt_A_41 A B C Fn Gn Idx).hom X2 X0 /\ g IN (fagt_A_41 A B C Fn Gn Idx).hom X1 X0 /\
       (f IN (M1 CROSS M2) \/ g IN (M1 CROSS M2)) ==>
       ?X3 f' g'. is_pullback (fagt_A_41 A B C Fn Gn Idx) (X3,X1,X2,X0) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
  simp_tac std_ss [FORALL_PROD, EXISTS_PROD, IN_CROSS] >>
  qx_genl_tac [`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,`a0`,`b0`,`p0`,`fa`,`fb`,`ga`,`gb`] >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  `?a3 fa' ga'. is_pullback A (a3,a1,a2,a0) (fa,ga) (fa',ga')` by
    (first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)) >>
  `?b3 fb' gb'. is_pullback B (b3,b1,b2,b0) (fb,gb) (fb',gb')` by
    (first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)) >>
  `is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
     (Gn.fmor b2 b0 fb,Gn.fmor b1 b0 gb) (Gn.fmor b3 b1 fb',Gn.fmor b3 b2 gb')` by
    (qpat_x_assum `!b0 b1 b2 b3 f g f' g'. _`
       (irule o MATCH_MP fagt_4_15_c4_aux_gsym) >> asm_rewrite_tac[]) >>
  qexistsl_tac [`a3`,`b3`,
    `comma_pb_op C Fn Gn Idx a1 a2 a3 b1 b2 b3 fa' ga' fb' gb' p1 p2`,
    `fa'`,`fb'`,`ga'`,`gb'`] >>
  irule fagt_4_15_c4_aux_pb >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: M1 x M2 is closed under pushouts *)
Theorem fagt_4_15_c4_aux_w7:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) ==>
    !X0 X1 X2 X3 m f n g.
       is_pushout (fagt_A_41 A B C Fn Gn Idx) (X0,X1,X2,X3) (m,f) (n,g) /\
       (m IN (M1 CROSS M2) \/ f IN (M1 CROSS M2)) ==>
       (m IN (M1 CROSS M2) ==> n IN (M1 CROSS M2)) /\ (f IN (M1 CROSS M2) ==> g IN (M1 CROSS M2))
Proof
  rpt gen_tac >> strip_tac >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >>
  qx_genl_tac [`a0`,`b0`,`p0`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,`a3`,`b3`,`p3`,`ma`,`mb`,`fa`,`fb`,`na`,`nb`,`ga`,`gb`] >>
  strip_tac >>
  drule fagt_4_15_c4_aux_po_fwd >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0`,`a1`,`a2`,`a3`,`ma`,`fa`,`na`,`ga`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0`,`b1`,`b2`,`b3`,`mb`,`fb`,`nb`,`gb`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  asm_rewrite_tac[] >> tautLib.TAUT_TAC
QED

(* aux for 4.15-c4: M1 x M2 is closed under pullbacks *)
Theorem fagt_4_15_c4_aux_w8:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    !X3 X1 X2 X0 f g f' g'.
       is_pullback (fagt_A_41 A B C Fn Gn Idx) (X3,X1,X2,X0) (f,g) (f',g') /\
       (f IN (M1 CROSS M2) \/ g IN (M1 CROSS M2)) ==>
       (f IN (M1 CROSS M2) ==> f' IN (M1 CROSS M2)) /\ (g IN (M1 CROSS M2) ==> g' IN (M1 CROSS M2))
Proof
  rpt gen_tac >> strip_tac >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >>
  qx_genl_tac [`a3`,`b3`,`p3`,`a1`,`b1`,`p1`,`a2`,`b2`,`p2`,`a0`,`b0`,`p0`,`fa`,`fb`,`ga`,`gb`,`fa'`,`fb'`,`ga'`,`gb'`] >>
  strip_tac >>
  drule fagt_4_15_c4_aux_pb_fwd >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a3`,`a1`,`a2`,`a0`,`fa`,`ga`,`fa'`,`ga'`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b3`,`b1`,`b2`,`b0`,`fb`,`gb`,`fb'`,`gb'`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  asm_rewrite_tac[] >> tautLib.TAUT_TAC
QED

(* aux for 4.15-c4: one cube of the weak van Kampen property *)
Theorem fagt_4_15_c4_aux_wcube:
  !A B C Fn Gn Idx M1 M2 a0 b0 p0 a1 b1 p1 a2 b2 p2 a3 b3 p3 ma mb fa fb ga gb na nb
     a0' b0' q0 a1' b1' q1 a2' b2' q2 a3' b3' q3 ua ub va vb wa wb da db ma' mb' fa' fb' ga' gb' na' nb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN A.obj /\ B' IN A.obj /\ Cc' IN A.obj /\ D' IN A.obj /\
       a IN A.hom A' a0 /\ b IN A.hom B' a1 /\
       c IN A.hom Cc' a2 /\ d IN A.hom D' a3 /\
       m' IN A.hom A' B' /\ f' IN A.hom A' Cc' /\
       g' IN A.hom B' D' /\ n' IN A.hom Cc' D' /\
       A.comp A' a0 a2 fa a = A.comp A' Cc' a2 c f' /\
       A.comp A' a0 a1 ma a = A.comp A' B' a1 b m' /\
       A.comp A' B' D' g' m' = A.comp A' Cc' D' n' f' /\
       A.comp Cc' D' a3 d n' = A.comp Cc' a2 a3 na c /\
       A.comp B' D' a3 d g' = A.comp B' a1 a3 ga b /\
       A.comp a0 a1 a3 ga ma = A.comp a0 a2 a3 na fa /\
       is_pullback A (A',Cc',a0,a2) (fa,c) (f',a) /\
       is_pullback A (A',B',a0,a1) (ma,b) (m',a) /\
       ma IN M1 /\ (fa IN M1 \/ (b IN M1 /\ c IN M1 /\ d IN M1)) ==>
       (is_pushout A (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback A (Cc',D',a2,a3) (na,d) (n',c) /\
        is_pullback A (B',D',a1,a3) (ga,d) (g',b))) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN B.obj /\ B' IN B.obj /\ Cc' IN B.obj /\ D' IN B.obj /\
       a IN B.hom A' b0 /\ b IN B.hom B' b1 /\
       c IN B.hom Cc' b2 /\ d IN B.hom D' b3 /\
       m' IN B.hom A' B' /\ f' IN B.hom A' Cc' /\
       g' IN B.hom B' D' /\ n' IN B.hom Cc' D' /\
       B.comp A' b0 b2 fb a = B.comp A' Cc' b2 c f' /\
       B.comp A' b0 b1 mb a = B.comp A' B' b1 b m' /\
       B.comp A' B' D' g' m' = B.comp A' Cc' D' n' f' /\
       B.comp Cc' D' b3 d n' = B.comp Cc' b2 b3 nb c /\
       B.comp B' D' b3 d g' = B.comp B' b1 b3 gb b /\
       B.comp b0 b1 b3 gb mb = B.comp b0 b2 b3 nb fb /\
       is_pullback B (A',Cc',b0,b2) (fb,c) (f',a) /\
       is_pullback B (A',B',b0,b1) (mb,b) (m',a) /\
       mb IN M2 /\ (fb IN M2 \/ (b IN M2 /\ c IN M2 /\ d IN M2)) ==>
       (is_pushout B (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback B (Cc',D',b2,b3) (nb,d) (n',c) /\
        is_pullback B (B',D',b1,b3) (gb,d) (g',b))) /\
    (a0',b0',q0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1',b1',q1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2',b2',q2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a3',b3',q3) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ua,ub) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a0,b0,p0) /\
    (va,vb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1',b1',q1) (a1,b1,p1) /\
    (wa,wb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2',b2',q2) (a2,b2,p2) /\
    (da,db) IN (fagt_A_41 A B C Fn Gn Idx).hom (a3',b3',q3) (a3,b3,p3) /\
    (ma',mb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a1',b1',q1) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a2',b2',q2) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a1',b1',q1) (a3',b3',q3) /\
    (na',nb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a2',b2',q2) (a3',b3',q3) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a0,b0,p0) (a2,b2,p2) (fa,fb) (ua,ub) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a2',b2',q2) (a2,b2,p2) (wa,wb) (fa',fb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a0,b0,p0) (a1,b1,p1) (ma,mb) (ua,ub) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a1',b1',q1) (a1,b1,p1) (va,vb) (ma',mb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a1',b1',q1) (a3',b3',q3) (ga',gb') (ma',mb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a2',b2',q2) (a3',b3',q3) (na',nb') (fa',fb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a2',b2',q2) (a3',b3',q3) (a3,b3,p3) (da,db) (na',nb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a2',b2',q2) (a2,b2,p2) (a3,b3,p3) (na,nb) (wa,wb) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a1',b1',q1) (a3',b3',q3) (a3,b3,p3) (da,db) (ga',gb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a1',b1',q1) (a1,b1,p1) (a3,b3,p3) (ga,gb) (va,vb) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0,b0,p0) (a1,b1,p1) (a3,b3,p3) (ga,gb) (ma,mb) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0,b0,p0) (a2,b2,p2) (a3,b3,p3) (na,nb) (fa,fb) /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a0',b0',q0),(a2',b2',q2),(a0,b0,p0),(a2,b2,p2))
      ((fa,fb),(wa,wb)) ((fa',fb'),(ua,ub)) /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a0',b0',q0),(a1',b1',q1),(a0,b0,p0),(a1,b1,p1))
      ((ma,mb),(va,vb)) ((ma',mb'),(ua,ub)) /\
    ma IN M1 /\ mb IN M2 /\
    (fa IN M1 /\ fb IN M2 \/
     (va IN M1 /\ vb IN M2) /\ (wa IN M1 /\ wb IN M2) /\
     (da IN M1 /\ db IN M2)) ==>
    (is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0',b0',q0),(a1',b1',q1),(a2',b2',q2),(a3',b3',q3))
       ((ma',mb'),(fa',fb')) ((na',nb'),(ga',gb')) <=>
     is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a2',b2',q2),(a3',b3',q3),(a2,b2,p2),(a3,b3,p3))
       ((na,nb),(da,db)) ((na',nb'),(wa,wb)) /\
     is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a1',b1',q1),(a3',b3',q3),(a1,b1,p1),(a3,b3,p3))
       ((ga,gb),(da,db)) ((ga',gb'),(va,vb)))
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  rpt (qpat_x_assum `(fagt_A_41 _ _ _ _ _ _).comp _ _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE std_ss [fagt_A_43_c1_aux_comp, PAIR_EQ])) >>
  qpat_x_assum `is_pullback _ ((a0',b0',q0),(a2',b2',q2),_,_) _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_pb_fwd) >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_x_assum `is_pullback _ ((a0',b0',q0),(a1',b1',q1),_,_) _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_pb_fwd) >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0'`,`a1'`,`a0`,`a1`,`ma`,`va`,`ma'`,`ua`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0'`,`b1'`,`b0`,`b1`,`mb`,`vb`,`mb'`,`ub`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0'`,`a2'`,`a0`,`a2`,`fa`,`wa`,`fa'`,`ua`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0'`,`b2'`,`b0`,`b2`,`fb`,`wb`,`fb'`,`ub`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0`,`a1`,`a2`,`a3`,`ma`,`fa`,`na`,`ga`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0`,`b1`,`b2`,`b3`,`mb`,`fb`,`nb`,`gb`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  asm_rewrite_tac[] >> ntac 6 strip_tac >>
  `is_pushout (fagt_A_41 A B C Fn Gn Idx)
     ((a0',b0',q0),(a1',b1',q1),(a2',b2',q2),(a3',b3',q3))
     ((ma',mb'),(fa',fb')) ((na',nb'),(ga',gb')) <=>
   is_pushout A (a0',a1',a2',a3') (ma',fa') (na',ga') /\
   is_pushout B (b0',b1',b2',b3') (mb',fb') (nb',gb')` by
    (irule fagt_4_15_c4_aux_po_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
     ((a2',b2',q2),(a3',b3',q3),(a2,b2,p2),(a3,b3,p3))
     ((na,nb),(da,db)) ((na',nb'),(wa,wb)) <=>
   is_pullback A (a2',a3',a2,a3) (na,da) (na',wa) /\
   is_pullback B (b2',b3',b2,b3) (nb,db) (nb',wb)` by
    (irule fagt_4_15_c4_aux_pb_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
     ((a1',b1',q1),(a3',b3',q3),(a1,b1,p1),(a3,b3,p3))
     ((ga,gb),(da,db)) ((ga',gb'),(va,vb)) <=>
   is_pullback A (a1',a3',a1,a3) (ga,da) (ga',va) /\
   is_pullback B (b1',b3',b1,b3) (gb,db) (gb',vb)` by
    (irule fagt_4_15_c4_aux_pb_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  first_x_assum (qspecl_then [`a0'`,`a1'`,`a2'`,`a3'`,`ua`,`va`,`wa`,`da`,`ma'`,`fa'`,`ga'`,`na'`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then [`b0'`,`b1'`,`b2'`,`b3'`,`ub`,`vb`,`wb`,`db`,`mb'`,`fb'`,`gb'`,`nb'`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn t1 => disch_then (fn t2 => REWRITE_TAC [t1, t2])) >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: one cube of the van Kampen property *)
Theorem fagt_4_15_c4_aux_acube:
  !A B C Fn Gn Idx M1 M2 a0 b0 p0 a1 b1 p1 a2 b2 p2 a3 b3 p3 ma mb fa fb ga gb na nb
     a0' b0' q0 a1' b1' q1 a2' b2' q2 a3' b3' q3 ua ub va vb wa wb da db ma' mb' fa' fb' ga' gb' na' nb'.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
       ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
       ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    (ma,mb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a1,b1,p1) /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0,b0,p0) (a2,b2,p2) /\
    (na,nb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2,b2,p2) (a3,b3,p3) /\
    (ga,gb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1,b1,p1) (a3,b3,p3) /\
    is_pushout A (a0,a1,a2,a3) (ma,fa) (na,ga) /\
    is_pushout B (b0,b1,b2,b3) (mb,fb) (nb,gb) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN A.obj /\ B' IN A.obj /\ Cc' IN A.obj /\ D' IN A.obj /\
       a IN A.hom A' a0 /\ b IN A.hom B' a1 /\
       c IN A.hom Cc' a2 /\ d IN A.hom D' a3 /\
       m' IN A.hom A' B' /\ f' IN A.hom A' Cc' /\
       g' IN A.hom B' D' /\ n' IN A.hom Cc' D' /\
       A.comp A' a0 a2 fa a = A.comp A' Cc' a2 c f' /\
       A.comp A' a0 a1 ma a = A.comp A' B' a1 b m' /\
       A.comp A' B' D' g' m' = A.comp A' Cc' D' n' f' /\
       A.comp Cc' D' a3 d n' = A.comp Cc' a2 a3 na c /\
       A.comp B' D' a3 d g' = A.comp B' a1 a3 ga b /\
       A.comp a0 a1 a3 ga ma = A.comp a0 a2 a3 na fa /\
       is_pullback A (A',Cc',a0,a2) (fa,c) (f',a) /\
       is_pullback A (A',B',a0,a1) (ma,b) (m',a) ==>
       (is_pushout A (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback A (Cc',D',a2,a3) (na,d) (n',c) /\
        is_pullback A (B',D',a1,a3) (ga,d) (g',b))) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN B.obj /\ B' IN B.obj /\ Cc' IN B.obj /\ D' IN B.obj /\
       a IN B.hom A' b0 /\ b IN B.hom B' b1 /\
       c IN B.hom Cc' b2 /\ d IN B.hom D' b3 /\
       m' IN B.hom A' B' /\ f' IN B.hom A' Cc' /\
       g' IN B.hom B' D' /\ n' IN B.hom Cc' D' /\
       B.comp A' b0 b2 fb a = B.comp A' Cc' b2 c f' /\
       B.comp A' b0 b1 mb a = B.comp A' B' b1 b m' /\
       B.comp A' B' D' g' m' = B.comp A' Cc' D' n' f' /\
       B.comp Cc' D' b3 d n' = B.comp Cc' b2 b3 nb c /\
       B.comp B' D' b3 d g' = B.comp B' b1 b3 gb b /\
       B.comp b0 b1 b3 gb mb = B.comp b0 b2 b3 nb fb /\
       is_pullback B (A',Cc',b0,b2) (fb,c) (f',a) /\
       is_pullback B (A',B',b0,b1) (mb,b) (m',a) ==>
       (is_pushout B (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback B (Cc',D',b2,b3) (nb,d) (n',c) /\
        is_pullback B (B',D',b1,b3) (gb,d) (g',b))) /\
    (a0',b0',q0) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a1',b1',q1) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a2',b2',q2) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a3',b3',q3) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (ua,ub) IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a0,b0,p0) /\
    (va,vb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a1',b1',q1) (a1,b1,p1) /\
    (wa,wb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a2',b2',q2) (a2,b2,p2) /\
    (da,db) IN (fagt_A_41 A B C Fn Gn Idx).hom (a3',b3',q3) (a3,b3,p3) /\
    (ma',mb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a1',b1',q1) /\
    (fa',fb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a0',b0',q0) (a2',b2',q2) /\
    (ga',gb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a1',b1',q1) (a3',b3',q3) /\
    (na',nb') IN (fagt_A_41 A B C Fn Gn Idx).hom (a2',b2',q2) (a3',b3',q3) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a0,b0,p0) (a2,b2,p2) (fa,fb) (ua,ub) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a2',b2',q2) (a2,b2,p2) (wa,wb) (fa',fb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a0,b0,p0) (a1,b1,p1) (ma,mb) (ua,ub) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a1',b1',q1) (a1,b1,p1) (va,vb) (ma',mb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a1',b1',q1) (a3',b3',q3) (ga',gb') (ma',mb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0',b0',q0) (a2',b2',q2) (a3',b3',q3) (na',nb') (fa',fb') /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a2',b2',q2) (a3',b3',q3) (a3,b3,p3) (da,db) (na',nb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a2',b2',q2) (a2,b2,p2) (a3,b3,p3) (na,nb) (wa,wb) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a1',b1',q1) (a3',b3',q3) (a3,b3,p3) (da,db) (ga',gb') =
    (fagt_A_41 A B C Fn Gn Idx).comp (a1',b1',q1) (a1,b1,p1) (a3,b3,p3) (ga,gb) (va,vb) /\
    (fagt_A_41 A B C Fn Gn Idx).comp (a0,b0,p0) (a1,b1,p1) (a3,b3,p3) (ga,gb) (ma,mb) =
    (fagt_A_41 A B C Fn Gn Idx).comp (a0,b0,p0) (a2,b2,p2) (a3,b3,p3) (na,nb) (fa,fb) /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a0',b0',q0),(a2',b2',q2),(a0,b0,p0),(a2,b2,p2))
      ((fa,fb),(wa,wb)) ((fa',fb'),(ua,ub)) /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx)
      ((a0',b0',q0),(a1',b1',q1),(a0,b0,p0),(a1,b1,p1))
      ((ma,mb),(va,vb)) ((ma',mb'),(ua,ub)) /\
    (ma IN M1 /\ mb IN M2 \/ fa IN M1 /\ fb IN M2) ==>
    (is_pushout (fagt_A_41 A B C Fn Gn Idx)
       ((a0',b0',q0),(a1',b1',q1),(a2',b2',q2),(a3',b3',q3))
       ((ma',mb'),(fa',fb')) ((na',nb'),(ga',gb')) <=>
     is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a2',b2',q2),(a3',b3',q3),(a2,b2,p2),(a3,b3,p3))
       ((na,nb),(da,db)) ((na',nb'),(wa,wb)) /\
     is_pullback (fagt_A_41 A B C Fn Gn Idx)
       ((a1',b1',q1),(a3',b3',q3),(a1,b1,p1),(a3,b3,p3))
       ((ga,gb),(da,db)) ((ga',gb'),(va,vb)))
Proof
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_15_c4_aux_hom2 >>
  rpt (qpat_x_assum `(fagt_A_41 _ _ _ _ _ _).comp _ _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE std_ss [fagt_A_43_c1_aux_comp, PAIR_EQ])) >>
  qpat_x_assum `is_pullback _ ((a0',b0',q0),(a2',b2',q2),_,_) _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_pba_fwd) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_x_assum `is_pullback _ ((a0',b0',q0),(a1',b1',q1),_,_) _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_pba_fwd) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0'`,`a1'`,`a0`,`a1`,`ma`,`va`,`ma'`,`ua`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0'`,`b1'`,`b0`,`b1`,`mb`,`vb`,`mb'`,`ub`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0'`,`a2'`,`a0`,`a2`,`fa`,`wa`,`fa'`,`ua`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0'`,`b2'`,`b0`,`b2`,`fb`,`wb`,`fb'`,`ub`] o el 8 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category A M1`
    (mp_tac o Q.SPECL [`a0`,`a1`,`a2`,`a3`,`ma`,`fa`,`na`,`ga`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  qpat_assum `is_weak_adhesive_hlr_category B M2`
    (mp_tac o Q.SPECL [`b0`,`b1`,`b2`,`b3`,`mb`,`fb`,`nb`,`gb`] o el 7 o CONJUNCTS o
     REWRITE_RULE [fagt_4_13_def]) >>
  asm_rewrite_tac[] >> ntac 6 strip_tac >>
  `is_pushout (fagt_A_41 A B C Fn Gn Idx)
     ((a0',b0',q0),(a1',b1',q1),(a2',b2',q2),(a3',b3',q3))
     ((ma',mb'),(fa',fb')) ((na',nb'),(ga',gb')) <=>
   is_pushout A (a0',a1',a2',a3') (ma',fa') (na',ga') /\
   is_pushout B (b0',b1',b2',b3') (mb',fb') (nb',gb')` by
    (irule fagt_4_15_c4_aux_po_m >> asm_rewrite_tac[] >>
     qexistsl_tac [`M1`,`M2`] >> asm_rewrite_tac[]) >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
     ((a2',b2',q2),(a3',b3',q3),(a2,b2,p2),(a3,b3,p3))
     ((na,nb),(da,db)) ((na',nb'),(wa,wb)) <=>
   is_pullback A (a2',a3',a2,a3) (na,da) (na',wa) /\
   is_pullback B (b2',b3',b2,b3) (nb,db) (nb',wb)` by
    (irule fagt_4_15_c4_aux_pb_a >> asm_rewrite_tac[]) >>
  `is_pullback (fagt_A_41 A B C Fn Gn Idx)
     ((a1',b1',q1),(a3',b3',q3),(a1,b1,p1),(a3,b3,p3))
     ((ga,gb),(da,db)) ((ga',gb'),(va,vb)) <=>
   is_pullback A (a1',a3',a1,a3) (ga,da) (ga',va) /\
   is_pullback B (b1',b3',b1,b3) (gb,db) (gb',vb)` by
    (irule fagt_4_15_c4_aux_pb_a >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  first_x_assum (qspecl_then [`a0'`,`a1'`,`a2'`,`a3'`,`ua`,`va`,`wa`,`da`,`ma'`,`fa'`,`ga'`,`na'`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then [`b0'`,`b1'`,`b2'`,`b3'`,`ub`,`vb`,`wb`,`db`,`mb'`,`fb'`,`gb'`,`nb'`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn t1 => disch_then (fn t2 => REWRITE_TAC [t1, t2])) >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pushouts along M1 x M2 are weak van Kampen squares *)
Theorem fagt_4_15_c4_aux_wvk:
  !A B C Fn Gn Idx M1 M2 a0 b0 p0 a1 b1 p1 a2 b2 p2 a3 b3 p3 ma mb fa fb ga gb na nb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
      ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) /\
    ma IN M1 /\ mb IN M2 ==>
    is_weak_vk_square (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)
      (a0,b0,p0) (a1,b1,p1) (a2,b2,p2) (a3,b3,p3) (ma,mb) (fa,fb) (ga,gb) (na,nb)
Proof
  rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC [fagt_4_13_wvk_def] >>
  conj_tac >- asm_rewrite_tac[] >>
  imp_res_tac fagt_A_43_c1_aux_potype >>
  qpat_x_assum `is_pushout (fagt_A_41 _ _ _ _ _ _) _ _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_po_fwd) >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `is_weak_vk_square A M1 a0 a1 a2 a3 ma fa ga na` by
    (qpat_assum `is_weak_adhesive_hlr_category A M1`
       (irule o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     asm_rewrite_tac[]) >>
  `is_weak_vk_square B M2 b0 b1 b2 b3 mb fb gb nb` by
    (qpat_assum `is_weak_adhesive_hlr_category B M2`
       (irule o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `is_weak_vk_square _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def])) >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >>
  qx_genl_tac [`a0'`,`b0'`,`q0`,`a1'`,`b1'`,`q1`,`a2'`,`b2'`,`q2`,`a3'`,`b3'`,`q3`,`ua`,`ub`,`va`,`vb`,`wa`,`wb`,`da`,`db`,`ma'`,`mb'`,`fa'`,`fb'`,`ga'`,`gb'`,`na'`,`nb'`] >>
  strip_tac >>
  irule fagt_4_15_c4_aux_wcube >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`M1`,`M2`,`a0`,`b0`,`fa`,`fb`,`ma`,`mb`,`p0`,`ua`,`ub`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  ((DISJ1_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) ORELSE
   (DISJ2_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC))
QED

(* aux for 4.15-c4: the weak case *)
Theorem fagt_4_15_c4_aux_weak:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_weak_adhesive_hlr_category A M1 /\
    is_weak_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
    is_weak_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)
Proof
  rpt gen_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [fagt_4_13_def] >> rpt conj_tac
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w1 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w2 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w3 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w4 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w5 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w6 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w7 >> asm_rewrite_tac[])
  >- (MATCH_MP_TAC fagt_4_15_c4_aux_w8 >> asm_rewrite_tac[]) >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >> rpt gen_tac >> strip_tac >>
  irule fagt_4_15_c4_aux_wvk >> asm_rewrite_tac[]
QED

(* aux for 4.15-c4: pushouts along M1 x M2 are van Kampen squares *)
Theorem fagt_4_15_c4_aux_avk:
  !A B C Fn Gn Idx M1 M2 a0 b0 p0 a1 b1 p1 a2 b2 p2 a3 b3 p3 ma mb fa fb ga gb na nb.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_adhesive_hlr_category A M1 /\
    is_adhesive_hlr_category B M2 /\
    (!a0 a1 a2 f g.
       a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
       f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
       ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
    (!b0 b1 b2 f g.
       b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
       f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
       ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) /\
    (!b0 b1 b2 b3 f g f' g'.
       is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
       is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
         (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) /\
    is_pushout (fagt_A_41 A B C Fn Gn Idx)
      ((a0,b0,p0),(a1,b1,p1),(a2,b2,p2),(a3,b3,p3))
      ((ma,mb),(fa,fb)) ((na,nb),(ga,gb)) /\
    (ma IN M1 /\ mb IN M2 \/ fa IN M1 /\ fb IN M2) ==>
    is_van_kampen_square (fagt_A_41 A B C Fn Gn Idx)
      (a0,b0,p0) (a1,b1,p1) (a2,b2,p2) (a3,b3,p3) (ma,mb) (fa,fb) (ga,gb) (na,nb)
Proof
  rpt gen_tac >> disch_then (fn th => strip_assume_tac
    (LIST_CONJ (butlast (CONJUNCTS th))) >>
    assume_tac (last (CONJUNCTS th))) >>
  PURE_REWRITE_TAC [fagt_4_1_def] >>
  conj_tac >- asm_rewrite_tac[] >>
  imp_res_tac fagt_A_43_c1_aux_potype >>
  `is_weak_adhesive_hlr_category A M1 /\ is_weak_adhesive_hlr_category B M2` by
    (conj_tac >> irule fagt_4_8_c1_aux_13 >> asm_rewrite_tac[]) >>
  qpat_x_assum `is_pushout (fagt_A_41 _ _ _ _ _ _) _ _ _`
    (mp_tac o MATCH_MP fagt_4_15_c4_aux_po_fwd) >>
  disch_then (qspecl_then [`M1`,`M2`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `is_van_kampen_square A a0 a1 a2 a3 ma fa ga na` by
    (qpat_assum `is_adhesive_hlr_category A M1`
       (irule o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_9_def]) >>
     asm_rewrite_tac[] >> qpat_assum `_ \/ _` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >> asm_rewrite_tac[]) >>
  `is_van_kampen_square B b0 b1 b2 b3 mb fb gb nb` by
    (qpat_assum `is_adhesive_hlr_category B M2`
       (irule o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_9_def]) >>
     asm_rewrite_tac[] >> qpat_assum `_ \/ _` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_1_def])) >>
  simp_tac std_ss [FORALL_PROD] >>
  qx_genl_tac [`a0'`,`b0'`,`q0`,`a1'`,`b1'`,`q1`,`a2'`,`b2'`,`q2`,`a3'`,`b3'`,`q3`,`ua`,`ub`,`va`,`vb`,`wa`,`wb`,`da`,`db`,`ma'`,`mb'`,`fa'`,`fb'`,`ga'`,`gb'`,`na'`,`nb'`] >>
  strip_tac >>
  irule fagt_4_15_c4_aux_acube >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`M1`,`M2`,`a0`,`b0`,`fa`,`fb`,`ma`,`mb`,`p0`,`ua`,`ub`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
QED

(* Thm 4.15(4) p88 l44 | deps: Def 4.9, Def 4.13, Def 4.1, Def A.41, Def A.33, Fact A.43, Claim A.43-c1, Claim A.43-c2 | proof: book *)
Theorem fagt_4_15_c4:
  !A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) ==>
    (is_adhesive_hlr_category A M1 /\ is_adhesive_hlr_category B M2 /\
     (!a0 a1 a2 f g.
        a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
        f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
        ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
     (!b0 b1 b2 f g.
        b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
        f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
        ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
     (!b0 b1 b2 b3 f g f' g'.
        is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
        is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
          (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
     is_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)) /\
    (is_weak_adhesive_hlr_category A M1 /\
     is_weak_adhesive_hlr_category B M2 /\
     (!b0 b1 b2 b3 f g f' g'.
        is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
        is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
          (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
     is_weak_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2))
Proof
  rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (strip_tac >> irule fagt_4_15_c4_aux_weak >> asm_rewrite_tac[]) >>
  strip_tac >>
  `is_weak_adhesive_hlr_category A M1 /\ is_weak_adhesive_hlr_category B M2` by
    (conj_tac >> irule fagt_4_8_c1_aux_13 >> asm_rewrite_tac[]) >>
  `is_weak_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)` by
    (irule fagt_4_15_c4_aux_weak >> asm_rewrite_tac[] >>
     rpt gen_tac >> strip_tac >> first_x_assum irule >> asm_rewrite_tac[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  PURE_ONCE_REWRITE_TAC [fagt_4_9_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp_tac std_ss [FORALL_PROD, IN_CROSS] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  irule fagt_4_15_c4_aux_avk >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`M1`,`M2`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
