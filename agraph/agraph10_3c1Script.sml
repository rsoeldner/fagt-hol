Theory agraph10_3c1

Ancestors agraph10_3c5 agraph10_3c4 agraph10_3c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 catA_23 catA_1b catA_1 graph2_2b graph2_2 algB_11 algB_8 algB_7 algB_1 pred_set list pair

(* aux for 10.3-c1: an attributed graph over pairs, its elements coded into one type *)
Definition ag_code_def:
  ag_code (SIG : ('o,'s) alg_sig) (pv : 'vg # 'vg -> 'vg) (pe : 'eg # 'eg -> 'eg)
          (pn : 'ena # 'ena -> 'ena) (pa : 'eea # 'eea -> 'eea) (pd : 'vd # 'vd -> 'vd)
          (P : ('eea # 'eea, 'eg # 'eg, 'ena # 'ena, 'vd # 'vd, 'vg # 'vg) egraph #
               ('vd # 'vd, 'o, 's) alg) =
    (<| VG := IMAGE pv (FST P).VG ; EG := IMAGE pe (FST P).EG ;
        VD := IMAGE pd (FST P).VD ; ENA := IMAGE pn (FST P).ENA ;
        EEA := IMAGE pa (FST P).EEA ;
        sourceG := (\e. pv ((FST P).sourceG (pb_dec pe e))) ;
        targetG := (\e. pv ((FST P).targetG (pb_dec pe e))) ;
        sourceNA := (\e. pv ((FST P).sourceNA (pb_dec pn e))) ;
        targetNA := (\e. pd ((FST P).targetNA (pb_dec pn e))) ;
        sourceEA := (\e. pe ((FST P).sourceEA (pb_dec pa e))) ;
        targetEA := (\e. pd ((FST P).targetEA (pb_dec pa e))) |>,
     <| carrier := (\s. IMAGE pd ((SND P).carrier s)) ;
        opfn := (\op args.
          if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                   (!i. i < LENGTH w ==> EL i args IN IMAGE pd ((SND P).carrier (EL i w)))
          then pd ((SND P).opfn op (MAP (pb_dec pd) args)) else ARB) |>)
End

(* aux for 10.3-c1: the coding morphism P -> ag_code P *)
Definition ag_enc_def:
  ag_enc (pv : 'vg # 'vg -> 'vg) (pe : 'eg # 'eg -> 'eg)
         (pn : 'ena # 'ena -> 'ena) (pa : 'eea # 'eea -> 'eea) (pd : 'vd # 'vd -> 'vd)
         (P : ('eea # 'eea, 'eg # 'eg, 'ena # 'ena, 'vd # 'vd, 'vg # 'vg) egraph #
              ('vd # 'vd, 'o, 's) alg) =
    (<| fVG := (\x. if x IN (FST P).VG then pv x else ARB) ;
        fVD := (\x. if x IN (FST P).VD then pd x else ARB) ;
        fEG := (\x. if x IN (FST P).EG then pe x else ARB) ;
        fENA := (\x. if x IN (FST P).ENA then pn x else ARB) ;
        fEEA := (\x. if x IN (FST P).EEA then pa x else ARB) |>,
     (\s x. if x IN (SND P).carrier s then pd x else ARB))
End

(* aux for 10.3-c1: the decoding morphism ag_code P -> P *)
Definition ag_dec_def:
  ag_dec (pv : 'vg # 'vg -> 'vg) (pe : 'eg # 'eg -> 'eg)
         (pn : 'ena # 'ena -> 'ena) (pa : 'eea # 'eea -> 'eea) (pd : 'vd # 'vd -> 'vd)
         (P : ('eea # 'eea, 'eg # 'eg, 'ena # 'ena, 'vd # 'vd, 'vg # 'vg) egraph #
              ('vd # 'vd, 'o, 's) alg) =
    (<| fVG := (\x. if x IN IMAGE pv (FST P).VG then pb_dec pv x else ARB) ;
        fVD := (\x. if x IN IMAGE pd (FST P).VD then pb_dec pd x else ARB) ;
        fEG := (\x. if x IN IMAGE pe (FST P).EG then pb_dec pe x else ARB) ;
        fENA := (\x. if x IN IMAGE pn (FST P).ENA then pb_dec pn x else ARB) ;
        fEEA := (\x. if x IN IMAGE pa (FST P).EEA then pb_dec pa x else ARB) |>,
     (\s x. if x IN IMAGE pd ((SND P).carrier s) then pb_dec pd x else ARB))
End

(* aux for 10.3-c1: the coded graph is an attributed graph *)
Theorem fagt_10_3_c1_aux_graph:
  !SIG Sd pv pe pn pa pd P.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_attr_graph SIG Sd (FST P) (SND P) ==>
    is_attr_graph SIG Sd (FST (ag_code SIG pv pe pn pa pd P))
                         (SND (ag_code SIG pv pe pn pa pd P))
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_8_4_def, ag_code_def] >>
  qpat_assum `is_alg SIG (SND P)` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  rpt conj_tac
  >- (qpat_assum `(FST P).VD = _` (SUBST1_TAC o SYM) >>
      qpat_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
      simp[fagt_8_1_def, PULL_EXISTS, pb_dec_p] >>
      rpt conj_tac >> rpt strip_tac >> res_tac >> irule_at Any EQ_REFL >> simp[] >>
      qpat_x_assum `(FST P).VD = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
      fs[IN_BIGUNION_IMAGE] >> metis_tac[])
  >- (simp[fagt_B_7_def] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `!i. i < LENGTH w ==> pb_dec pd (EL i args) IN (SND P).carrier (EL i w)` by
            (rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
             strip_tac >> simp[pb_dec_p]) >>
          qexists_tac `(SND P).opfn op (MAP (pb_dec pd) args)` >>
          IF_CASES_TAC
          >- (simp[] >> first_x_assum irule >> qexists_tac `w` >>
              rpt strip_tac >> fs[EL_MAP])
          >> metis_tac[])
      >- (rpt strip_tac >> rw[] >> metis_tac[]))
  >- (simp[EXTENSION, IN_BIGUNION_IMAGE, PULL_EXISTS] >> metis_tac[])
  >- (rpt strip_tac >>
      `DISJOINT ((SND P).carrier s1) ((SND P).carrier s2)` by metis_tac[] >>
      fs[pb_inj_def, DISJOINT_DEF, EXTENSION, PULL_FORALL] >>
      rpt gen_tac >> Cases_on `x' = pd x''` >> simp[] >>
      rpt strip_tac >> metis_tac[])
QED

(* aux for 10.3-c1: coding and decoding are attributed graph morphisms *)
Theorem fagt_10_3_c1_aux_enc:
  !SIG Sd pv pe pn pa pd P.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_attr_graph SIG Sd (FST P) (SND P) ==>
    is_attr_gmor SIG Sd (FST P) (SND P)
      (FST (ag_code SIG pv pe pn pa pd P)) (SND (ag_code SIG pv pe pn pa pd P))
      (FST (ag_enc pv pe pn pa pd P)) (SND (ag_enc pv pe pn pa pd P)) /\
    is_attr_gmor SIG Sd
      (FST (ag_code SIG pv pe pn pa pd P)) (SND (ag_code SIG pv pe pn pa pd P))
      (FST P) (SND P)
      (FST (ag_dec pv pe pn pa pd P)) (SND (ag_dec pv pe pn pa pd P))
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. pb_dec pv (pv x) = x) /\ (!x. pb_dec pe (pe x) = x) /\
   (!x. pb_dec pn (pn x) = x) /\ (!x. pb_dec pa (pa x) = x) /\
   (!x. pb_dec pd (pd x) = x)` by metis_tac[pb_dec_p] >>
  drule_all fagt_10_3_c1_aux_graph >> strip_tac >>
  simp[fagt_8_4_mor_def] >>
  qpat_assum `is_attr_graph _ _ (FST P) _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
  qpat_assum `wf_egraph (FST P)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_assum `is_alg SIG (SND P)` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  `!s x. s IN Sd /\ x IN (SND P).carrier s ==> x IN (FST P).VD` by
    (simp[IN_BIGUNION_IMAGE] >> metis_tac[]) >>
  `is_alg SIG (SND (ag_code SIG pv pe pn pa pd P))` by fs[fagt_8_4_def] >>
  rpt conj_tac
  >- (qpat_x_assum `(FST P).VD = _` kall_tac >>
      simp[fagt_8_1_egmor_def, ag_enc_def, ag_code_def] >> rw[] >> simp[pb_dec_p])
  >- (simp[fagt_B_8_def, ag_enc_def] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >> TRY (simp[] >> NO_TAC)
      >- (rpt strip_tac >> simp[ag_code_def] >> metis_tac[])
      >> rpt strip_tac >>
      `(SND P).opfn op args IN (SND P).carrier s` by metis_tac[] >>
      `GENLIST (\i. if EL i args IN (SND P).carrier (EL i w) then pd (EL i args) else ARB)
         (LENGTH w) = MAP pd args` by
        (simp[LIST_EQ_REWRITE, EL_MAP] >> rw[] >> metis_tac[]) >>
      `MAP (pb_dec pd) (MAP pd args) = args` by
        simp[LIST_EQ_REWRITE, EL_MAP, pb_dec_p] >>
      asm_simp_tac std_ss [] >> simp[ag_code_def] >>
      IF_CASES_TAC >- simp[] >>
      `?w' s'. op IN SIG.ops (w',s') /\ LENGTH w = LENGTH w' /\
         !i. i < LENGTH w' ==> ?x. EL i (MAP pd args) = pd x /\ x IN (SND P).carrier (EL i w')`
        by (qexistsl_tac [`w`,`s`] >> simp[EL_MAP] >> metis_tac[]) >>
      metis_tac[])
  >- (rpt strip_tac >> simp[ag_enc_def] >> IF_CASES_TAC >> metis_tac[])
  >- (simp[fagt_8_1_egmor_def, ag_dec_def, ag_code_def, PULL_EXISTS] >> rw[] >>
      simp[pb_dec_p] >> TRY (metis_tac[pb_dec_p] >> NO_TAC) >>
      qpat_x_assum `(FST P).VD = _` (fn th => fs[th, IN_BIGUNION_IMAGE]) >>
      fs[pb_dec_p] >> metis_tac[])
  >- (REWRITE_TAC [fagt_B_8_def] >> rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (simp[ag_code_def, ag_dec_def, PULL_EXISTS] >> rw[] >> fs[])
      >- (rpt strip_tac >> fs[ag_code_def, ag_dec_def] >> rw[] >> gvs[] >> metis_tac[])
      >> rpt strip_tac >> fs[ag_code_def] >>
      `!i. i < LENGTH w ==> pb_dec pd (EL i args) IN (SND P).carrier (EL i w)` by
        (rpt strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> rw[] >> simp[]) >>
      `?w' s'. op IN SIG.ops (w',s') /\ LENGTH args = LENGTH w' /\
         !i. i < LENGTH w' ==> ?x. EL i args = pd x /\ x IN (SND P).carrier (EL i w')` by
        (qexistsl_tac [`w`,`s`] >> simp[] >> metis_tac[]) >>
      `(SND P).opfn op (MAP (pb_dec pd) args) IN (SND P).carrier s` by
        (first_x_assum irule >> qexists_tac `w` >> simp[EL_MAP]) >>
      `GENLIST (\i. if ?x. EL i args = pd x /\ x IN (SND P).carrier (EL i w)
                    then pb_dec pd (EL i args) else ARB) (LENGTH w) =
       MAP (pb_dec pd) args` by
        (simp[LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]) >>
      `SND (ag_dec pv pe pn pa pd P) =
       (\s x. if ?y. x = pd y /\ y IN (SND P).carrier s then pb_dec pd x else ARB)` by
        simp[ag_dec_def, FUN_EQ_THM, IN_IMAGE] >>
      asm_simp_tac std_ss [] >>
      `?w' s'. op IN SIG.ops (w',s') /\ LENGTH w = LENGTH w' /\
         !i. i < LENGTH w' ==> ?x. EL i args = pd x /\ x IN (SND P).carrier (EL i w')` by
        metis_tac[] >>
      `(if ?w' s'. op IN SIG.ops (w',s') /\ LENGTH w = LENGTH w' /\
            !i. i < LENGTH w' ==> ?x. EL i args = pd x /\ x IN (SND P).carrier (EL i w')
        then pd ((SND P).opfn op (MAP (pb_dec pd) args)) else ARB) =
       pd ((SND P).opfn op (MAP (pb_dec pd) args))` by metis_tac[] >>
      asm_simp_tac std_ss [] >> simp[] >> metis_tac[])
  >> rpt strip_tac >>
  `?y. x = pd y /\ y IN (SND P).carrier s` by (fs[ag_code_def] >> metis_tac[]) >>
  simp[ag_dec_def, ag_code_def] >> metis_tac[]
QED

(* aux for 10.3-c1: the item sets and carriers of the coded graph *)
Theorem fagt_10_3_c1_aux_code_sets:
  !SIG pv pe pn pa pd P.
    (FST (ag_code SIG pv pe pn pa pd P)).VG = IMAGE pv (FST P).VG /\
    (FST (ag_code SIG pv pe pn pa pd P)).EG = IMAGE pe (FST P).EG /\
    (FST (ag_code SIG pv pe pn pa pd P)).VD = IMAGE pd (FST P).VD /\
    (FST (ag_code SIG pv pe pn pa pd P)).ENA = IMAGE pn (FST P).ENA /\
    (FST (ag_code SIG pv pe pn pa pd P)).EEA = IMAGE pa (FST P).EEA /\
    (!s. (SND (ag_code SIG pv pe pn pa pd P)).carrier s = IMAGE pd ((SND P).carrier s))
Proof
  simp[ag_code_def]
QED

(* aux for 10.3-c1: decoding undoes coding on morphisms into P *)
Theorem fagt_10_3_c1_aux_round1:
  !SIG Sd pv pe pn pa pd P X u.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_attr_graph SIG Sd (FST P) (SND P) /\
    is_attr_gmor SIG Sd (FST X) (SND X) (FST P) (SND P) (FST u) (SND u) ==>
    ag_comp X (ag_dec pv pe pn pa pd P) (ag_comp X (ag_enc pv pe pn pa pd P) u) = u
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. pb_dec pv (pv x) = x) /\ (!x. pb_dec pe (pe x) = x) /\
   (!x. pb_dec pn (pn x) = x) /\ (!x. pb_dec pa (pa x) = x) /\
   (!x. pb_dec pd (pd x) = x)` by metis_tac[pb_dec_p] >>
  Cases_on `u` >> fs[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def] >>
  rw[ag_comp_def, egmor_comp_def, ag_enc_def, ag_dec_def] >>
  TRY (simp[egmor_component_equality, FUN_EQ_THM] >> rw[] >> fs[] >>
       metis_tac[] >> NO_TAC) >>
  simp[FUN_EQ_THM] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 10.3-c1: coding undoes decoding on morphisms into the coded graph *)
Theorem fagt_10_3_c1_aux_round2:
  !SIG Sd pv pe pn pa pd P X v.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_attr_graph SIG Sd (FST P) (SND P) /\
    is_attr_gmor SIG Sd (FST X) (SND X)
      (FST (ag_code SIG pv pe pn pa pd P)) (SND (ag_code SIG pv pe pn pa pd P))
      (FST v) (SND v) ==>
    ag_comp X (ag_enc pv pe pn pa pd P) (ag_comp X (ag_dec pv pe pn pa pd P) v) = v
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. pb_dec pv (pv x) = x) /\ (!x. pb_dec pe (pe x) = x) /\
   (!x. pb_dec pn (pn x) = x) /\ (!x. pb_dec pa (pa x) = x) /\
   (!x. pb_dec pd (pd x) = x)` by metis_tac[pb_dec_p] >>
  Cases_on `v` >> fs[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_B_8_def] >>
  rw[ag_comp_def, egmor_comp_def, ag_enc_def, ag_dec_def] >>
  TRY (simp[egmor_component_equality, FUN_EQ_THM] >> rw[] >>
       fs[fagt_10_3_c1_aux_code_sets] >> res_tac >> gvs[] >> metis_tac[] >> NO_TAC) >>
  simp[FUN_EQ_THM] >> rw[] >> fs[fagt_10_3_c1_aux_code_sets] >> res_tac >> gvs[] >>
  metis_tac[]
QED

(* aux for 10.3-c1: the pullback object of 10.3-c5 coded into the element types, and its projections *)
Definition cpb_obj_def:
  cpb_obj SIG pv pe pn pa pd A B f g =
    ag_code SIG pv pe pn pa pd (pb_obj SIG A B f g)
End

Definition cpb_p1_def:
  cpb_p1 SIG pv pe pn pa pd A B f g =
    ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) (pb_p1 SIG A B f g)
      (ag_dec pv pe pn pa pd (pb_obj SIG A B f g))
End

Definition cpb_p2_def:
  cpb_p2 SIG pv pe pn pa pd A B f g =
    ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) (pb_p2 SIG A B f g)
      (ag_dec pv pe pn pa pd (pb_obj SIG A B f g))
End

(* aux for 10.3-c1: the coded object is a pullback in AGraphs *)
Theorem fagt_10_3_c1_aux_pb:
  !SIG Sd pv pe pn pa pd A B C f g.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
    is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g) ==>
    is_pullback (AGraphs SIG Sd)
      (cpb_obj SIG pv pe pn pa pd A B f g, B, A, C) (f,g)
      (cpb_p2 SIG pv pe pn pa pd A B f g, cpb_p1 SIG pv pe pn pa pd A B f g)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `P = pb_obj SIG A B f g` >>
  qabbrev_tac `Q = cpb_obj SIG pv pe pn pa pd A B f g` >>
  qabbrev_tac `d = ag_dec pv pe pn pa pd P` >>
  qabbrev_tac `e = ag_enc pv pe pn pa pd P` >>
  `is_attr_graph SIG Sd (FST P) (SND P) /\
   is_attr_gmor SIG Sd (FST P) (SND P) (FST A) (SND A)
     (FST (pb_p1 SIG A B f g)) (SND (pb_p1 SIG A B f g)) /\
   is_attr_gmor SIG Sd (FST P) (SND P) (FST B) (SND B)
     (FST (pb_p2 SIG A B f g)) (SND (pb_p2 SIG A B f g)) /\
   ag_comp P f (pb_p1 SIG A B f g) = ag_comp P g (pb_p2 SIG A B f g)`
    by (qunabbrev_tac `P` >> irule fagt_10_3_c5_aux_obj >> metis_tac[]) >>
  `Q = ag_code SIG pv pe pn pa pd P` by simp[Abbr `Q`, Abbr `P`, cpb_obj_def] >>
  `is_attr_gmor SIG Sd (FST P) (SND P) (FST Q) (SND Q) (FST e) (SND e) /\
   is_attr_gmor SIG Sd (FST Q) (SND Q) (FST P) (SND P) (FST d) (SND d)`
    by (simp[Abbr `d`, Abbr `e`] >> irule fagt_10_3_c1_aux_enc >> simp[]) >>
  `cpb_p1 SIG pv pe pn pa pd A B f g = ag_comp Q (pb_p1 SIG A B f g) d /\
   cpb_p2 SIG pv pe pn pa pd A B f g = ag_comp Q (pb_p2 SIG A B f g) d`
    by simp[cpb_p1_def, cpb_p2_def, Abbr `d`, Abbr `P`, Abbr `Q`] >>
  `!X u. is_attr_gmor SIG Sd (FST X) (SND X) (FST P) (SND P) (FST u) (SND u) ==>
         ag_comp X d (ag_comp X e u) = u` by
    (rpt strip_tac >> simp[Abbr `d`, Abbr `e`] >>
     irule fagt_10_3_c1_aux_round1 >> metis_tac[]) >>
  `!X v. is_attr_gmor SIG Sd (FST X) (SND X) (FST Q) (SND Q) (FST v) (SND v) ==>
         ag_comp X e (ag_comp X d v) = v` by
    (rpt strip_tac >> simp[Abbr `d`, Abbr `e`] >>
     irule fagt_10_3_c1_aux_round2 >> metis_tac[]) >>
  REWRITE_TAC [fagt_2_22_def, fagt_10_3_c5_aux_ag] >>
  qpat_x_assum `cpb_p1 _ _ _ _ _ _ _ _ _ _ = _` SUBST1_TAC >>
  qpat_x_assum `cpb_p2 _ _ _ _ _ _ _ _ _ _ = _` SUBST1_TAC >>
  simp[fagt_8_6_def] >>
  `is_attr_graph SIG Sd (FST Q) (SND Q) /\ is_attr_graph SIG Sd (FST A) (SND A) /\
   is_attr_graph SIG Sd (FST B) (SND B) /\ is_attr_graph SIG Sd (FST C) (SND C)`
    by fs[fagt_8_4_mor_def] >>
  `is_attr_gmor SIG Sd (FST Q) (SND Q) (FST A) (SND A)
     (FST (ag_comp Q (pb_p1 SIG A B f g) d)) (SND (ag_comp Q (pb_p1 SIG A B f g) d)) /\
   is_attr_gmor SIG Sd (FST Q) (SND Q) (FST B) (SND B)
     (FST (ag_comp Q (pb_p2 SIG A B f g) d)) (SND (ag_comp Q (pb_p2 SIG A B f g) d))`
    by metis_tac[fagt_10_3_c5_aux_comp] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (metis_tac[fagt_10_3_c5_aux_assoc] >> NO_TAC) >>
  TRY (qpat_x_assum `Q = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  `is_attr_gmor SIG Sd (FST X) (SND X) (FST P) (SND P)
     (FST (pb_med X k h)) (SND (pb_med X k h)) /\
   ag_comp X (pb_p1 SIG A B f g) (pb_med X k h) = k /\
   ag_comp X (pb_p2 SIG A B f g) (pb_med X k h) = h`
    by (qunabbrev_tac `P` >> irule fagt_10_3_c5_aux_med >> rpt conj_tac >>
        TRY (qexists_tac `C`) >> ASM_REWRITE_TAC []) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (qpat_x_assum `Q = _` (fn th => REWRITE_TAC [SYM th] >> assume_tac th) >>
      qexists_tac `ag_comp X e (pb_med X k h)` >>
      `is_attr_gmor SIG Sd (FST X) (SND X) (FST Q) (SND Q)
         (FST (ag_comp X e (pb_med X k h))) (SND (ag_comp X e (pb_med X k h)))`
        by (irule fagt_10_3_c5_aux_comp >> qexists_tac `P` >> ASM_REWRITE_TAC []) >>
      `ag_comp X d (ag_comp X e (pb_med X k h)) = pb_med X k h` by
        (simp[Abbr `d`, Abbr `e`] >> irule fagt_10_3_c1_aux_round1 >>
         ASM_REWRITE_TAC [] >> qexistsl_tac [`SIG`,`Sd`] >> ASM_REWRITE_TAC []) >>
      `ag_comp X (ag_comp Q (pb_p1 SIG A B f g) d) (ag_comp X e (pb_med X k h)) =
       ag_comp X (pb_p1 SIG A B f g) (ag_comp X d (ag_comp X e (pb_med X k h))) /\
       ag_comp X (ag_comp Q (pb_p2 SIG A B f g) d) (ag_comp X e (pb_med X k h)) =
       ag_comp X (pb_p2 SIG A B f g) (ag_comp X d (ag_comp X e (pb_med X k h)))` by
        (conj_tac >> irule (GSYM fagt_10_3_c5_aux_assoc) >> metis_tac[]) >>
      qpat_x_assum `Q = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >>
                                     REWRITE_TAC [th]) >>
      ASM_REWRITE_TAC []) >>
  rpt strip_tac >>
  `!y. is_attr_gmor SIG Sd (FST X) (SND X) (FST Q) (SND Q) (FST y) (SND y) /\
       ag_comp X (ag_comp Q (pb_p1 SIG A B f g) d) y = k /\
       ag_comp X (ag_comp Q (pb_p2 SIG A B f g) d) y = h ==>
       y = ag_comp X e (pb_med X k h)` suffices_by
    (qpat_x_assum `Q = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [SYM th]) >>
                                     REWRITE_TAC [SYM th]) >>
     metis_tac[]) >>
  rpt strip_tac >>
  `is_attr_gmor SIG Sd (FST X) (SND X) (FST P) (SND P)
     (FST (ag_comp X d y)) (SND (ag_comp X d y))`
    by (irule fagt_10_3_c5_aux_comp >> qexists_tac `Q` >> ASM_REWRITE_TAC []) >>
  `ag_comp X (pb_p1 SIG A B f g) (ag_comp X d y) = k /\
   ag_comp X (pb_p2 SIG A B f g) (ag_comp X d y) = h`
    by (conj_tac >> qpat_x_assum `_ = k` (SUBST1_TAC o SYM) >>
        TRY (qpat_x_assum `_ = h` (SUBST1_TAC o SYM)) >>
        irule fagt_10_3_c5_aux_assoc >> metis_tac[]) >>
  `ag_comp X e (ag_comp X d y) = y` by
    (simp[Abbr `d`, Abbr `e`] >> irule fagt_10_3_c1_aux_round2 >>
     ASM_REWRITE_TAC [] >> qexistsl_tac [`SIG`,`Sd`] >>
     qpat_x_assum `Q = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
     ASM_REWRITE_TAC []) >>
  `ag_comp X d y = pb_med X k h` by
    (qunabbrev_tac `P` >> metis_tac[fagt_10_3_c5_aux_uniq]) >>
  metis_tac[]
QED

(* aux for 10.3-c1: the coded pullback with its typing is a pullback in AGraphs_ATG *)
Theorem fagt_10_3_c1_aux_atg:
  !SIG Sd zc TG pv pe pn pa pd A tA B tB C tC f g.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_typed_attr_gmor SIG Sd zc TG A tA C tC f /\
    is_typed_attr_gmor SIG Sd zc TG B tB C tC g ==>
    is_pullback (AGraphs_ATG SIG Sd zc TG)
      ((cpb_obj SIG pv pe pn pa pd A B f g,
        ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
       (B,tB), (A,tA), (C,tC))
      (((A,tA),(f,(C,tC))), ((B,tB),(g,(C,tC))))
      (((cpb_obj SIG pv pe pn pa pd A B f g,
         ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
        (cpb_p2 SIG pv pe pn pa pd A B f g, (B,tB))),
       ((cpb_obj SIG pv pe pn pa pd A B f g,
         ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
        (cpb_p1 SIG pv pe pn pa pd A B f g, (A,tA))))
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_8_def] >>
  `is_attr_gmor SIG Sd (FST A) (SND A) (FST C) (SND C) (FST f) (SND f) /\
   is_attr_gmor SIG Sd (FST B) (SND B) (FST C) (SND C) (FST g) (SND g)`
    by fs[fagt_8_6_def] >>
  `is_pullback (AGraphs SIG Sd)
      (cpb_obj SIG pv pe pn pa pd A B f g, B, A, C) (f,g)
      (cpb_p2 SIG pv pe pn pa pd A B f g, cpb_p1 SIG pv pe pn pa pd A B f g)`
    by (irule fagt_10_3_c1_aux_pb >> ASM_REWRITE_TAC []) >>
  `(AGraphs SIG Sd).comp (cpb_obj SIG pv pe pn pa pd A B f g) B (TG, final_alg_on zc SIG) tB
     (cpb_p2 SIG pv pe pn pa pd A B f g) =
   ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)`
    by simp[fagt_10_3_c5_aux_ag] >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule fagt_A_23_aux_slice >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (fs[fagt_8_6_def] >> NO_TAC) >>
  TRY (simp[fagt_8_12_aux_cat] >> NO_TAC) >>
  fs[fagt_8_6_def, fagt_8_7_atg_def]
QED

(* aux for 10.3-c1: the coded pullback, its components and projections *)
Theorem fagt_10_3_c1_aux_main:
  !SIG Sd zc TG pv pe pn pa pd A tA B tB C tC f g.
    pb_inj pv /\ pb_inj pe /\ pb_inj pn /\ pb_inj pa /\ pb_inj pd /\
    is_typed_attr_gmor SIG Sd zc TG A tA C tC f /\
    is_typed_attr_gmor SIG Sd zc TG B tB C tC g ==>
    is_pullback (AGraphs_ATG SIG Sd zc TG)
      ((cpb_obj SIG pv pe pn pa pd A B f g,
        ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
       (B,tB), (A,tA), (C,tC))
      (((A,tA),(f,(C,tC))), ((B,tB),(g,(C,tC))))
      (((cpb_obj SIG pv pe pn pa pd A B f g,
         ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
        (cpb_p2 SIG pv pe pn pa pd A B f g, (B,tB))),
       ((cpb_obj SIG pv pe pn pa pd A B f g,
         ag_comp (cpb_obj SIG pv pe pn pa pd A B f g) tB (cpb_p2 SIG pv pe pn pa pd A B f g)),
        (cpb_p1 SIG pv pe pn pa pd A B f g, (A,tA)))) /\
    (FST (cpb_obj SIG pv pe pn pa pd A B f g)).VG =
      IMAGE pv {(a,b) | a IN (FST A).VG /\ b IN (FST B).VG /\ (FST f).fVG a = (FST g).fVG b} /\
    (FST (cpb_obj SIG pv pe pn pa pd A B f g)).VD =
      IMAGE pd {(a,b) | a IN (FST A).VD /\ b IN (FST B).VD /\ (FST f).fVD a = (FST g).fVD b} /\
    (FST (cpb_obj SIG pv pe pn pa pd A B f g)).EG =
      IMAGE pe {(a,b) | a IN (FST A).EG /\ b IN (FST B).EG /\ (FST f).fEG a = (FST g).fEG b} /\
    (FST (cpb_obj SIG pv pe pn pa pd A B f g)).ENA =
      IMAGE pn {(a,b) | a IN (FST A).ENA /\ b IN (FST B).ENA /\ (FST f).fENA a = (FST g).fENA b} /\
    (FST (cpb_obj SIG pv pe pn pa pd A B f g)).EEA =
      IMAGE pa {(a,b) | a IN (FST A).EEA /\ b IN (FST B).EEA /\ (FST f).fEEA a = (FST g).fEEA b} /\
    (!s. (SND (cpb_obj SIG pv pe pn pa pd A B f g)).carrier s =
         IMAGE pd {(a,b) | a IN (SND A).carrier s /\ b IN (SND B).carrier s /\
                           SND f s a = SND g s b}) /\
    (!a b. a IN (FST A).VG /\ b IN (FST B).VG /\ (FST f).fVG a = (FST g).fVG b ==>
       (FST (cpb_p1 SIG pv pe pn pa pd A B f g)).fVG (pv (a,b)) = a /\
       (FST (cpb_p2 SIG pv pe pn pa pd A B f g)).fVG (pv (a,b)) = b) /\
    (!a b. a IN (FST A).VD /\ b IN (FST B).VD /\ (FST f).fVD a = (FST g).fVD b ==>
       (FST (cpb_p1 SIG pv pe pn pa pd A B f g)).fVD (pd (a,b)) = a /\
       (FST (cpb_p2 SIG pv pe pn pa pd A B f g)).fVD (pd (a,b)) = b) /\
    (!a b. a IN (FST A).EG /\ b IN (FST B).EG /\ (FST f).fEG a = (FST g).fEG b ==>
       (FST (cpb_p1 SIG pv pe pn pa pd A B f g)).fEG (pe (a,b)) = a /\
       (FST (cpb_p2 SIG pv pe pn pa pd A B f g)).fEG (pe (a,b)) = b) /\
    (!a b. a IN (FST A).ENA /\ b IN (FST B).ENA /\ (FST f).fENA a = (FST g).fENA b ==>
       (FST (cpb_p1 SIG pv pe pn pa pd A B f g)).fENA (pn (a,b)) = a /\
       (FST (cpb_p2 SIG pv pe pn pa pd A B f g)).fENA (pn (a,b)) = b) /\
    (!a b. a IN (FST A).EEA /\ b IN (FST B).EEA /\ (FST f).fEEA a = (FST g).fEEA b ==>
       (FST (cpb_p1 SIG pv pe pn pa pd A B f g)).fEEA (pa (a,b)) = a /\
       (FST (cpb_p2 SIG pv pe pn pa pd A B f g)).fEEA (pa (a,b)) = b) /\
    (!s a b. a IN (SND A).carrier s /\ b IN (SND B).carrier s /\ SND f s a = SND g s b ==>
       SND (cpb_p1 SIG pv pe pn pa pd A B f g) s (pd (a,b)) = a /\
       SND (cpb_p2 SIG pv pe pn pa pd A B f g) s (pd (a,b)) = b)
Proof
  rpt gen_tac >> strip_tac >>
  `(!x. pb_dec pv (pv x) = x) /\ (!x. pb_dec pe (pe x) = x) /\
   (!x. pb_dec pn (pn x) = x) /\ (!x. pb_dec pa (pa x) = x) /\
   (!x. pb_dec pd (pd x) = x)` by metis_tac[pb_dec_p] >>
  conj_tac >- (irule fagt_10_3_c1_aux_atg >> ASM_REWRITE_TAC []) >>
  REWRITE_TAC [cpb_obj_def, cpb_p1_def, cpb_p2_def, fagt_10_3_c1_aux_code_sets] >>
  rpt conj_tac >>
  TRY (simp[pb_obj_def, fagt_10_3_c3_def, fagt_10_3_c4_def, pb_in_def, EXTENSION] >>
       NO_TAC) >>
  TRY (gen_tac >> simp[pb_obj_def, fagt_10_3_c4_def] >> AP_TERM_TAC >>
       simp[EXTENSION, pairTheory.FORALL_PROD, pb_in_def] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >>
  simp[ag_comp_def, egmor_comp_def, ag_dec_def, fagt_10_3_c1_aux_code_sets] >>
  simp[pb_obj_def, pb_p1_def, pb_p2_def, fagt_10_3_c3_def, fagt_10_3_c4_def, pb_in_def,
       pb_proj1_def, pb_proj2_def, pb_alg_proj1_def, pb_alg_proj2_def] >>
  rpt IF_CASES_TAC >> fs[] >>
  first_x_assum (qspec_then `(a,b)` mp_tac) >> simp[]
QED

(* aux for 10.3-c1: a component coded by an injection is in bijection with its pair set *)
Theorem fagt_10_3_c1_aux_bij:
  !(p : 'a # 'a -> 'a) S X h1 h2.
    pb_inj p /\ X = IMAGE p S /\
    (!a b. (a,b) IN S ==> h1 (p (a,b)) = a /\ h2 (p (a,b)) = b) ==>
    BIJ (\x. (h1 x, h2 x)) X S
Proof
  rpt strip_tac >> gvs[BIJ_DEF, INJ_DEF, SURJ_DEF, PULL_EXISTS, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* Claim 10.3-c1 p209 l17 | deps: Fact 2.23, Def 8.10, Constr 10.3-c3, Constr 10.3-c4, Claim 10.3-c5 | proof: own *)
Theorem fagt_10_3_c1:
  !SIG Sd zc TG (A : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tA B tB C tC f g.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\ INFINITE univ(:'s) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_typed_attr_gmor SIG Sd zc TG A tA C tC f /\
    is_typed_attr_gmor SIG Sd zc TG B tB C tC g ==>
    ?P q1 q2.
      is_pullback (AGraphs_ATG SIG Sd zc TG)
        ((P, ag_comp P tB q2), (B,tB), (A,tA), (C,tC))
        (((A,tA),(f,(C,tC))), ((B,tB),(g,(C,tC))))
        (((P, ag_comp P tB q2), (q2, (B,tB))), ((P, ag_comp P tB q2), (q1, (A,tA)))) /\
      BIJ (\x. ((FST q1).fVG x, (FST q2).fVG x)) (FST P).VG
        {(a,b) | a IN (FST A).VG /\ b IN (FST B).VG /\ (FST f).fVG a = (FST g).fVG b} /\
      BIJ (\x. ((FST q1).fVD x, (FST q2).fVD x)) (FST P).VD
        {(a,b) | a IN (FST A).VD /\ b IN (FST B).VD /\ (FST f).fVD a = (FST g).fVD b} /\
      BIJ (\x. ((FST q1).fEG x, (FST q2).fEG x)) (FST P).EG
        {(a,b) | a IN (FST A).EG /\ b IN (FST B).EG /\ (FST f).fEG a = (FST g).fEG b} /\
      BIJ (\x. ((FST q1).fENA x, (FST q2).fENA x)) (FST P).ENA
        {(a,b) | a IN (FST A).ENA /\ b IN (FST B).ENA /\ (FST f).fENA a = (FST g).fENA b} /\
      BIJ (\x. ((FST q1).fEEA x, (FST q2).fEEA x)) (FST P).EEA
        {(a,b) | a IN (FST A).EEA /\ b IN (FST B).EEA /\ (FST f).fEEA a = (FST g).fEEA b} /\
      !s. BIJ (\x. (SND q1 s x, SND q2 s x)) ((SND P).carrier s)
            {(a,b) | a IN (SND A).carrier s /\ b IN (SND B).carrier s /\
                     SND f s a = SND g s b}
Proof
  rpt gen_tac >> strip_tac >>
  `?pv : 'vg # 'vg -> 'vg. pb_inj pv` by metis_tac[pb_exists_p] >>
  `?pe : 'eg # 'eg -> 'eg. pb_inj pe` by metis_tac[pb_exists_p] >>
  `?pn : 'ena # 'ena -> 'ena. pb_inj pn` by metis_tac[pb_exists_p] >>
  `?pa : 'eea # 'eea -> 'eea. pb_inj pa` by metis_tac[pb_exists_p] >>
  `?pd : 's # 's -> 's. pb_inj pd` by metis_tac[pb_exists_p] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`pv`,`pe`,`pn`,`pa`,`pd`,`A`,`tA`,`B`,`tB`,`C`,`tC`,`f`,`g`]
    mp_tac fagt_10_3_c1_aux_main >>
  impl_tac >- ASM_REWRITE_TAC [] >> strip_tac >>
  qexistsl_tac [`cpb_obj SIG pv pe pn pa pd A B f g`,
                `cpb_p1 SIG pv pe pn pa pd A B f g`, `cpb_p2 SIG pv pe pn pa pd A B f g`] >>
  ASM_REWRITE_TAC [] >> rpt conj_tac >> TRY gen_tac >>
  irule fagt_10_3_c1_aux_bij >> simp[] >>
  FIRST [qexists_tac `pv`, qexists_tac `pe`, qexists_tac `pn`, qexists_tac `pa`,
         qexists_tac `pd`] >> simp[] >> metis_tac[]
QED
