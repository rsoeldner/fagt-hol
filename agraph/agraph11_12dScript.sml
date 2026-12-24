Theory agraph11_12d

Ancestors agraph11_12b agraph8_12 agraph8_11c1 agraph11_12t agraph11_12u1 agraph8_6 agraph8_4 agraph8_1 catA_43c1 catA_4 catA_3 catA_1 algB_9 algB_8 algB_7 algB_1 graph2_2 pred_set pair list

(* aux for 11.12: the objects of ComCat_Id *)
Theorem fagt_11_12_aux_30:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D : ('a,'o,'s) alg) op.
    (G,D,op) IN (ComCat_Id SIG Sd).obj <=>
    wf_egraph G /\ is_alg SIG D /\
    G.VD = {(s,x) | s IN Sd /\ x IN D.carrier s} /\
    op = (\i:num. if i = 1 then (\p. if p IN G.VD then p else ARB) else ARB)
Proof
  rpt gen_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_obj_def,
       fagt_11_12_u1_comma_def, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  eq_tac >> strip_tac >> gvs[]
  >- (simp[FUN_EQ_THM] >> rw[] >> gvs[] >> first_x_assum (qspec_then `i` mp_tac) >> simp[])
  >> rw[]
QED

(* aux for 11.12: the morphisms of ComCat_Id *)
Theorem fagt_11_12_aux_31:
  !(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D1 : ('a,'o,'s) alg) op1 G2 D2 op2 fa fb.
    (G1,D1,op1) IN (ComCat_Id SIG Sd).obj /\ (G2,D2,op2) IN (ComCat_Id SIG Sd).obj ==>
    ((fa,fb) IN (ComCat_Id SIG Sd).hom (G1,D1,op1) (G2,D2,op2) <=>
     is_egmor G1 G2 fa /\ is_hom SIG D1 D2 fb /\
     (!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) = (s, fb s x)))
Proof
  rpt gen_tac >> simp[fagt_11_12_aux_30] >> strip_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  Cases_on `is_egmor G1 G2 fa` >> simp[] >>
  Cases_on `is_hom SIG D1 D2 fb` >> simp[] >>
  simp[FUN_EQ_THM, FORALL_PROD] >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) IN G2.VD` by
    (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==>
         ?s' x'. fa.fVD (s,x) = (s',x') /\ s' IN Sd /\ x' IN D2.carrier s'` by
    (rpt strip_tac >> res_tac >> gvs[]) >>
  simp[] >> eq_tac >> rpt strip_tac >> rw[] >> gvs[] >>
  TRY (first_x_assum (qspecl_then [`s`,`x`] mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 11.12: composition and identities of ComCat_Id *)
Theorem fagt_11_12_aux_32:
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1 Y Z ga gb fa fb.
     (ComCat_Id SIG Sd).comp (G1,D1,op1) Y Z (ga,gb) (fa,fb) =
     (egmor_comp G1 ga fa,
      (\s x. if x IN D1.carrier s then gb s (fb s x) else ARB))) /\
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1.
     (ComCat_Id SIG Sd).id (G1,D1,op1) =
     (egmor_id G1, (\s x. if x IN D1.carrier s then x else ARB)))
Proof
  conj_tac >> rpt gen_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_41_def, fagt_8_3_def, fagt_B_9_def]
QED

(* aux for 11.12: an algebra carried along sortwise injective maps *)
Theorem fagt_11_12_aux_33:
  !(SIG : ('o,'s) alg_sig) (D : ('a,'o,'s) alg) (k : 's -> 'a -> 'a) kinv.
    wf_sig SIG /\ is_alg SIG D /\
    (!s x. x IN D.carrier s ==> kinv s (k s x) = x) ==>
    ?(D' : ('a,'o,'s) alg) h h'.
      is_alg SIG D' /\ (!s. D'.carrier s = IMAGE (k s) (D.carrier s)) /\
      is_hom SIG D D' h /\ is_hom SIG D' D h' /\
      (!s x. x IN D.carrier s ==> h s x = k s x) /\
      (!s y. y IN D'.carrier s ==> h' s y = kinv s y)
Proof
  rpt strip_tac >>
  qabbrev_tac `D' = <| carrier := (\s. IMAGE (k s) (D.carrier s));
     opfn := (\op args.
       if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                !i. i < LENGTH w ==>
                    EL i args IN IMAGE (k (EL i w)) (D.carrier (EL i w))
       then k (SND (@ws. op IN SIG.ops ws))
              (D.opfn op (GENLIST (\i. kinv (EL i (FST (@ws. op IN SIG.ops ws)))
                                            (EL i args))
                                  (LENGTH (FST (@ws. op IN SIG.ops ws)))))
       else ARB) |> : ('a,'o,'s) alg` >>
  qexistsl_tac [`D'`, `\s x. if x IN D.carrier s then k s x else ARB`,
                `\s y. if y IN D'.carrier s then kinv s y else ARB`] >>
  `!s. D'.carrier s = IMAGE (k s) (D.carrier s)` by simp[Abbr `D'`] >>
  `!op w s. op IN SIG.ops (w,s) ==> (@ws. op IN SIG.ops ws) = (w,s)` by
    (rpt strip_tac >> irule SELECT_UNIQUE >> Cases >>
     fs[fagt_B_1_def, IN_DISJOINT] >> metis_tac[]) >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN D'.carrier (EL i w)) ==>
       D'.opfn op args =
       k s (D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w))) /\
       D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w)) IN
         D.carrier s` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (simp[Abbr `D'`] >> res_tac >> simp[] >> rw[] >> gvs[] >> metis_tac[])
     >> fs[fagt_B_7_def] >> first_x_assum irule >> simp[] >>
     qexists_tac `w` >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!i. i < LENGTH w ==> _` drule >> strip_tac >> gvs[]) >>
  `is_alg SIG D'` by
    (simp[fagt_B_7_def] >> rpt conj_tac
     >- fs[fagt_B_7_def]
     >- (rpt strip_tac >> first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >>
         simp[] >> metis_tac[])
     >> rpt strip_tac >> simp[Abbr `D'`] >> rw[] >> gvs[] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (simp[fagt_B_8_def] >> rpt strip_tac >>
      `D.opfn op args IN D.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      simp[] >>
      first_x_assum (qspecl_then [`w`,`s`,`op`,
        `GENLIST (\i. if EL i args IN D.carrier (EL i w) then k (EL i w) (EL i args)
                      else ARB) (LENGTH w)`] mp_tac) >>
      simp[] >> disch_then kall_tac >>
      AP_TERM_TAC >> AP_TERM_TAC >> irule LIST_EQ >> simp[])
  >> simp[fagt_B_8_def] >> rpt conj_tac
  >- (rw[] >> gvs[])
  >- (rw[] >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >>
  impl_tac >- asm_simp_tac std_ss [IN_IMAGE] >> strip_tac >>
  qabbrev_tac `z = D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w))` >>
  `kinv s (k s z) = z` by metis_tac[] >>
  qpat_x_assum `D'.opfn _ _ = _` SUBST1_TAC >>
  IF_CASES_TAC >| [ALL_TAC, metis_tac[]] >>
  pop_assum kall_tac >> asm_rewrite_tac [] >> simp[Abbr `z`] >>
  AP_TERM_TAC >> irule LIST_EQ >> simp[] >> rw[] >> metis_tac[]
QED

(* aux for 11.12: every object of ComCat_Id is isomorphic to one of the subcategory *)
Theorem fagt_11_12_aux_34:
  !(SIG : ('o,'s) alg_sig) Sd (e : 's # 'a -> 'a)
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)).
    wf_sig SIG /\ INJ e (Sd CROSS univ(:'a)) univ(:'a) /\
    X IN (ComCat_Id SIG Sd).obj ==>
    ?Y i. Y IN (ag1112_C SIG Sd).obj /\ iso (ComCat_Id SIG Sd) Y X i /\
          (FST i).fVG = (\v. if v IN (FST X).VG then v else ARB) /\
          (FST i).fEG = (\v. if v IN (FST X).EG then v else ARB) /\
          (FST i).fENA = (\v. if v IN (FST X).ENA then v else ARB) /\
          (FST i).fEEA = (\v. if v IN (FST X).EEA then v else ARB)
Proof
  rpt gen_tac >> PairCases_on `X` >> strip_tac >>
  rename1 `(G,D,op) IN _` >>
  qabbrev_tac `k = \s x. if s IN Sd then e (s,x) else x` >>
  qabbrev_tac `kinv = \s y. if s IN Sd then (@x. e (s,x) = y) else y` >>
  `!s x. kinv s (k s x) = x` by
    (rw[Abbr `k`, Abbr `kinv`] >> irule SELECT_UNIQUE >>
     fs[INJ_DEF, FORALL_PROD] >> metis_tac[]) >>
  `!s1 s2 x y. s1 IN Sd /\ s2 IN Sd /\ k s1 x = k s2 y ==> s1 = s2` by
    (rw[Abbr `k`] >> fs[INJ_DEF, FORALL_PROD] >> metis_tac[]) >>
  `is_alg SIG D` by fs[fagt_11_12_aux_30] >>
  qspecl_then [`SIG`,`D`,`k`,`kinv`] mp_tac fagt_11_12_aux_33 >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `VD' = {(s,y) | s IN Sd /\ y IN D'.carrier s}` >>
  qabbrev_tac `G' = <| VG := G.VG; EG := G.EG; VD := VD';
        ENA := G.ENA; EEA := G.EEA;
        sourceG := G.sourceG; targetG := G.targetG;
        sourceNA := G.sourceNA;
        targetNA := (\a. if a IN G.ENA
                         then (FST (G.targetNA a),
                               k (FST (G.targetNA a)) (SND (G.targetNA a)))
                         else (ARB, ARB));
        sourceEA := G.sourceEA;
        targetEA := (\a. if a IN G.EEA
                         then (FST (G.targetEA a),
                               k (FST (G.targetEA a)) (SND (G.targetEA a)))
                         else (ARB, ARB)) |> :
        ('eea,'eg,'ena,'s # 'a,'vg) egraph` >>
  qabbrev_tac `gi = <| fVG := (\v. if v IN G.VG then v else ARB);
        fEG := (\v. if v IN G.EG then v else ARB);
        fENA := (\v. if v IN G.ENA then v else ARB);
        fEEA := (\v. if v IN G.EEA then v else ARB);
        fVD := (\p. if p IN VD' then (FST p, h' (FST p) (SND p)) else ARB) |> :
        ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s # 'a,'s # 'a,'vg) egmor` >>
  qabbrev_tac `gj = <| fVG := (\v. if v IN G.VG then v else ARB);
        fEG := (\v. if v IN G.EG then v else ARB);
        fENA := (\v. if v IN G.ENA then v else ARB);
        fEEA := (\v. if v IN G.EEA then v else ARB);
        fVD := (\p. if p IN G.VD then (FST p, h (FST p) (SND p)) else ARB) |> :
        ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s # 'a,'s # 'a,'vg) egmor` >>
  qabbrev_tac `op' = (\i:num. if i = 1 then (\p. if p IN VD' then p else ARB)
                              else ARB)` >>
  qexistsl_tac [`(G',D',op')`, `(gi,h')`] >>
  `wf_egraph G /\ G.VD = {(s,x) | s IN Sd /\ x IN D.carrier s}` by
    fs[fagt_11_12_aux_30] >>
  `!p. p IN G.VD <=> FST p IN Sd /\ SND p IN D.carrier (FST p)` by
    simp[FORALL_PROD] >>
  `!p. p IN VD' <=> FST p IN Sd /\ ?x. SND p = k (FST p) x /\ x IN D.carrier (FST p)` by
    simp[Abbr `VD'`, FORALL_PROD] >>
  `wf_egraph G'` by
    (fs[fagt_8_1_def, Abbr `G'`] >> metis_tac[]) >>
  `G'.VD = VD' /\ G'.VG = G.VG /\ G'.EG = G.EG /\ G'.ENA = G.ENA /\ G'.EEA = G.EEA`
    by simp[Abbr `G'`] >>
  `(G',D',op') IN (ag1112_C SIG Sd).obj` by
    (simp[fagt_11_12_aux_9, ag1112_rep_def] >> rpt conj_tac >>
     TRY (simp[Abbr `G'`] >> NO_TAC) >>
     TRY (simp[Abbr `VD'`, EXTENSION] >> NO_TAC) >>
     TRY (simp[Abbr `op'`] >> NO_TAC) >>
     rw[IN_DISJOINT] >> metis_tac[]) >>
  `(G',D',op') IN (ComCat_Id SIG Sd).obj` by
    (simp[fagt_11_12_aux_30] >> simp[Abbr `VD'`, Abbr `op'`, EXTENSION]) >>
  `is_hom SIG D D' h /\ is_hom SIG D' D h'` by simp[] >>
  `(gi,h') IN (ComCat_Id SIG Sd).hom (G',D',op') (G,D,op)` by
    (simp[fagt_11_12_aux_31] >>
     qpat_x_assum `wf_egraph G` mp_tac >> qpat_x_assum `wf_egraph G'` kall_tac >>
     simp[fagt_8_1_egmor_def, fagt_8_1_def, Abbr `gi`, Abbr `G'`] >>
     rpt strip_tac >> gvs[] >> metis_tac[PAIR, FST, SND]) >>
  `(gj,h) IN (ComCat_Id SIG Sd).hom (G,D,op) (G',D',op')` by
    (simp[fagt_11_12_aux_31] >>
     qpat_x_assum `wf_egraph G` mp_tac >> qpat_x_assum `wf_egraph G'` kall_tac >>
     simp[fagt_8_1_egmor_def, fagt_8_1_def, Abbr `gj`, Abbr `G'`] >>
     rpt strip_tac >> gvs[] >> metis_tac[PAIR, FST, SND]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- simp[Abbr `gi`] >>
  simp[fagt_A_9_def] >> qexists_tac `(gj,h)` >>
  simp[fagt_11_12_aux_32, egmor_comp_def, egmor_id_def, FUN_EQ_THM] >>
  simp[Abbr `gi`, Abbr `gj`, egmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac >> rw[] >> gvs[] >> metis_tac[PAIR, FST, SND]
QED

(* aux for 11.12: ComCat_Id is a category *)
Theorem fagt_11_12_aux_35:
  !(SIG : ('o,'s) alg_sig) Sd.
    is_category (ComCat_Id SIG Sd :
      (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s # 'a,'s # 'a,'vg) egmor # ('s -> 'a -> 'a),
       ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
       (num -> 's # 'a -> 's # 'a)) cat)
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_10_def] >> rpt conj_tac
  >- (simp[FORALL_PROD] >> rpt strip_tac >>
      simp[fagt_11_12_aux_32, fagt_11_12_aux_31] >>
      fs[fagt_11_12_aux_30] >> rpt conj_tac
      >- (fs[fagt_8_1_def] >> simp[fagt_8_1_egmor_def, egmor_id_def] >> rw[])
      >- (irule fagt_8_12_aux_idhom >> simp[])
      >> simp[egmor_id_def])
  >- (simp[FORALL_PROD] >> rpt gen_tac >> strip_tac >>
      simp[fagt_11_12_aux_32] >>
      rpt (qpat_x_assum `_ IN (ComCat_Id _ _).hom _ _` mp_tac) >>
      simp[fagt_11_12_aux_31] >> rpt strip_tac
      >- (irule fagt_8_11_c1_aux_egmor >> fs[fagt_11_12_aux_30] >> metis_tac[])
      >- (irule fagt_8_11_c1_aux_hom >> metis_tac[])
      >> fs[fagt_11_12_aux_30] >> simp[egmor_comp_def] >>
      first_x_assum irule >> fs[fagt_B_8_def])
  >- (simp[FORALL_PROD] >> rpt gen_tac >> strip_tac >>
      simp[fagt_11_12_aux_32] >>
      rpt (qpat_x_assum `_ IN (ComCat_Id _ _).hom _ _` mp_tac) >>
      simp[fagt_11_12_aux_31] >> rpt strip_tac >>
      fs[fagt_8_1_egmor_def, fagt_B_8_def] >>
      simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[])
  >> simp[FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  simp[fagt_11_12_aux_32] >>
  rpt (qpat_x_assum `_ IN (ComCat_Id _ _).hom _ _` mp_tac) >>
  simp[fagt_11_12_aux_31] >> rpt strip_tac >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >>
  simp[egmor_comp_def, egmor_id_def, egmor_component_equality, FUN_EQ_THM] >>
  rw[] >> metis_tac[]
QED

(* aux for 11.12: with disjoint carriers, the identity is an isomorphism from an object
   of the subcategory *)
Theorem fagt_11_12_aux_38:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)).
    X IN (ComCat_Id SIG Sd).obj /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
             DISJOINT ((FST (SND X)).carrier s1) ((FST (SND X)).carrier s2)) ==>
    ?Y. Y IN (ag1112_C SIG Sd).obj /\
        iso (ComCat_Id SIG Sd) Y X ((ComCat_Id SIG Sd).id X) /\
        (X IN (ag1112_C SIG Sd).obj ==> Y = X)
Proof
  rpt gen_tac >> PairCases_on `X` >> simp[] >> strip_tac >>
  rename1 `(G,D,op) IN _` >>
  qabbrev_tac `G' = G with <|
        targetNA := (\a. if a IN G.ENA then G.targetNA a
                         else (ARB, SND (G.targetNA a)));
        targetEA := (\a. if a IN G.EEA then G.targetEA a
                         else (ARB, SND (G.targetEA a))) |>` >>
  qexists_tac `(G',D,op)` >>
  `wf_egraph G /\ is_alg SIG D /\ G.VD = {(s,x) | s IN Sd /\ x IN D.carrier s}` by
    fs[fagt_11_12_aux_30] >>
  `G'.VD = G.VD /\ G'.VG = G.VG /\ G'.EG = G.EG /\ G'.ENA = G.ENA /\ G'.EEA = G.EEA`
    by simp[Abbr `G'`] >>
  `wf_egraph G'` by
    (qpat_x_assum `wf_egraph G` mp_tac >> simp[fagt_8_1_def] >> simp[Abbr `G'`]) >>
  `(G',D,op) IN (ComCat_Id SIG Sd).obj` by fs[fagt_11_12_aux_30] >>
  `(G',D,op) IN (ag1112_C SIG Sd).obj` by
    (fs[fagt_11_12_aux_9, fagt_11_12_aux_30] >>
     simp[ag1112_rep_def, Abbr `G'`]) >>
  `egmor_id G' = egmor_id G` by simp[egmor_id_def] >>
  `is_hom SIG D D (\s x. if x IN D.carrier s then x else ARB)` by
    (irule fagt_8_12_aux_idhom >> simp[]) >>
  `is_egmor G' G (egmor_id G) /\ is_egmor G G' (egmor_id G)` by
    (qpat_x_assum `wf_egraph G` mp_tac >> qpat_x_assum `wf_egraph G'` kall_tac >>
     qpat_x_assum `egmor_id G' = _` kall_tac >>
     simp[fagt_8_1_def, fagt_8_1_egmor_def, egmor_id_def, Abbr `G'`] >>
     rpt strip_tac >> rw[]) >>
  `!s x. s IN Sd /\ x IN D.carrier s ==> (egmor_id G).fVD (s,x) = (s,x)` by
    simp[egmor_id_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (simp[fagt_A_9_def, fagt_11_12_aux_32] >>
      conj_tac >- simp[fagt_11_12_aux_31] >>
      qexists_tac `(egmor_id G, (\s x. if x IN D.carrier s then x else ARB))` >>
      simp[fagt_11_12_aux_31, fagt_11_12_aux_32] >>
      simp[egmor_comp_def, egmor_id_def, egmor_component_equality, FUN_EQ_THM] >>
      rw[])
  >> simp[fagt_11_12_aux_9, ag1112_rep_def] >> strip_tac >>
  simp[Abbr `G'`, egraph_component_equality, FUN_EQ_THM] >>
  rw[] >> metis_tac[PAIR, FST, SND]
QED
