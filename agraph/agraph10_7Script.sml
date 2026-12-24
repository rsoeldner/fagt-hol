Theory agraph10_7

Ancestors agraph10_5u1 agraph10_5 agraph4_11c9 agraph11_17 agraph11_11 hlr6_1 case13_13 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_11c2 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c8 graph2_3 graph2_2 catA_19 catA_1b catA_1 algB_8 algB_7 pred_set

(* aux for 10.7: the boundary of 10.5-u1 is itself a candidate, hence the least one *)
Theorem fagt_10_7_aux_bcand:
  !G H f.
    (!e. e IN (FST G).EG ==> (FST G).sourceG e IN (FST G).VG /\ (FST G).targetG e IN (FST G).VG) /\
    (!e. e IN (FST G).ENA ==> (FST G).sourceNA e IN (FST G).VG) /\
    (!e. e IN (FST G).EEA ==> (FST G).sourceEA e IN (FST G).EG) ==>
    bc_cand G H f (FST (bc_boundary G H f)) /\
    !B'. bc_cand G H f B' ==>
         (FST (bc_boundary G H f)).VG SUBSET B'.VG /\
         (FST (bc_boundary G H f)).EG SUBSET B'.EG /\
         (FST (bc_boundary G H f)).ENA SUBSET B'.ENA /\
         (FST (bc_boundary G H f)).EEA SUBSET B'.EEA
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (rw[bc_cand_def, fagt_10_5_u1_B_def, SUBSET_DEF] >>
      fs[bc_cand_def, SUBSET_DEF, bc_vstar_def, bc_estar_def,
         bc_nstar_def, bc_astar_def] >> metis_tac[])
  >> rw[fagt_10_5_u1_B_def, SUBSET_DEF]
QED

(* aux for 10.7: the inclusion b : B -> G of 10.5-u1 *)
Definition bc_b_def:
  bc_b (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (egmor_id (FST (bc_boundary G H f)),
     (\s x. if x IN (SND G).carrier s then x else ARB))
End

(* aux for 10.7: the inclusion c : C -> H of 10.5-u1 *)
Definition bc_c_def:
  bc_c (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (egmor_id (FST (bc_context G H f)),
     (\s x. if x IN (SND H).carrier s then x else ARB))
End

(* aux for 10.7: g : B -> C of 10.5-u1, the restriction of f *)
Definition bc_g_def:
  bc_g (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
       (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (<| fVG := (\v. if v IN (FST (bc_boundary G H f)).VG then (FST f).fVG v else ARB);
        fVD := (\v. if v IN (FST G).VD then (FST f).fVD v else ARB);
        fEG := (\v. if v IN (FST (bc_boundary G H f)).EG then (FST f).fEG v else ARB);
        fENA := (\v. if v IN (FST (bc_boundary G H f)).ENA then (FST f).fENA v else ARB);
        fEEA := (\v. if v IN (FST (bc_boundary G H f)).EEA then (FST f).fEEA v else ARB) |>,
     (\s x. if x IN (SND G).carrier s then SND f s x else ARB))
End

(* aux for 10.7: one sort of the boundary-context square is a pushout of sets *)
Theorem fagt_10_7_aux_spo:
  !Bs Gs Hs (f : 'a -> 'a).
    Bs SUBSET Gs /\ (!x. x IN Gs ==> f x IN Hs) /\ (!x. x NOTIN Gs ==> f x = ARB) /\
    (!x y. x IN Gs /\ y IN Gs /\ x <> y /\ f x = f y ==> x IN Bs) ==>
    spo Bs Gs ((Hs DIFF IMAGE f Gs) UNION IMAGE f Bs)
      (\v. if v IN Bs then v else ARB) (\v. if v IN Bs then f v else ARB) Hs
      (\v. if v IN (Hs DIFF IMAGE f Gs) UNION IMAGE f Bs then v else ARB) f
Proof
  rpt strip_tac >> irule fagt_2_25_c2_aux_spo >>
  fs[SUBSET_DEF] >> rpt conj_tac >> rpt strip_tac >> gvs[] >>
  TRY (simp[EXISTS_UNIQUE_THM]) >> metis_tac[]
QED

(* aux for 10.7: the same, with the maps and the context set named *)
Theorem fagt_10_7_aux_spo2:
  !Bs Gs Hs (f : 'a -> 'a) Cs b g c.
    Cs = (Hs DIFF IMAGE f Gs) UNION IMAGE f Bs /\
    b = (\v. if v IN Bs then v else ARB) /\ g = (\v. if v IN Bs then f v else ARB) /\
    c = (\v. if v IN Cs then v else ARB) /\
    Bs SUBSET Gs /\ (!x. x IN Gs ==> f x IN Hs) /\ (!x. x NOTIN Gs ==> f x = ARB) /\
    (!x y. x IN Gs /\ y IN Gs /\ x <> y /\ f x = f y ==> x IN Bs) ==>
    spo Bs Gs Cs b g Hs c f
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  irule fagt_10_7_aux_spo >> asm_rewrite_tac[]
QED

(* aux for 10.7: the boundary is an attributed graph *)
Theorem fagt_10_7_aux_Bobj:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj ==> bc_boundary G H f IN (AGraphs SIG Sd).obj
Proof
  rpt strip_tac >> fs[fagt_8_6_def, fagt_8_4_def] >>
  conj_tac >- (fs[fagt_8_1_def] >> rw[fagt_10_5_u1_B_def] >> res_tac >> fs[bc_cand_def]) >>
  fs[fagt_10_5_u1_B_def]
QED

(* aux for 10.7: the boundary lies in G, is closed, and holds the starred sets *)
Theorem fagt_10_7_aux_Bfacts:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj ==>
    (FST (bc_boundary G H f)).VG SUBSET (FST G).VG /\
    (FST (bc_boundary G H f)).EG SUBSET (FST G).EG /\
    (FST (bc_boundary G H f)).ENA SUBSET (FST G).ENA /\
    (FST (bc_boundary G H f)).EEA SUBSET (FST G).EEA /\
    bc_vstar G H f SUBSET (FST (bc_boundary G H f)).VG /\
    bc_estar G H f SUBSET (FST (bc_boundary G H f)).EG /\
    bc_nstar G f SUBSET (FST (bc_boundary G H f)).ENA /\
    bc_astar G f SUBSET (FST (bc_boundary G H f)).EEA
Proof
  rpt gen_tac >> strip_tac >>
  `(!e. e IN (FST G).EG ==> (FST G).sourceG e IN (FST G).VG /\ (FST G).targetG e IN (FST G).VG) /\
   (!e. e IN (FST G).ENA ==> (FST G).sourceNA e IN (FST G).VG) /\
   (!e. e IN (FST G).EEA ==> (FST G).sourceEA e IN (FST G).EG)` by
    fs[fagt_8_6_def, fagt_8_4_def, fagt_8_1_def] >>
  `bc_cand G H f (FST (bc_boundary G H f))` by
    (irule (cj 1 (SPEC_ALL fagt_10_7_aux_bcand)) >> asm_rewrite_tac[]) >>
  fs[bc_cand_def]
QED

(* aux for 10.7: one source map of the context stays inside the context *)
Theorem fagt_10_7_aux_ctx:
  !(Bv : 'v set) Gv Hv (fv : 'v -> 'v) (Be : 'e set) Ge He (fe : 'e -> 'e) sG sH.
    (!e. e IN Ge ==> fv (sG e) = sH (fe e)) /\ (!e. e IN He ==> sH e IN Hv) /\
    (!e. e IN Be ==> sG e IN Bv) /\ Be SUBSET Ge /\
    (!v e. v IN Gv /\ e IN He /\ e NOTIN IMAGE fe Ge /\ fv v = sH e ==> v IN Bv) ==>
    !e. e IN (He DIFF IMAGE fe Ge) UNION IMAGE fe Be ==>
        sH e IN (Hv DIFF IMAGE fv Gv) UNION IMAGE fv Bv
Proof
  rw[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.7: the boundary holds every identification point *)
Theorem fagt_10_7_aux_Bid:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj ==>
    (!x y. x IN (FST G).VG /\ y IN (FST G).VG /\ x <> y /\ (FST f).fVG x = (FST f).fVG y ==>
           x IN (FST (bc_boundary G H f)).VG) /\
    (!x y. x IN (FST G).EG /\ y IN (FST G).EG /\ x <> y /\ (FST f).fEG x = (FST f).fEG y ==>
           x IN (FST (bc_boundary G H f)).EG) /\
    (!x y. x IN (FST G).ENA /\ y IN (FST G).ENA /\ x <> y /\ (FST f).fENA x = (FST f).fENA y ==>
           x IN (FST (bc_boundary G H f)).ENA) /\
    (!x y. x IN (FST G).EEA /\ y IN (FST G).EEA /\ x <> y /\ (FST f).fEEA x = (FST f).fEEA y ==>
           x IN (FST (bc_boundary G H f)).EEA)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[SUBSET_DEF, bc_vstar_def, bc_estar_def, bc_nstar_def, bc_astar_def] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 10.7: the context is an attributed graph *)
Theorem fagt_10_7_aux_Cobj:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H ==>
    bc_context G H f IN (AGraphs SIG Sd).obj
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `wf_egraph (FST (bc_boundary G H f)) /\ wf_egraph (FST H) /\
   is_egmor (FST G) (FST H) (FST f)` by fs[fagt_8_6_def, fagt_8_4_def, fagt_8_4_mor_def] >>
  `(FST (bc_boundary G H f)).sourceG = (FST G).sourceG /\
   (FST (bc_boundary G H f)).targetG = (FST G).targetG /\
   (FST (bc_boundary G H f)).sourceNA = (FST G).sourceNA /\
   (FST (bc_boundary G H f)).sourceEA = (FST G).sourceEA` by simp[fagt_10_5_u1_B_def] >>
  qabbrev_tac `B = FST (bc_boundary G H f)` >>
  qpat_x_assum `wf_egraph B` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `wf_egraph (FST H)` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `!e. e IN ((FST H).EG DIFF IMAGE (FST f).fEG (FST G).EG) UNION IMAGE (FST f).fEG B.EG ==>
       (FST H).sourceG e IN ((FST H).VG DIFF IMAGE (FST f).fVG (FST G).VG) UNION
                              IMAGE (FST f).fVG B.VG` by
    (ho_match_mp_tac fagt_10_7_aux_ctx >> qexists_tac `(FST G).sourceG` >> rfs[] >>
     rpt strip_tac >> fs[SUBSET_DEF] >> first_x_assum irule >>
     simp[bc_vstar_def] >> metis_tac[]) >>
  `!e. e IN ((FST H).EG DIFF IMAGE (FST f).fEG (FST G).EG) UNION IMAGE (FST f).fEG B.EG ==>
       (FST H).targetG e IN ((FST H).VG DIFF IMAGE (FST f).fVG (FST G).VG) UNION
                              IMAGE (FST f).fVG B.VG` by
    (ho_match_mp_tac fagt_10_7_aux_ctx >> qexists_tac `(FST G).targetG` >> rfs[] >>
     rpt strip_tac >> fs[SUBSET_DEF] >> first_x_assum irule >>
     simp[bc_vstar_def] >> metis_tac[]) >>
  `!e. e IN ((FST H).ENA DIFF IMAGE (FST f).fENA (FST G).ENA) UNION IMAGE (FST f).fENA B.ENA ==>
       (FST H).sourceNA e IN ((FST H).VG DIFF IMAGE (FST f).fVG (FST G).VG) UNION
                              IMAGE (FST f).fVG B.VG` by
    (ho_match_mp_tac fagt_10_7_aux_ctx >> qexists_tac `(FST G).sourceNA` >> rfs[] >>
     rpt strip_tac >> fs[SUBSET_DEF] >> first_x_assum irule >>
     simp[bc_vstar_def] >> metis_tac[]) >>
  `!e. e IN ((FST H).EEA DIFF IMAGE (FST f).fEEA (FST G).EEA) UNION IMAGE (FST f).fEEA B.EEA ==>
       (FST H).sourceEA e IN ((FST H).EG DIFF IMAGE (FST f).fEG (FST G).EG) UNION
                              IMAGE (FST f).fEG B.EG` by
    (ho_match_mp_tac fagt_10_7_aux_ctx >> qexists_tac `(FST G).sourceEA` >> rfs[] >>
     rpt strip_tac >> fs[SUBSET_DEF] >> first_x_assum irule >>
     simp[bc_estar_def] >> metis_tac[]) >>
  `(!e. e IN ((FST H).ENA DIFF IMAGE (FST f).fENA (FST G).ENA) UNION IMAGE (FST f).fENA B.ENA ==>
        e IN (FST H).ENA) /\
   (!e. e IN ((FST H).EEA DIFF IMAGE (FST f).fEEA (FST G).EEA) UNION IMAGE (FST f).fEEA B.EEA ==>
        e IN (FST H).EEA)` by
    (qpat_x_assum `B.ENA SUBSET _` mp_tac >> qpat_x_assum `B.EEA SUBSET _` mp_tac >>
     qpat_x_assum `!e. e IN (FST G).ENA ==> _ IN (FST H).ENA` mp_tac >>
     qpat_x_assum `!e. e IN (FST G).EEA ==> _ IN (FST H).EEA` mp_tac >>
     rpt (pop_assum kall_tac) >> rw[SUBSET_DEF] >> metis_tac[]) >>
  `!e. e IN (FST H).ENA ==> (FST H).targetNA e IN (FST H).VD` by asm_rewrite_tac[] >>
  `!e. e IN (FST H).EEA ==> (FST H).targetEA e IN (FST H).VD` by asm_rewrite_tac[] >>
  `wf_egraph (FST (bc_context G H f))` by
    (simp[fagt_8_1_def, fagt_10_5_u1_C_def] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> first_x_assum irule >> first_x_assum irule >> asm_rewrite_tac[]) >>
  `is_attr_graph SIG Sd (FST H) (SND H)` by fs[fagt_8_6_def] >>
  simp[fagt_8_6_def] >> fs[fagt_8_4_def] >> simp[fagt_10_5_u1_C_def]
QED

(* aux for 10.7: b is an M-morphism B -> G *)
Theorem fagt_10_7_aux_bM:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj ==>
    is_M_attr_mor SIG Sd (bc_boundary G H f) G (bc_b G H f)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `SND (bc_boundary G H f) = SND G /\ (FST (bc_boundary G H f)).VD = (FST G).VD /\
   (FST (bc_boundary G H f)).sourceG = (FST G).sourceG /\
   (FST (bc_boundary G H f)).targetG = (FST G).targetG /\
   (FST (bc_boundary G H f)).sourceNA = (FST G).sourceNA /\
   (FST (bc_boundary G H f)).targetNA = (FST G).targetNA /\
   (FST (bc_boundary G H f)).sourceEA = (FST G).sourceEA /\
   (FST (bc_boundary G H f)).targetEA = (FST G).targetEA` by simp[fagt_10_5_u1_B_def] >>
  `is_attr_graph SIG Sd (FST G) (SND G) /\
   is_attr_graph SIG Sd (FST (bc_boundary G H f)) (SND G)` by
    (fs[fagt_8_6_def] >> rfs[]) >>
  `wf_egraph (FST (bc_boundary G H f)) /\ is_alg SIG (SND G)` by fs[fagt_8_4_def] >>
  qabbrev_tac `B = FST (bc_boundary G H f)` >>
  `bc_b G H f IN (AGraphs SIG Sd).hom (bc_boundary G H f) G` by
    (irule fagt_8_12_aux_homI >> asm_rewrite_tac[] >> simp[bc_b_def] >>
     rpt conj_tac
     >- (rpt strip_tac >>
         `x IN (FST G).VD` by
           (`(FST G).VD = BIGUNION (IMAGE (SND G).carrier Sd)` by fs[fagt_8_4_def] >>
            pop_assum SUBST1_TAC >> simp[IN_BIGUNION_IMAGE] >>
            qexists_tac `s` >> asm_rewrite_tac[]) >>
         simp[egmor_id_def])
     >- (qpat_x_assum `wf_egraph B` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
         rfs[] >> simp[fagt_8_1_egmor_def, egmor_id_def] >> fs[SUBSET_DEF])
     >> irule fagt_8_12_aux_idhom >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_8_10_def] >>
  fs[bc_b_def, egmor_id_def, INJ_DEF, BIJ_DEF, SURJ_DEF, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.7: g is a morphism B -> C *)
Theorem fagt_10_7_aux_ghom:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H ==>
    bc_g G H f IN (AGraphs SIG Sd).hom (bc_boundary G H f) (bc_context G H f) /\
    FST (bc_g G H f) =
      <| fVG := (\v. if v IN (FST (bc_boundary G H f)).VG then (FST f).fVG v else ARB);
         fVD := (FST f).fVD;
         fEG := (\v. if v IN (FST (bc_boundary G H f)).EG then (FST f).fEG v else ARB);
         fENA := (\v. if v IN (FST (bc_boundary G H f)).ENA then (FST f).fENA v else ARB);
         fEEA := (\v. if v IN (FST (bc_boundary G H f)).EEA then (FST f).fEEA v else ARB) |> /\
    SND (bc_g G H f) = SND f
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Cobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule fagt_8_12_aux_homarb >> strip_tac >>
  `SND (bc_g G H f) = SND f /\
   (\v. if v IN (FST G).VD then (FST f).fVD v else ARB) = (FST f).fVD` by
    (simp[bc_g_def, FUN_EQ_THM] >> rw[]) >>
  `FST (bc_g G H f) =
      <| fVG := (\v. if v IN (FST (bc_boundary G H f)).VG then (FST f).fVG v else ARB);
         fVD := (FST f).fVD;
         fEG := (\v. if v IN (FST (bc_boundary G H f)).EG then (FST f).fEG v else ARB);
         fENA := (\v. if v IN (FST (bc_boundary G H f)).ENA then (FST f).fENA v else ARB);
         fEEA := (\v. if v IN (FST (bc_boundary G H f)).EEA then (FST f).fEEA v else ARB) |>` by
    asm_simp_tac (srw_ss()) [bc_g_def] >>
  asm_rewrite_tac[] >>
  irule fagt_8_12_aux_homI >> asm_rewrite_tac[] >>
  `is_attr_gmor SIG Sd (FST G) (SND G) (FST H) (SND H) (FST f) (SND f)` by fs[fagt_8_6_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  `SND (bc_boundary G H f) = SND G /\ (FST (bc_boundary G H f)).VD = (FST G).VD /\
   (FST (bc_boundary G H f)).sourceG = (FST G).sourceG /\
   (FST (bc_boundary G H f)).targetG = (FST G).targetG /\
   (FST (bc_boundary G H f)).sourceNA = (FST G).sourceNA /\
   (FST (bc_boundary G H f)).targetNA = (FST G).targetNA /\
   (FST (bc_boundary G H f)).sourceEA = (FST G).sourceEA /\
   (FST (bc_boundary G H f)).targetEA = (FST G).targetEA` by simp[fagt_10_5_u1_B_def] >>
  `wf_egraph (FST (bc_boundary G H f))` by fs[fagt_8_6_def, fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qabbrev_tac `B = FST (bc_boundary G H f)` >>
  `SND (bc_context G H f) = SND H` by simp[fagt_10_5_u1_C_def] >>
  `is_attr_graph SIG Sd (FST (bc_boundary G H f)) (SND (bc_boundary G H f)) /\
   is_attr_graph SIG Sd (FST (bc_context G H f)) (SND (bc_context G H f))` by
    (fs[fagt_8_6_def] >> rfs[]) >>
  asm_rewrite_tac[] >> rfs[] >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  simp[fagt_8_1_egmor_def, fagt_10_5_u1_C_def] >>
  fs[SUBSET_DEF] >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 10.7: the square of 10.5-u1 is the componentwise construction of Fact 8.12 *)
Theorem fagt_10_7_aux_apo:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H ==>
    apo (bc_boundary G H f) G (bc_context G H f) (bc_b G H f) (bc_g G H f)
        H (bc_c G H f) f
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Cobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_ghom >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule fagt_8_12_aux_homarb >> strip_tac >>
  `is_attr_gmor SIG Sd (FST G) (SND G) (FST H) (SND H) (FST f) (SND f)` by fs[fagt_8_6_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  `wf_egraph (FST (bc_context G H f))` by fs[fagt_8_6_def, fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `SND (bc_boundary G H f) = SND G /\ (FST (bc_boundary G H f)).VD = (FST G).VD /\
   SND (bc_context G H f) = SND H /\ (FST (bc_context G H f)).VD = (FST H).VD /\
   (FST (bc_context G H f)).sourceG = (FST H).sourceG /\
   (FST (bc_context G H f)).targetG = (FST H).targetG /\
   (FST (bc_context G H f)).sourceNA = (FST H).sourceNA /\
   (FST (bc_context G H f)).targetNA = (FST H).targetNA /\
   (FST (bc_context G H f)).sourceEA = (FST H).sourceEA /\
   (FST (bc_context G H f)).targetEA = (FST H).targetEA` by
    simp[fagt_10_5_u1_B_def, fagt_10_5_u1_C_def] >>
  `(!y. y IN (FST G).VD ==> set_inv (FST G).VD (FST G).VD (\v. if v IN (FST G).VD then v else ARB) y = y) /\
   (!s y. y IN (SND G).carrier s ==>
          alg_inv (SND G) (SND G) (\s x. if x IN (SND G).carrier s then x else ARB) s y = y)` by
    (rw[set_inv_def, alg_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  rewrite_tac[apo_def] >> rpt conj_tac
  >- (irule fagt_10_7_aux_spo2 >> asm_rewrite_tac[] >>
      simp[bc_b_def, bc_c_def, egmor_id_def, fagt_10_5_u1_C_def] >>
      rpt strip_tac >> qpat_x_assum `bc_vstar _ _ _ SUBSET _` mp_tac >>
      simp[SUBSET_DEF, bc_vstar_def] >> metis_tac[])
  >- (irule fagt_10_7_aux_spo2 >> asm_rewrite_tac[] >>
      simp[bc_b_def, bc_c_def, egmor_id_def, fagt_10_5_u1_C_def] >>
      rpt strip_tac >> qpat_x_assum `bc_estar _ _ _ SUBSET _` mp_tac >>
      simp[SUBSET_DEF, bc_estar_def] >> metis_tac[])
  >- (irule fagt_10_7_aux_spo2 >> asm_rewrite_tac[] >>
      simp[bc_b_def, bc_c_def, egmor_id_def, fagt_10_5_u1_C_def] >>
      rpt strip_tac >> qpat_x_assum `bc_nstar _ _ SUBSET _` mp_tac >>
      simp[SUBSET_DEF, bc_nstar_def] >> metis_tac[])
  >- (irule fagt_10_7_aux_spo2 >> asm_rewrite_tac[] >>
      simp[bc_b_def, bc_c_def, egmor_id_def, fagt_10_5_u1_C_def] >>
      rpt strip_tac >> qpat_x_assum `bc_astar _ _ SUBSET _` mp_tac >>
      simp[SUBSET_DEF, bc_astar_def] >> metis_tac[])
  >- asm_rewrite_tac[]
  >- simp[bc_c_def, egmor_id_def]
  >- (simp[bc_b_def, egmor_id_def, FUN_EQ_THM] >> rw[])
  >- asm_rewrite_tac[]
  >- simp[bc_c_def]
  >- (simp[bc_b_def, FUN_EQ_THM] >> rw[] >> rfs[])
  >> simp[bc_b_def, bc_c_def, egmor_id_def] >> rpt strip_tac >> rfs[] >> res_tac >> fs[]
QED

(* aux for 10.7: part 1, well defined: the diagram of 10.5-u1 is a boundary-context diagram *)
Theorem fagt_10_7_aux_wd1:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H ==>
    is_bc_diagram SIG Sd G H f (bc_boundary G H f) (bc_context G H f)
      (bc_b G H f) (bc_g G H f) (bc_c G H f)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Cobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_bM >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_ghom >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_apo >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`bc_boundary G H f`,`G`,`bc_context G H f`,`bc_b G H f`,
               `bc_g G H f`,`H`,`bc_c G H f`,`f`] mp_tac fagt_8_12_aux_fhom >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`bc_boundary G H f`,`G`,`bc_context G H f`,`bc_b G H f`,
               `bc_g G H f`,`H`,`bc_c G H f`,`f`] mp_tac fagt_8_12_aux_po >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[fagt_10_5_def] >>
  conj_tac >- fs[fagt_8_10_def] >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  asm_rewrite_tac[]
QED

(* aux for 10.7: composites in AGraphs are morphisms *)
Theorem fagt_10_7_aux_comphom:
  !(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B C f g.
    A IN (AGraphs SIG Sd).obj /\ B IN (AGraphs SIG Sd).obj /\ C IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom A B /\ g IN (AGraphs SIG Sd).hom B C ==>
    (AGraphs SIG Sd).comp A B C g f IN (AGraphs SIG Sd).hom A C
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`] mp_tac fagt_8_12_aux_cat >>
  rewrite_tac[fagt_2_10_def] >> strip_tac >> first_x_assum irule >> asm_rewrite_tac[]
QED

(* aux for 10.7: part 2, well defined: the typed diagram of 10.5-u1 is a boundary-context diagram *)
Theorem fagt_10_7_aux_wd2:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tG
    (H : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tH
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)).
    is_typed_attr_gmor SIG Sd zc TG G tG H tH f ==>
    is_bc_diagram_typed SIG Sd zc TG G tG H tH f (bc_boundary G H f) (bc_context G H f)
      (bc_b G H f) (bc_g G H f) (bc_c G H f)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def, fagt_8_7_def]) >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_wd1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_apo >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `is_bc_diagram _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_10_5_def]) >>
  qabbrev_tac `B = bc_boundary G H f` >> qabbrev_tac `Cx = bc_context G H f` >>
  qabbrev_tac `b = bc_b G H f` >> qabbrev_tac `g = bc_g G H f` >>
  qabbrev_tac `c = bc_c G H f` >>
  `(TG, final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
  `(AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b IN (AGraphs SIG Sd).hom B (TG, final_alg_on zc SIG) /\
   (AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c IN (AGraphs SIG Sd).hom Cx (TG, final_alg_on zc SIG)` by
    (conj_tac >> irule fagt_10_7_aux_comphom >> asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp B Cx (TG, final_alg_on zc SIG) ((AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c) g =
   (AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b` by
    (`(AGraphs SIG Sd).comp B Cx (TG, final_alg_on zc SIG) ((AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c) g =
      (AGraphs SIG Sd).comp B H (TG, final_alg_on zc SIG) tH ((AGraphs SIG Sd).comp B Cx H c g)` by
       (irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]) >>
     `(AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) ((AGraphs SIG Sd).comp G H (TG, final_alg_on zc SIG) tH f) b =
      (AGraphs SIG Sd).comp B H (TG, final_alg_on zc SIG) tH ((AGraphs SIG Sd).comp B G H f b)` by
       (irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]) >>
     qpat_x_assum `_.comp B G H f b = _` (assume_tac o SYM) >>
     qpat_x_assum `_.comp G H (TG, final_alg_on zc SIG) tH f = tG` (assume_tac) >> fs[]) >>
  asm_simp_tac bool_ss [fagt_10_5_typed_def, LET_THM] >>
  `is_typed_attr_gmor SIG Sd zc TG B ((AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b) G tG b /\
   is_typed_attr_gmor SIG Sd zc TG Cx ((AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c) H tH c /\
   is_typed_attr_gmor SIG Sd zc TG B ((AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b) Cx
     ((AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c) g` by
    asm_rewrite_tac[fagt_8_7_mor_def, fagt_8_7_def] >>
  asm_rewrite_tac[fagt_8_10_typed_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`B`,`(AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b`,`G`,`tG`,`Cx`,
               `(AGraphs SIG Sd).comp Cx H (TG, final_alg_on zc SIG) tH c`,`b`,`g`,`H`,`c`,`f`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- asm_rewrite_tac[fagt_8_10_typed_def] >>
  disch_then (mp_tac o CONJUNCT2) >> disch_then irule >> asm_rewrite_tac[]
QED

(* aux for 10.7: in a pushout of sets along an injection, identified elements come from A *)
Theorem fagt_10_7_aux_ident:
  !A B C (f : 'a -> 'a) g D f' g' b1 b2.
    spo A B C f g D f' g' /\ f IN Sets.hom A B /\ g IN Sets.hom A C /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) /\
    b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g' b1 = g' b2 ==>
    ?a. b1 = f a /\ a IN A
Proof
  rpt strip_tac >>
  `?a. a IN A /\ f a = b1` suffices_by metis_tac[] >>
  `po_props A B C f g D f' g'` by (irule spo_props >> asm_rewrite_tac[]) >>
  `(!a. a IN A ==> f a IN B) /\ (!a. a IN A ==> g a IN C)` by fs[Sets_def] >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  pop_assum (strip_assume_tac o REWRITE_RULE [po_props_def]) >> rpt strip_tac >>
  qpat_x_assum `_ ==> ?h. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  CCONTR_TAC >>
  `b1 NOTIN IMAGE f A` by (rewrite_tac[IN_IMAGE] >> metis_tac[]) >>
  `h (g' b1) = INL b1` by (first_x_assum irule >> asm_rewrite_tac[]) >>
  Cases_on `b2 IN IMAGE f A`
  >- (pop_assum (qx_choose_then `a` strip_assume_tac o REWRITE_RULE [IN_IMAGE]) >>
      `g a IN C /\ f a IN B` by metis_tac[] >>
      `f' (g a) = g' (f a)` by (irule spo_comm >> metis_tac[]) >>
      `h (f' (g a)) = INR (g a)` by (first_x_assum irule >> asm_rewrite_tac[]) >>
      qpat_x_assum `h (g' b1) = _` mp_tac >>
      qpat_x_assum `h (f' (g a)) = _` mp_tac >>
      rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >>
      disch_then SUBST1_TAC >> simp_tac (srw_ss()) []) >>
  `h (g' b2) = INL b2` by (first_x_assum irule >> asm_rewrite_tac[]) >>
  qpat_x_assum `h (g' b1) = _` mp_tac >> asm_rewrite_tac[sumTheory.INR_INL_11] >>
  metis_tac[]
QED

(* aux for 10.7: in a pushout along an injection, dangling points come from A *)
Theorem fagt_10_7_aux_dang:
  !Av Bv Cv (fv : 'v -> 'v) gv Dv fv' gv' Ae Be Ce (fe : 'e -> 'e) ge De fe' ge' sE sH a a'.
    spo Av Bv Cv fv gv Dv fv' gv' /\ spo Ae Be Ce fe ge De fe' ge' /\
    (!a1 a2. a1 IN Av /\ a2 IN Av /\ fv a1 = fv a2 ==> a1 = a2) /\
    (!e. e IN Ce ==> sH (fe' e) = fv' (sE e)) /\ (!e. e IN Ce ==> sE e IN Cv) /\
    a IN Bv /\ a' IN De /\ a' NOTIN IMAGE ge' Be /\ gv' a = sH a' ==>
    ?d. a = fv d /\ d IN Av
Proof
  rpt strip_tac >>
  `?c. c IN Ce /\ fe' c = a'` by
    (qpat_x_assum `spo Ae _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
     fs[] >> metis_tac[]) >>
  `gv' a = fv' (sE c) /\ sE c IN Cv` by metis_tac[] >>
  `?!d. d IN Av /\ fv d = a /\ gv d = sE c` by
    (irule spo_props_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  metis_tac[]
QED

(* aux for 10.7: the image of an M-morphism into G, as a subgraph of G *)
Definition bc_img_def:
  bc_img (D : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    <| VG := IMAGE (FST m).fVG (FST D).VG; EG := IMAGE (FST m).fEG (FST D).EG;
       VD := (FST G).VD;
       ENA := IMAGE (FST m).fENA (FST D).ENA; EEA := IMAGE (FST m).fEEA (FST D).EEA;
       sourceG := (FST G).sourceG; targetG := (FST G).targetG;
       sourceNA := (FST G).sourceNA; targetNA := (FST G).targetNA;
       sourceEA := (FST G).sourceEA; targetEA := (FST G).targetEA |>
End

(* aux for 10.7: the boundary of any pushout over f along M is a candidate *)
Theorem fagt_10_7_aux_cand:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    H f D E m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f) /\
    is_M_attr_mor SIG Sd D G m ==>
    bc_cand G H f (bc_img D G m)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_13_13_aux_spo >> strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  `is_egmor (FST D) (FST G) (FST m) /\ is_egmor (FST D) (FST E) (FST v) /\
   is_egmor (FST E) (FST H) (FST n) /\ is_egmor (FST G) (FST H) (FST f) /\
   wf_egraph (FST D) /\ wf_egraph (FST E) /\ wf_egraph (FST G)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  `(FST m).fVG IN Sets.hom (FST D).VG (FST G).VG /\
   (FST v).fVG IN Sets.hom (FST D).VG (FST E).VG /\
   (FST m).fEG IN Sets.hom (FST D).EG (FST G).EG /\
   (FST v).fEG IN Sets.hom (FST D).EG (FST E).EG /\
   (FST m).fENA IN Sets.hom (FST D).ENA (FST G).ENA /\
   (FST v).fENA IN Sets.hom (FST D).ENA (FST E).ENA /\
   (FST m).fEEA IN Sets.hom (FST D).EEA (FST G).EEA /\
   (FST v).fEEA IN Sets.hom (FST D).EEA (FST E).EEA` by asm_simp_tac (srw_ss()) [Sets_def] >>
  simp[bc_cand_def, bc_img_def, SUBSET_DEF] >> rpt conj_tac
  >- metis_tac[] >- metis_tac[] >- metis_tac[] >- metis_tac[]
  >- metis_tac[] >- metis_tac[] >- metis_tac[]
  >- (simp[bc_vstar_def] >> rpt strip_tac
      >- (qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,`(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,
                       `(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,`(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,
                       `(FST E).sourceG`,`(FST H).sourceG`,`x`,`a'`] mp_tac fagt_10_7_aux_dang >>
          impl_tac >- (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >> simp[])
      >- (qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,`(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,
                       `(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,`(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,
                       `(FST E).targetG`,`(FST H).targetG`,`x`,`a'`] mp_tac fagt_10_7_aux_dang >>
          impl_tac >- (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >> simp[])
      >- (qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,`(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,
                       `(FST D).ENA`,`(FST G).ENA`,`(FST E).ENA`,`(FST m).fENA`,`(FST v).fENA`,`(FST H).ENA`,`(FST n).fENA`,`(FST f).fENA`,
                       `(FST E).sourceNA`,`(FST H).sourceNA`,`x`,`a'`] mp_tac fagt_10_7_aux_dang >>
          impl_tac >- (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >> simp[])
      >> (qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,`(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,`x`,`a'`] mp_tac fagt_10_7_aux_ident >>
          impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]))
  >- (simp[bc_estar_def] >> rpt strip_tac
      >- (qspecl_then [`(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,`(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,
                       `(FST D).EEA`,`(FST G).EEA`,`(FST E).EEA`,`(FST m).fEEA`,`(FST v).fEEA`,`(FST H).EEA`,`(FST n).fEEA`,`(FST f).fEEA`,
                       `(FST E).sourceEA`,`(FST H).sourceEA`,`x`,`a'`] mp_tac fagt_10_7_aux_dang >>
          impl_tac >- (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >> simp[])
      >> (qspecl_then [`(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,`(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,`x`,`a'`] mp_tac fagt_10_7_aux_ident >>
          impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]))
  >- (simp[bc_nstar_def] >> rpt strip_tac >>
      (qspecl_then [`(FST D).ENA`,`(FST G).ENA`,`(FST E).ENA`,`(FST m).fENA`,`(FST v).fENA`,`(FST H).ENA`,`(FST n).fENA`,`(FST f).fENA`,`x`,`a'`] mp_tac fagt_10_7_aux_ident >>
          impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]))
  >> simp[bc_astar_def] >> rpt strip_tac >>
  (qspecl_then [`(FST D).EEA`,`(FST G).EEA`,`(FST E).EEA`,`(FST m).fEEA`,`(FST v).fEEA`,`(FST H).EEA`,`(FST n).fEEA`,`(FST f).fEEA`,`x`,`a'`] mp_tac fagt_10_7_aux_ident >>
          impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[])
QED

(* aux for 10.7: the boundary of 10.5-u1 lies in the image of every M-boundary over f *)
Theorem fagt_10_7_aux_least:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    H f D E m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f) /\
    is_M_attr_mor SIG Sd D G m ==>
    (FST (bc_boundary G H f)).VG SUBSET IMAGE (FST m).fVG (FST D).VG /\
    (FST (bc_boundary G H f)).EG SUBSET IMAGE (FST m).fEG (FST D).EG /\
    (FST (bc_boundary G H f)).ENA SUBSET IMAGE (FST m).fENA (FST D).ENA /\
    (FST (bc_boundary G H f)).EEA SUBSET IMAGE (FST m).fEEA (FST D).EEA
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_7_aux_cand >> strip_tac >>
  pop_assum mp_tac >> simp[fagt_10_5_u1_B_def, SUBSET_DEF, bc_img_def] >>
  rpt strip_tac >> res_tac >> fs[bc_img_def] >> metis_tac[]
QED

(* aux for 10.7: M is closed under pushouts in AGraphs *)
Theorem fagt_10_7_aux_nM:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    H f D E m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f) /\
    is_M_attr_mor SIG Sd D G m ==>
    is_M_attr_mor SIG Sd E H n
Proof
  rpt gen_tac >> strip_tac >>
  `v IN (AGraphs SIG Sd).hom D E` by fs[fagt_2_16_def] >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`E`,`m`,`v`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`E`,`m`,`v`,`P`,`p1`,`p2`] mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`E`,`m`,`v`,`P`,`p1`,`p2`,`H`,`n`,`f`] mp_tac
    (cj 4 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `is_M_attr_mor SIG Sd P H i` by
    (qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
     irule fagt_4_11_c8_aux_inv_M >> asm_rewrite_tac[] >> qexists_tac `j` >> asm_rewrite_tac[]) >>
  qpat_x_assum `_ = n` (SUBST1_TAC o SYM) >>
  irule (cj 3 fagt_8_11_c1) >> asm_rewrite_tac[]
QED

(* aux for 10.7: one sort of the comparison square (B,D,C,E) is a pushout of sets *)
Theorem fagt_10_7_aux_lspo:
  !Ds Gs Es (m : 'a -> 'a) v Hs n f Bs Cs bs cs g.
    spo Ds Gs Es m v Hs n f /\
    (!d. d IN Ds ==> m d IN Gs) /\ (!d. d IN Ds ==> v d IN Es) /\
    (!d. d NOTIN Ds ==> v d = ARB) /\
    (!d1 d2. d1 IN Ds /\ d2 IN Ds /\ m d1 = m d2 ==> d1 = d2) /\
    Bs SUBSET Gs /\
    (!x y. x IN Gs /\ y IN Gs /\ x <> y /\ f x = f y ==> x IN Bs) /\
    Cs = (Hs DIFF IMAGE f Gs) UNION IMAGE f Bs /\
    (!x. x IN Bs ==> bs x IN Ds /\ m (bs x) = x) /\
    (!c. c IN Cs ==> cs c IN Es /\ n (cs c) = c) /\ (!c. c NOTIN Cs ==> cs c = ARB) /\
    (!x. x IN Bs ==> g x = f x) ==>
    spo Bs Ds Cs bs g Es cs v
Proof
  rpt gen_tac >> strip_tac >>
  `!e1 e2. e1 IN Es /\ e2 IN Es /\ n e1 = n e2 ==> e1 = e2` by
    (rpt strip_tac >> irule spo_inj_f' >> metis_tac[]) >>
  `!d. d IN Ds ==> n (v d) = f (m d)` by
    (rpt strip_tac >> irule spo_comm >> metis_tac[]) >>
  `!x e. x IN Gs /\ e IN Es /\ f x = n e ==> ?d. d IN Ds /\ m d = x /\ v d = e` by
    (rpt strip_tac >>
     `?!d. d IN Ds /\ m d = x /\ v d = e` by
       (irule spo_props_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
     pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
     metis_tac[]) >>
  `(!e. e IN Es ==> n e IN Hs) /\ (!x. x IN Gs ==> f x IN Hs)` by
    (qpat_x_assum `spo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac >>
  `!x. x IN Cs <=> x IN Hs /\ (!y. y IN Gs ==> x <> f y) \/ ?y. y IN Bs /\ x = f y` by
    (asm_rewrite_tac[] >> simp[] >> metis_tac[]) >>
  qpat_x_assum `Cs = _` kall_tac >>
  `!x. x IN Bs ==> x IN Gs` by fs[SUBSET_DEF] >>
  qpat_x_assum `Bs SUBSET Gs` kall_tac >>
  `!d. d IN Ds /\ m d IN Bs ==> bs (m d) = d` by metis_tac[] >>
  `!x. x IN Bs ==> f x IN Cs` by metis_tac[] >>
  `!d c. d IN Ds /\ c IN Cs /\ n (v d) = c ==> m d IN Bs` by
    (rpt strip_tac >> `f (m d) = c /\ m d IN Gs` by metis_tac[] >>
     `?y. y IN Bs /\ c = f y` by metis_tac[] >>
     Cases_on `m d = y` >- metis_tac[] >>
     qpat_x_assum `!x y. x IN Gs /\ y IN Gs /\ x <> y /\ _ ==> _` irule >>
     asm_rewrite_tac[] >> qexists_tac `y` >> metis_tac[]) >>
  `!a. a IN Bs ==> v (bs a) = cs (g a)` by
    (rpt strip_tac >>
     `bs a IN Ds /\ m (bs a) = a /\ f a IN Cs /\ g a = f a` by metis_tac[] >>
     `v (bs a) IN Es /\ cs (f a) IN Es /\ n (cs (f a)) = f a /\
      n (v (bs a)) = f (m (bs a))` by metis_tac[] >>
     qpat_assum `!e1 e2. e1 IN Es /\ e2 IN Es /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
  `!a. a IN Bs ==> g a IN Cs` by
    (rpt strip_tac >> `g a = f a /\ f a IN Cs` by metis_tac[] >> metis_tac[]) >>
  `!a1 a2. a1 IN Bs /\ a2 IN Bs /\ bs a1 = bs a2 ==> a1 = a2` by metis_tac[] >>
  `!c1 c2. c1 IN Cs /\ c2 IN Cs /\ cs c1 = cs c2 ==> c1 = c2` by metis_tac[] >>
  `!b c. b IN Ds /\ c IN Cs /\ v b = cs c ==> ?!a. a IN Bs /\ bs a = b /\ g a = c` by
    (rpt strip_tac >>
     `n (v b) = c` by metis_tac[] >>
     `m b IN Bs` by metis_tac[] >>
     `bs (m b) = b /\ g (m b) = f (m b) /\ f (m b) = c` by metis_tac[] >>
     CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
     >- (qexists_tac `m b` >> asm_rewrite_tac[]) >>
     rpt strip_tac >>
     qpat_x_assum `!a1 a2. a1 IN Bs /\ a2 IN Bs /\ _ ==> _` irule >> asm_rewrite_tac[]) >>
  `!z. z IN Es ==> (?b. b IN Ds /\ v b = z) \/ (?c. c IN Cs /\ cs c = z)` by
    (rpt strip_tac >> `n z IN Hs` by metis_tac[] >>
     Cases_on `n z IN Cs`
     >- (disj2_tac >> qexists_tac `n z` >> asm_rewrite_tac[] >>
         qpat_x_assum `!e1 e2. e1 IN Es /\ e2 IN Es /\ _ ==> _` irule >> metis_tac[]) >>
     disj1_tac >> `?y. y IN Gs /\ n z = f y` by metis_tac[] >> metis_tac[]) >>
  `!b1 b2. b1 IN Ds /\ b2 IN Ds /\ b1 <> b2 /\ v b1 = v b2 ==>
           (?a. a IN Bs /\ bs a = b1) /\ (?a. a IN Bs /\ bs a = b2)` by
    (rpt gen_tac >> strip_tac >>
     `m b1 IN Gs /\ m b2 IN Gs /\ f (m b1) = f (m b2)` by metis_tac[] >>
     `m b1 <> m b2` by metis_tac[] >>
     `m b1 IN Bs /\ m b2 IN Bs` by metis_tac[] >> metis_tac[]) >>
  `(!c. c IN Cs ==> cs c IN Es) /\ (!a. a IN Bs ==> bs a IN Ds)` by metis_tac[] >>
  irule fagt_2_25_c2_aux_spo >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 10.7: a chosen preimage under an injection *)
Theorem fagt_10_7_aux_pre:
  !(m : 'a -> 'a) Ds Gs Bs.
    INJ m Ds Gs /\ Bs SUBSET IMAGE m Ds ==>
    (!x. x IN Bs ==> (@d. d IN Ds /\ m d = x) IN Ds /\ m (@d. d IN Ds /\ m d = x) = x) /\
    (!d. d IN Ds ==> (@d'. d' IN Ds /\ m d' = m d) = d)
Proof
  rpt gen_tac >> strip_tac >> fs[INJ_DEF, SUBSET_DEF] >> conj_tac >> rpt gen_tac >>
  strip_tac >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for 10.7: preimages commute with a source or target map *)
Theorem fagt_10_7_aux_presrc:
  !(Dv : 'v set) (mv : 'v -> 'v) pv (Be : 'e set) De (me : 'e -> 'e) pe sD sG.
    (!d. d IN Dv ==> pv (mv d) = d) /\ (!x. x IN Be ==> pe x IN De /\ me (pe x) = x) /\
    (!d. d IN De ==> sD d IN Dv) /\ (!d. d IN De ==> mv (sD d) = sG (me d)) ==>
    !e. e IN Be ==> pv (sG e) = sD (pe e)
Proof
  rpt strip_tac >>
  `pe e IN De /\ me (pe e) = e` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `sD (pe e) IN Dv /\ mv (sD (pe e)) = sG e` by
    (conj_tac >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `me (pe e) = e` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [SYM th]))) >>
     first_x_assum irule >> first_assum ACCEPT_TAC) >>
  pop_assum (SUBST1_TAC o SYM) >> first_x_assum irule >> first_assum ACCEPT_TAC
QED

(* aux for 10.7: a map between two pushouts of sets over the same span is a bijection *)
Theorem fagt_10_7_aux_spobij:
  !A B C (f : 'a -> 'a) g D f' g' D2 f2 g2 u.
    spo A B C f g D f' g' /\ spo A B C f g D2 f2 g2 /\
    (!b. b IN B ==> u (g' b) = g2 b) /\ (!c. c IN C ==> u (f' c) = f2 c) ==>
    BIJ u D D2
Proof
  rpt strip_tac >>
  `!w. po_ok B C w ==> u (po_val f' g' w) = po_val f2 g2 w` by
    (Cases >> simp[po_ok_def, po_val_def]) >>
  simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  `!z. z IN D ==> u z IN D2` by
    (rpt strip_tac >> `?w. po_ok B C w /\ po_val f' g' w = z` by metis_tac[spo_aux_2] >>
     metis_tac[spo_aux_3]) >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt strip_tac >>
      `?w1. po_ok B C w1 /\ po_val f' g' w1 = x` by metis_tac[spo_aux_2] >>
      `?w2. po_ok B C w2 /\ po_val f' g' w2 = y` by metis_tac[spo_aux_2] >>
      `po_val f2 g2 w1 = po_val f2 g2 w2` by metis_tac[] >>
      `EQC (po_rel A f g) w1 w2` by
        (qpat_x_assum `spo _ _ _ _ _ D2 _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
         metis_tac[]) >>
      qpat_x_assum `spo _ _ _ _ _ D _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
      metis_tac[]) >>
  rpt strip_tac >>
  `?w. po_ok B C w /\ po_val f2 g2 w = x` by metis_tac[spo_aux_2] >>
  qexists_tac `po_val f' g' w` >> metis_tac[spo_aux_3]
QED

(* aux for 10.7: the preimage morphism of a subobject S0 of G along an M-morphism m : D -> G *)
Definition bc_pre_def:
  bc_pre (S0 : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (D : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (<| fVG := (\x. if x IN (FST S0).VG
                    then (@d. d IN (FST D).VG /\ (FST m).fVG d = x) else ARB);
        fVD := set_inv (FST D).VD (FST G).VD (FST m).fVD;
        fEG := (\x. if x IN (FST S0).EG
                    then (@d. d IN (FST D).EG /\ (FST m).fEG d = x) else ARB);
        fENA := (\x. if x IN (FST S0).ENA
                     then (@d. d IN (FST D).ENA /\ (FST m).fENA d = x) else ARB);
        fEEA := (\x. if x IN (FST S0).EEA
                     then (@d. d IN (FST D).EEA /\ (FST m).fEEA d = x) else ARB) |>,
     alg_inv (SND D) (SND G) (SND m))
End

(* aux for 10.7: a subobject of G inside the image of m : D -> G in M factors through m, in M *)
Theorem fagt_10_7_aux_sub:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    S0 D m inc.
    S0 IN (AGraphs SIG Sd).obj /\ is_M_attr_mor SIG Sd D G m /\
    is_M_attr_mor SIG Sd S0 G inc /\
    inc = (egmor_id (FST S0), (\s x. if x IN (SND G).carrier s then x else ARB)) /\
    SND S0 = SND G /\ (FST S0).VD = (FST G).VD /\
    (FST S0).sourceG = (FST G).sourceG /\ (FST S0).targetG = (FST G).targetG /\
    (FST S0).sourceNA = (FST G).sourceNA /\ (FST S0).targetNA = (FST G).targetNA /\
    (FST S0).sourceEA = (FST G).sourceEA /\ (FST S0).targetEA = (FST G).targetEA /\
    (FST S0).VG SUBSET IMAGE (FST m).fVG (FST D).VG /\
    (FST S0).EG SUBSET IMAGE (FST m).fEG (FST D).EG /\
    (FST S0).ENA SUBSET IMAGE (FST m).fENA (FST D).ENA /\
    (FST S0).EEA SUBSET IMAGE (FST m).fEEA (FST D).EEA ==>
    bc_pre S0 D G m IN (AGraphs SIG Sd).hom S0 D /\
    (AGraphs SIG Sd).comp S0 D G m (bc_pre S0 D G m) = inc /\
    is_M_attr_mor SIG Sd S0 D (bc_pre S0 D G m)
Proof
  rpt gen_tac >> strip_tac >>
  BasicProvers.VAR_EQ_TAC >>
  qabbrev_tac `inc = (egmor_id (FST S0), (\s x. if x IN (SND G).carrier s then x else ARB))` >>
  `m IN (AGraphs SIG Sd).hom D G` by fs[fagt_8_10_def] >>
  `G IN (AGraphs SIG Sd).obj /\ D IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`m`] mp_tac fagt_8_12_aux_vd >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `is_M_attr_mor _ _ D G m` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  rpt (qpat_x_assum `INJ _ _ _` (fn th => first_x_assum (fn sb =>
         strip_assume_tac (MATCH_MP fagt_10_7_aux_pre (CONJ th sb))))) >>
  `is_attr_gmor SIG Sd (FST D) (SND D) (FST G) (SND G) (FST m) (SND m)` by fs[fagt_8_6_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_4_mor_def]) >>
  qspecl_then [`SIG`,`SND D`,`SND G`,`SND m`] mp_tac fagt_8_11_c4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`(FST m).fVD`,`(FST D).VD`,`(FST G).VD`] mp_tac fagt_8_12_aux_setinv >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `bc_pre S0 D G m IN (AGraphs SIG Sd).hom (S0) D` suffices_by
    (strip_tac >> asm_rewrite_tac[] >>
     `(AGraphs SIG Sd).comp (S0) D G m (bc_pre S0 D G m) = inc` by
       (drule fagt_8_12_aux_homarb >> strip_tac >>
        qspecl_then [`SIG`,`Sd`,`S0`,`D`,`G`,`m`,`bc_pre S0 D G m`,
                     `inc`] mp_tac fagt_8_12_aux_comp >>
        impl_tac >- simp[egmor_id_def, Abbr `inc`] >>
        disch_then SUBST1_TAC >>
        simp[bc_pre_def, egmor_id_def, Abbr `inc`]) >>
     asm_rewrite_tac[] >> irule fagt_4_11_c8_aux_decomp >>
     asm_rewrite_tac[] >> qexistsl_tac [`G`,`m`] >> asm_rewrite_tac[]) >>
  irule fagt_8_12_aux_homI >>
  `is_attr_graph SIG Sd (FST (S0)) (SND G)` by (fs[fagt_8_6_def] >> rfs[]) >>
  `wf_egraph (FST (S0))` by fs[fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  `wf_egraph (FST D)` by fs[fagt_8_4_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  asm_rewrite_tac[] >> simp[bc_pre_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      `alg_inv (SND D) (SND G) (SND m) s x IN (SND D).carrier s` by
        (qpat_x_assum `is_hom SIG (SND G) (SND D) _`
           (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
         first_x_assum irule >> first_assum ACCEPT_TAC) >>
      `SND m s (alg_inv (SND D) (SND G) (SND m) s x) = x` by
        (first_x_assum irule >> first_assum ACCEPT_TAC) >>
      `(FST m).fVD (alg_inv (SND D) (SND G) (SND m) s x) = x` by
        (qpat_x_assum `!s x. s IN Sd /\ _ ==> (FST m).fVD x = _`
           (qspecl_then [`s`,`alg_inv (SND D) (SND G) (SND m) s x`] mp_tac) >>
         asm_rewrite_tac[]) >>
      `alg_inv (SND D) (SND G) (SND m) s x IN (FST D).VD` by
        (`(FST D).VD = BIGUNION (IMAGE (SND D).carrier Sd)` by fs[fagt_8_4_def] >>
         pop_assum SUBST1_TAC >> simp[IN_BIGUNION_IMAGE] >>
         qexists_tac `s` >> asm_rewrite_tac[]) >>
      qpat_x_assum `(FST m).fVD _ = x` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [SYM th]))) >>
      first_x_assum irule >> first_assum ACCEPT_TAC)
  >> rfs[] >> simp[fagt_8_1_egmor_def] >> rpt conj_tac
  >- simp[set_inv_def]
  >- (qspecl_then [`(FST D).VG`,`(FST m).fVG`,`\x. @d. d IN (FST D).VG /\ (FST m).fVG d = x`,
                   `(FST (S0)).EG`,`(FST D).EG`,`(FST m).fEG`,
                   `\x. @d. d IN (FST D).EG /\ (FST m).fEG d = x`,
                   `(FST D).sourceG`,`(FST G).sourceG`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
  >- (qspecl_then [`(FST D).VG`,`(FST m).fVG`,`\x. @d. d IN (FST D).VG /\ (FST m).fVG d = x`,
                   `(FST (S0)).EG`,`(FST D).EG`,`(FST m).fEG`,
                   `\x. @d. d IN (FST D).EG /\ (FST m).fEG d = x`,
                   `(FST D).targetG`,`(FST G).targetG`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
  >- (qspecl_then [`(FST D).VG`,`(FST m).fVG`,`\x. @d. d IN (FST D).VG /\ (FST m).fVG d = x`,
                   `(FST (S0)).ENA`,`(FST D).ENA`,`(FST m).fENA`,
                   `\x. @d. d IN (FST D).ENA /\ (FST m).fENA d = x`,
                   `(FST D).sourceNA`,`(FST G).sourceNA`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
  >- (qspecl_then [`(FST D).VD`,`(FST m).fVD`,`set_inv (FST D).VD (FST G).VD (FST m).fVD`,
                   `(FST (S0)).ENA`,`(FST D).ENA`,`(FST m).fENA`,
                   `\x. @d. d IN (FST D).ENA /\ (FST m).fENA d = x`,
                   `(FST D).targetNA`,`(FST G).targetNA`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
  >- (qspecl_then [`(FST D).EG`,`(FST m).fEG`,`\x. @d. d IN (FST D).EG /\ (FST m).fEG d = x`,
                   `(FST (S0)).EEA`,`(FST D).EEA`,`(FST m).fEEA`,
                   `\x. @d. d IN (FST D).EEA /\ (FST m).fEEA d = x`,
                   `(FST D).sourceEA`,`(FST G).sourceEA`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
  >- (qspecl_then [`(FST D).VD`,`(FST m).fVD`,`set_inv (FST D).VD (FST G).VD (FST m).fVD`,
                   `(FST (S0)).EEA`,`(FST D).EEA`,`(FST m).fEEA`,
                   `\x. @d. d IN (FST D).EEA /\ (FST m).fEEA d = x`,
                   `(FST D).targetEA`,`(FST G).targetEA`] mp_tac fagt_10_7_aux_presrc >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[] >> rfs[])
QED

(* aux for 10.7: one sort of the context lies in the image of n *)
Theorem fagt_10_7_aux_cimg:
  !Ds Gs Es (m : 'a -> 'a) v Hs n f Bs.
    spo Ds Gs Es m v Hs n f /\ Bs SUBSET IMAGE m Ds /\
    (!d. d IN Ds ==> m d IN Gs) /\ (!d. d IN Ds ==> v d IN Es) ==>
    (Hs DIFF IMAGE f Gs) UNION IMAGE f Bs SUBSET IMAGE n Es
Proof
  rpt strip_tac >>
  `!d. d IN Ds ==> n (v d) = f (m d)` by
    (rpt strip_tac >> irule spo_comm >> metis_tac[]) >>
  `!z. z IN Hs ==> (?b. b IN Gs /\ f b = z) \/ (?c. c IN Es /\ n c = z)` by
    (qpat_x_assum `spo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac >>
  fs[SUBSET_DEF] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 10.7: the comparison morphisms bs : B -> D and cs : C -> E *)
Theorem fagt_10_7_aux_cmp:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    H f D E m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f) /\
    is_M_attr_mor SIG Sd D G m ==>
    bc_pre (bc_boundary G H f) D G m IN (AGraphs SIG Sd).hom (bc_boundary G H f) D /\
    (AGraphs SIG Sd).comp (bc_boundary G H f) D G m (bc_pre (bc_boundary G H f) D G m) =
      bc_b G H f /\
    is_M_attr_mor SIG Sd (bc_boundary G H f) D (bc_pre (bc_boundary G H f) D G m) /\
    bc_pre (bc_context G H f) E H n IN (AGraphs SIG Sd).hom (bc_context G H f) E /\
    (AGraphs SIG Sd).comp (bc_context G H f) E H n (bc_pre (bc_context G H f) E H n) =
      bc_c G H f /\
    is_M_attr_mor SIG Sd (bc_context G H f) E (bc_pre (bc_context G H f) E H n)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_7_aux_least >> strip_tac >>
  drule_all fagt_10_7_aux_nM >> strip_tac >>
  drule_all fagt_13_13_aux_spo >> strip_tac >>
  `G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
   f IN (AGraphs SIG Sd).hom G H /\ m IN (AGraphs SIG Sd).hom D G /\
   v IN (AGraphs SIG Sd).hom D E` by fs[fagt_2_16_def] >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Cobj >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_bM >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_wd1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o REWRITE_RULE [fagt_10_5_def]) >>
  `is_egmor (FST D) (FST G) (FST m) /\ is_egmor (FST D) (FST E) (FST v)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  qspecl_then [`SIG`,`Sd`,`G`,`bc_boundary G H f`,`D`,`m`,`bc_b G H f`] mp_tac
    fagt_10_7_aux_sub >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[bc_b_def] >> simp[fagt_10_5_u1_B_def]) >>
  strip_tac >> asm_rewrite_tac[] >>
  qspecl_then [`SIG`,`Sd`,`H`,`bc_context G H f`,`E`,`n`,`bc_c G H f`] mp_tac
    fagt_10_7_aux_sub >>
  impl_tac >| [ALL_TAC, strip_tac >> asm_rewrite_tac[]] >>
  qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,`(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,`(FST (bc_boundary G H f)).VG`] mp_tac fagt_10_7_aux_cimg >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,`(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,`(FST (bc_boundary G H f)).EG`] mp_tac fagt_10_7_aux_cimg >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`(FST D).ENA`,`(FST G).ENA`,`(FST E).ENA`,`(FST m).fENA`,`(FST v).fENA`,`(FST H).ENA`,`(FST n).fENA`,`(FST f).fENA`,`(FST (bc_boundary G H f)).ENA`] mp_tac fagt_10_7_aux_cimg >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`(FST D).EEA`,`(FST G).EEA`,`(FST E).EEA`,`(FST m).fEEA`,`(FST v).fEEA`,`(FST H).EEA`,`(FST n).fEEA`,`(FST f).fEEA`,`(FST (bc_boundary G H f)).EEA`] mp_tac fagt_10_7_aux_cimg >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[] >> simp[bc_c_def] >> simp[fagt_10_5_u1_C_def] >> fs[]
QED

(* aux for 10.7: a map between two bijective images of one set is a bijection *)
Theorem fagt_10_7_aux_bij3:
  !(p : 'a -> 'a) c u A B C.
    BIJ p A B /\ BIJ c A C /\ (!x. x IN A ==> u (p x) = c x) ==> BIJ u B C
Proof
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 10.7: a composite equation in AGraphs, pointwise *)
Theorem fagt_10_7_aux_pt:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Q R a b k.
    k IN (AGraphs SIG Sd).hom P R /\ (AGraphs SIG Sd).comp P Q R a b = k ==>
    (!v. v IN (FST P).VG ==> (FST a).fVG ((FST b).fVG v) = (FST k).fVG v) /\
    (!v. v IN (FST P).VD ==> (FST a).fVD ((FST b).fVD v) = (FST k).fVD v) /\
    (!v. v IN (FST P).EG ==> (FST a).fEG ((FST b).fEG v) = (FST k).fEG v) /\
    (!v. v IN (FST P).ENA ==> (FST a).fENA ((FST b).fENA v) = (FST k).fENA v) /\
    (!v. v IN (FST P).EEA ==> (FST a).fEEA ((FST b).fEEA v) = (FST k).fEEA v) /\
    (!s x. x IN (SND P).carrier s ==> SND a s (SND b s x) = SND k s x)
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_8_12_aux_homarb >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P`,`Q`,`R`,`a`,`b`,`k`] mp_tac fagt_8_12_aux_comp >>
  impl_tac >- asm_rewrite_tac[] >> asm_rewrite_tac[]
QED

(* aux for 10.7: the comparison square (B,D,C,E) is a pushout *)
Theorem fagt_10_7_aux_csq:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    H f D E m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f) /\
    is_M_attr_mor SIG Sd D G m ==>
    is_pushout (AGraphs SIG Sd) (bc_boundary G H f,D,bc_context G H f,E)
      (bc_pre (bc_boundary G H f) D G m, bc_g G H f)
      (bc_pre (bc_context G H f) E H n, v)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_10_7_aux_cmp >> strip_tac >>
  drule_all fagt_10_7_aux_least >> strip_tac >>
  drule_all fagt_10_7_aux_nM >> strip_tac >>
  drule_all fagt_13_13_aux_spo >> strip_tac >>
  `G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\ D IN (AGraphs SIG Sd).obj /\
   E IN (AGraphs SIG Sd).obj /\
   f IN (AGraphs SIG Sd).hom G H /\ m IN (AGraphs SIG Sd).hom D G /\
   v IN (AGraphs SIG Sd).hom D E /\ n IN (AGraphs SIG Sd).hom E H /\
   (AGraphs SIG Sd).comp D E H n v = (AGraphs SIG Sd).comp D G H f m` by fs[fagt_2_16_def] >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_wd1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o REWRITE_RULE [fagt_10_5_def]) >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bfacts >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_Bid >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `B = bc_boundary G H f` >> qabbrev_tac `Cx = bc_context G H f` >>
  qabbrev_tac `bs = bc_pre B D G m` >> qabbrev_tac `cs = bc_pre Cx E H n` >>
  qabbrev_tac `g = bc_g G H f` >>
  `(AGraphs SIG Sd).comp B Cx E cs g = (AGraphs SIG Sd).comp B D E v bs` by
    (`mono (AGraphs SIG Sd) E H n` by metis_tac[fagt_8_11_c1_aux_mono_attr] >>
     pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_13_def]) >>
     first_x_assum irule >> qexists_tac `B` >> asm_rewrite_tac[] >>
     `(AGraphs SIG Sd).comp B Cx E cs g IN (AGraphs SIG Sd).hom B E /\
      (AGraphs SIG Sd).comp B D E v bs IN (AGraphs SIG Sd).hom B E` by
       (conj_tac >> irule fagt_10_7_aux_comphom >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[] >>
     `(AGraphs SIG Sd).comp B E H n ((AGraphs SIG Sd).comp B Cx E cs g) =
      (AGraphs SIG Sd).comp B Cx H ((AGraphs SIG Sd).comp Cx E H n cs) g` by
       (irule (GSYM fagt_8_11_c1_aux_comp_assoc) >> asm_rewrite_tac[]) >>
     `(AGraphs SIG Sd).comp B E H n ((AGraphs SIG Sd).comp B D E v bs) =
      (AGraphs SIG Sd).comp B D H ((AGraphs SIG Sd).comp D E H n v) bs` by
       (irule (GSYM fagt_8_11_c1_aux_comp_assoc) >> asm_rewrite_tac[]) >>
     `(AGraphs SIG Sd).comp B D H ((AGraphs SIG Sd).comp D G H f m) bs =
      (AGraphs SIG Sd).comp B G H f ((AGraphs SIG Sd).comp B D G m bs)` by
       (irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`Cx`,`bs`,`g`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`Cx`,`bs`,`g`,`P`,`p1`,`p2`] mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `is_pushout _ (B,D,Cx,P) _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`E`,`v`,`cs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `u` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `iso (AGraphs SIG Sd) P E u` suffices_by
    (strip_tac >>
     qspecl_then [`AGraphs SIG Sd`,`B`,`D`,`Cx`,`P`,`E`,`bs`,`g`,`p1`,`p2`,`u`] mp_tac
       (cj 2 fagt_A_18_c1) >>
     impl_tac >- asm_rewrite_tac[fagt_8_12_aux_cat] >> asm_rewrite_tac[]) >>
  qspecl_then [`SIG`,`Sd`,`B`,`D`,`G`,`m`,`bs`,`bc_b G H f`] mp_tac fagt_10_7_aux_pt >>
  impl_tac >- asm_rewrite_tac[] >> simp[bc_b_def, egmor_id_def] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cx`,`E`,`H`,`n`,`cs`,`bc_c G H f`] mp_tac fagt_10_7_aux_pt >>
  impl_tac >- asm_rewrite_tac[] >> simp[bc_c_def, egmor_id_def] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`D`,`P`,`E`,`u`,`p2`,`v`] mp_tac fagt_10_7_aux_pt >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`Cx`,`P`,`E`,`u`,`p1`,`cs`] mp_tac fagt_10_7_aux_pt >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_egmor (FST D) (FST G) (FST m) /\ is_egmor (FST D) (FST E) (FST v) /\
   is_egmor (FST B) (FST D) (FST bs) /\ is_egmor (FST Cx) (FST E) (FST cs)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  qpat_assum `is_M_attr_mor _ _ D G m` (strip_assume_tac o REWRITE_RULE [fagt_8_10_def]) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  `spo (FST B).VG (FST D).VG (FST Cx).VG (FST bs).fVG (FST g).fVG
       (FST E).VG (FST cs).fVG (FST v).fVG` by
    (qspecl_then [`(FST D).VG`,`(FST G).VG`,`(FST E).VG`,`(FST m).fVG`,`(FST v).fVG`,
                  `(FST H).VG`,`(FST n).fVG`,`(FST f).fVG`,`(FST B).VG`,`(FST Cx).VG`,
                  `(FST bs).fVG`,`(FST cs).fVG`,`(FST g).fVG`] mp_tac fagt_10_7_aux_lspo >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
            rpt strip_tac >> TRY conj_tac >>
            first_x_assum (fn th => irule th >> first_assum ACCEPT_TAC) >> NO_TAC,
            simp[Abbr `Cx`, Abbr `B`, fagt_10_5_u1_C_def] >> NO_TAC,
            rpt strip_tac >> simp[Abbr `g`, Abbr `B`, bc_g_def] >> NO_TAC,
            rpt strip_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)]) >>
  `spo (FST B).EG (FST D).EG (FST Cx).EG (FST bs).fEG (FST g).fEG
       (FST E).EG (FST cs).fEG (FST v).fEG` by
    (qspecl_then [`(FST D).EG`,`(FST G).EG`,`(FST E).EG`,`(FST m).fEG`,`(FST v).fEG`,
                  `(FST H).EG`,`(FST n).fEG`,`(FST f).fEG`,`(FST B).EG`,`(FST Cx).EG`,
                  `(FST bs).fEG`,`(FST cs).fEG`,`(FST g).fEG`] mp_tac fagt_10_7_aux_lspo >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
            rpt strip_tac >> TRY conj_tac >>
            first_x_assum (fn th => irule th >> first_assum ACCEPT_TAC) >> NO_TAC,
            simp[Abbr `Cx`, Abbr `B`, fagt_10_5_u1_C_def] >> NO_TAC,
            rpt strip_tac >> simp[Abbr `g`, Abbr `B`, bc_g_def] >> NO_TAC,
            rpt strip_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)]) >>
  `spo (FST B).ENA (FST D).ENA (FST Cx).ENA (FST bs).fENA (FST g).fENA
       (FST E).ENA (FST cs).fENA (FST v).fENA` by
    (qspecl_then [`(FST D).ENA`,`(FST G).ENA`,`(FST E).ENA`,`(FST m).fENA`,`(FST v).fENA`,
                  `(FST H).ENA`,`(FST n).fENA`,`(FST f).fENA`,`(FST B).ENA`,`(FST Cx).ENA`,
                  `(FST bs).fENA`,`(FST cs).fENA`,`(FST g).fENA`] mp_tac fagt_10_7_aux_lspo >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
            rpt strip_tac >> TRY conj_tac >>
            first_x_assum (fn th => irule th >> first_assum ACCEPT_TAC) >> NO_TAC,
            simp[Abbr `Cx`, Abbr `B`, fagt_10_5_u1_C_def] >> NO_TAC,
            rpt strip_tac >> simp[Abbr `g`, Abbr `B`, bc_g_def] >> NO_TAC,
            rpt strip_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)]) >>
  `spo (FST B).EEA (FST D).EEA (FST Cx).EEA (FST bs).fEEA (FST g).fEEA
       (FST E).EEA (FST cs).fEEA (FST v).fEEA` by
    (qspecl_then [`(FST D).EEA`,`(FST G).EEA`,`(FST E).EEA`,`(FST m).fEEA`,`(FST v).fEEA`,
                  `(FST H).EEA`,`(FST n).fEEA`,`(FST f).fEEA`,`(FST B).EEA`,`(FST Cx).EEA`,
                  `(FST bs).fEEA`,`(FST cs).fEEA`,`(FST g).fEEA`] mp_tac fagt_10_7_aux_lspo >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
            rpt strip_tac >> TRY conj_tac >>
            first_x_assum (fn th => irule th >> first_assum ACCEPT_TAC) >> NO_TAC,
            simp[Abbr `Cx`, Abbr `B`, fagt_10_5_u1_C_def] >> NO_TAC,
            rpt strip_tac >> simp[Abbr `g`, Abbr `B`, bc_g_def] >> NO_TAC,
            rpt strip_tac >> first_x_assum (fn th => irule th >> asm_rewrite_tac[] >> NO_TAC)]) >>
  qpat_assum `apo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [apo_def]) >>
  `BIJ (FST u).fVG (FST P).VG (FST E).VG` by
    (qspecl_then [`(FST B).VG`,`(FST D).VG`,`(FST Cx).VG`,`(FST bs).fVG`,`(FST g).fVG`,
                  `(FST P).VG`,`(FST p1).fVG`,`(FST p2).fVG`,`(FST E).VG`,`(FST cs).fVG`,
                  `(FST v).fVG`,`(FST u).fVG`] mp_tac fagt_10_7_aux_spobij >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[]) >>
  `BIJ (FST u).fEG (FST P).EG (FST E).EG` by
    (qspecl_then [`(FST B).EG`,`(FST D).EG`,`(FST Cx).EG`,`(FST bs).fEG`,`(FST g).fEG`,
                  `(FST P).EG`,`(FST p1).fEG`,`(FST p2).fEG`,`(FST E).EG`,`(FST cs).fEG`,
                  `(FST v).fEG`,`(FST u).fEG`] mp_tac fagt_10_7_aux_spobij >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[]) >>
  `BIJ (FST u).fENA (FST P).ENA (FST E).ENA` by
    (qspecl_then [`(FST B).ENA`,`(FST D).ENA`,`(FST Cx).ENA`,`(FST bs).fENA`,`(FST g).fENA`,
                  `(FST P).ENA`,`(FST p1).fENA`,`(FST p2).fENA`,`(FST E).ENA`,`(FST cs).fENA`,
                  `(FST v).fENA`,`(FST u).fENA`] mp_tac fagt_10_7_aux_spobij >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[]) >>
  `BIJ (FST u).fEEA (FST P).EEA (FST E).EEA` by
    (qspecl_then [`(FST B).EEA`,`(FST D).EEA`,`(FST Cx).EEA`,`(FST bs).fEEA`,`(FST g).fEEA`,
                  `(FST P).EEA`,`(FST p1).fEEA`,`(FST p2).fEEA`,`(FST E).EEA`,`(FST cs).fEEA`,
                  `(FST v).fEEA`,`(FST u).fEEA`] mp_tac fagt_10_7_aux_spobij >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC] >>
     asm_rewrite_tac[]) >>
  `is_M_attr_mor SIG Sd P E u` by
    (asm_rewrite_tac[fagt_8_10_def] >> rpt conj_tac >> TRY (fs[BIJ_DEF] >> NO_TAC) >>
     rpt strip_tac >> irule fagt_10_7_aux_bij3 >>
     qexistsl_tac [`(SND Cx).carrier s`,`SND cs s`,`SND p1 s`] >>
     fs[fagt_8_10_def]) >>
  drule fagt_8_12_aux_vd >> strip_tac >>
  irule fagt_8_11_c2_aux_untyped >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 10.7: the class M of AGraphs, on tagged morphisms *)
Definition agraphs_M_def:
  agraphs_M SIG Sd = {h | ?P m Q. h = (P,(m,Q)) /\ is_M_attr_mor SIG Sd P Q m}
End

(* aux for 10.7: membership in the class M of AGraphs *)
Theorem fagt_10_7_aux_memM:
  !SIG Sd P m Q. (P,(m,Q)) IN agraphs_M SIG Sd <=> is_M_attr_mor SIG Sd P Q m
Proof
  simp[agraphs_M_def]
QED

(* Fact 10.7(1) p212 l53 | deps: Def 10.5, Constr 10.5-u1, Def 6.1, Def 8.10, Fact 8.12 | proof: own *)
Theorem fagt_10_7_1:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H ==>
    is_bc_diagram SIG Sd G H f (bc_boundary G H f) (bc_context G H f)
      (bc_b G H f) (bc_g G H f) (bc_c G H f) /\
    is_initial_pushout (tag_cat (AGraphs SIG Sd)) (agraphs_M SIG Sd) G H (G,(f,H))
      (bc_boundary G H f) (bc_context G H f)
      (bc_boundary G H f,(bc_b G H f,G))
      (bc_boundary G H f,(bc_g G H f,bc_context G H f))
      (bc_context G H f,(bc_c G H f,H))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_wd1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_10_5_def]) >>
  irule fagt_11_17_aux_tag >> asm_rewrite_tac[fagt_10_7_aux_memM] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_cmp >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_csq >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_nM >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`bc_pre (bc_boundary G H f) D G m`,`bc_pre (bc_context G H f) E H n`] >>
  asm_rewrite_tac[] >> conj_tac >> rpt strip_tac
  >- (`mono (AGraphs SIG Sd) D G m` by metis_tac[fagt_8_11_c1_aux_mono_attr] >>
      pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_13_def]) >>
      first_x_assum irule >> qexists_tac `bc_boundary G H f` >> asm_rewrite_tac[]) >>
  `mono (AGraphs SIG Sd) E H n` by metis_tac[fagt_8_11_c1_aux_mono_attr] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_13_def]) >>
  first_x_assum irule >> qexists_tac `bc_context G H f` >> asm_rewrite_tac[]
QED

(* aux for 10.7: a pushout of AGraphs_ATG along M is a pushout of AGraphs *)
Theorem fagt_10_7_aux_untype:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
    tG H tH D tD E tE m v n f.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((D,tD),(G,tG),(E,tE),(H,tH))
      (((D,tD),(m,(G,tG))), ((D,tD),(v,(E,tE))))
      (((E,tE),(n,(H,tH))), ((G,tG),(f,(H,tH)))) /\
    is_M_typed_mor SIG Sd zc TG D tD G tG m ==>
    is_pushout (AGraphs SIG Sd) (D,G,E,H) (m,v) (n,f)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  qpat_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  `is_typed_attr_gmor SIG Sd zc TG D tD E tE v` by
    (qpat_x_assum `_ IN _.hom (D,tD) (E,tE)` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  `is_M_attr_mor SIG Sd D G m /\ v IN (AGraphs SIG Sd).hom D E` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`E`,`m`,`v`] mp_tac (cj 1 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`P`,`p1`,`p2`] assume_tac) >>
  qspecl_then [`SIG`,`Sd`,`D`,`G`,`E`,`m`,`v`,`P`,`p1`,`p2`] mp_tac (cj 2 fagt_8_12) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`D`,`tD`,`G`,`tG`,`E`,`tE`,`m`,`v`,`P`,`p1`,`p2`] mp_tac
    fagt_8_12_aux_typed >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  pop_assum mp_tac >>
  pop_assum (qx_choose_then `t3` strip_assume_tac o CONJUNCT1 o
             CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  disch_then (qspec_then `t3` mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`(D,tD)`,`(G,tG)`,`(E,tE)`,`(P,t3)`,`(H,tH)`,
               `((D,tD),(m,(G,tG)))`,`((D,tD),(v,(E,tE)))`,
               `((E,tE),(p1,(P,t3)))`,`((G,tG),(p2,(P,t3)))`,
               `((E,tE),(n,(H,tH)))`,`((G,tG),(f,(H,tH)))`] mp_tac (cj 1 fagt_A_18_c1) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `x` strip_assume_tac o CONJUNCT1 o
              CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  drule_all fagt_4_11_c8_aux_slice_iso >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `iso (AGraphs SIG Sd) P H i` by
    (qspecl_then [`AGraphs SIG Sd`,`(TG,final_alg_on zc SIG)`,`(P,t3)`,`(H,tH)`,`i`] mp_tac
       (cj 2 fagt_A_11_c2) >>
     `(TG,final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
       (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
     `(P,t3) IN (slice_cat (AGraphs SIG Sd) (TG,final_alg_on zc SIG)).obj /\
      (H,tH) IN (slice_cat (AGraphs SIG Sd) (TG,final_alg_on zc SIG)).obj /\
      ((P,t3),(i,(H,tH))) IN (slice_cat (AGraphs SIG Sd) (TG,final_alg_on zc SIG)).hom (P,t3) (H,tH) /\
      iso (slice_cat (AGraphs SIG Sd) (TG,final_alg_on zc SIG)) (P,t3) (H,tH) ((P,t3),(i,(H,tH)))` by
       (qpat_x_assum `iso _ _ _ x` mp_tac >> asm_rewrite_tac[fagt_8_8_def] >>
        simp[fagt_A_9_def]) >>
     impl_tac >- asm_rewrite_tac[fagt_8_12_aux_cat] >>
     asm_rewrite_tac[] >> simp[]) >>
  qspecl_then [`AGraphs SIG Sd`,`D`,`G`,`E`,`P`,`H`,`m`,`v`,`p1`,`p2`,`i`] mp_tac
    (cj 2 fagt_A_18_c1) >>
  impl_tac >- asm_rewrite_tac[fagt_8_12_aux_cat] >>
  rpt (qpat_x_assum `_.comp _ (P,t3) (H,tH) x _ = _` mp_tac) >>
  asm_rewrite_tac[fagt_4_11_c8_aux_comp] >> simp[]
QED

(* aux for 10.7: a morphism into a typed graph through an M-morphism is typed *)
Theorem fagt_10_7_aux_typed:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
    tG B b D tD m bs.
    is_typed_attr_gmor SIG Sd zc TG D tD G tG m /\
    B IN (AGraphs SIG Sd).obj /\ b IN (AGraphs SIG Sd).hom B G /\
    bs IN (AGraphs SIG Sd).hom B D /\ (AGraphs SIG Sd).comp B D G m bs = b ==>
    is_typed_attr_gmor SIG Sd zc TG B ((AGraphs SIG Sd).comp B G (TG,final_alg_on zc SIG) tG b) D tD bs
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def, fagt_8_7_def]) >>
  `(TG,final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
  `(AGraphs SIG Sd).comp B G (TG,final_alg_on zc SIG) tG b IN
   (AGraphs SIG Sd).hom B (TG,final_alg_on zc SIG)` by
    (irule fagt_10_7_aux_comphom >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fagt_8_7_mor_def, fagt_8_7_def] >>
  qpat_x_assum `_ = b` (SUBST1_TAC o SYM) >>
  qpat_x_assum `_ = tD` (SUBST1_TAC o SYM) >>
  irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]
QED

(* aux for 10.7: part 2, initiality of the typed diagram *)
Theorem fagt_10_7_aux_ini2:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tG
    (H : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tH
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) tB tC D tD E tE m v n.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_typed_attr_gmor SIG Sd zc TG G tG H tH f /\
    tB = (AGraphs SIG Sd).comp (bc_boundary G H f) G (TG,final_alg_on zc SIG) tG (bc_b G H f) /\
    tC = (AGraphs SIG Sd).comp (bc_context G H f) H (TG,final_alg_on zc SIG) tH (bc_c G H f) /\
    is_typed_attr_gmor SIG Sd zc TG (bc_boundary G H f) tB (bc_context G H f) tC (bc_g G H f) /\
    is_M_typed_mor SIG Sd zc TG D tD G tG m /\
    is_typed_attr_gmor SIG Sd zc TG D tD E tE v /\
    is_typed_attr_gmor SIG Sd zc TG E tE H tH n /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((D,tD),(G,tG),(E,tE),(H,tH))
      (((D,tD),(m,(G,tG))), ((D,tD),(v,(E,tE))))
      (((E,tE),(n,(H,tH))), ((G,tG),(f,(H,tH)))) ==>
    ?bs cs.
      is_M_typed_mor SIG Sd zc TG (bc_boundary G H f) tB D tD bs /\
      is_M_typed_mor SIG Sd zc TG (bc_context G H f) tC E tE cs /\
      is_M_typed_mor SIG Sd zc TG E tE H tH n /\
      (AGraphs SIG Sd).comp (bc_boundary G H f) D G m bs = bc_b G H f /\
      (AGraphs SIG Sd).comp (bc_context G H f) E H n cs = bc_c G H f /\
      is_pushout (AGraphs_ATG SIG Sd zc TG)
        ((bc_boundary G H f,tB),(D,tD),(bc_context G H f,tC),(E,tE))
        (((bc_boundary G H f,tB),(bs,(D,tD))),
         ((bc_boundary G H f,tB),(bc_g G H f,(bc_context G H f,tC))))
        (((bc_context G H f,tC),(cs,(E,tE))), ((D,tD),(v,(E,tE))))
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  drule_all fagt_10_7_aux_untype >> strip_tac >>
  `is_M_attr_mor SIG Sd D G m /\ is_typed_attr_gmor SIG Sd zc TG D tD G tG m` by
    fs[fagt_8_10_typed_def] >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_cmp >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_csq >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_10_7_aux_nM >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
   f IN (AGraphs SIG Sd).hom G H` by fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  qspecl_then [`SIG`,`Sd`,`G`,`H`,`f`] mp_tac fagt_10_7_aux_wd1 >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o REWRITE_RULE [fagt_10_5_def]) >>
  qabbrev_tac `B = bc_boundary G H f` >> qabbrev_tac `Cx = bc_context G H f` >>
  qabbrev_tac `bs = bc_pre B D G m` >> qabbrev_tac `cs = bc_pre Cx E H n` >>
  `is_typed_attr_gmor SIG Sd zc TG B ((AGraphs SIG Sd).comp B G (TG,final_alg_on zc SIG) tG (bc_b G H f)) D tD bs` by
    (irule fagt_10_7_aux_typed >>
     asm_rewrite_tac[] >> qexists_tac `m` >> asm_rewrite_tac[]) >>
  `is_typed_attr_gmor SIG Sd zc TG Cx ((AGraphs SIG Sd).comp Cx H (TG,final_alg_on zc SIG) tH (bc_c G H f)) E tE cs` by
    (irule fagt_10_7_aux_typed >>
     asm_rewrite_tac[] >> qexists_tac `n` >> asm_rewrite_tac[]) >>
  qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[fagt_8_10_typed_def] >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fagt_8_7_mor_def, fagt_8_7_def])) >>
  `(TG,final_alg_on zc SIG) IN (AGraphs SIG Sd).obj` by
    (fs[fagt_8_7_atg_def] >> simp[fagt_8_6_def]) >>
  rewrite_tac[fagt_8_8_def] >> irule fagt_A_19_aux_slice_po >>
  rewrite_tac[fagt_8_12_aux_cat] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Fact 10.7(2) p212 l57 | deps: Def 10.5, Constr 10.5-u1, Def 6.1, Def 8.10, Fact 8.12, Fact A.19 | proof: own *)
Theorem fagt_10_7_2:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tG
    (H : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tH
    (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) tB tC.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_typed_attr_gmor SIG Sd zc TG G tG H tH f /\
    tB = (AGraphs SIG Sd).comp (bc_boundary G H f) G (TG,final_alg_on zc SIG) tG (bc_b G H f) /\
    tC = (AGraphs SIG Sd).comp (bc_context G H f) H (TG,final_alg_on zc SIG) tH (bc_c G H f) ==>
    is_bc_diagram_typed SIG Sd zc TG G tG H tH f (bc_boundary G H f) (bc_context G H f)
      (bc_b G H f) (bc_g G H f) (bc_c G H f) /\
    is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG) (G,tG) (H,tH)
      ((G,tG),(f,(H,tH))) (bc_boundary G H f,tB) (bc_context G H f,tC)
      ((bc_boundary G H f,tB),(bc_b G H f,(G,tG)))
      ((bc_boundary G H f,tB),(bc_g G H f,(bc_context G H f,tC)))
      ((bc_context G H f,tC),(bc_c G H f,(H,tH)))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  drule fagt_10_7_aux_wd2 >> strip_tac >> asm_rewrite_tac[] >>
  pop_assum (strip_assume_tac o SIMP_RULE bool_ss [fagt_10_5_typed_def, LET_THM]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qabbrev_tac `B = bc_boundary G H f` >> qabbrev_tac `Cx = bc_context G H f` >>
  qabbrev_tac `tB = (AGraphs SIG Sd).comp B G (TG,final_alg_on zc SIG) tG (bc_b G H f)` >>
  qabbrev_tac `tC = (AGraphs SIG Sd).comp Cx H (TG,final_alg_on zc SIG) tH (bc_c G H f)` >>
  qpat_assum `is_pushout (AGraphs_ATG _ _ _ _) _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_4_11_c9_aux_cat] >>
  asm_rewrite_tac[fagt_11_17_aux_ipo, fagt_4_11_c8_aux_memM] >>
  rpt gen_tac >> strip_tac >>
  `?D0 tD. D = (D0,tD)` by metis_tac[pairTheory.pair_CASES] >>
  `?E0 tE. E = (E0,tE)` by metis_tac[pairTheory.pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `?m. b' = ((D0,tD),(m,(G,tG))) /\ is_M_typed_mor SIG Sd zc TG D0 tD G tG m` by
    metis_tac[fagt_4_11_c8_aux_M] >>
  `?v0. v = ((D0,tD),(v0,(E0,tE))) /\ is_typed_attr_gmor SIG Sd zc TG D0 tD E0 tE v0` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  `?n. c' = ((E0,tE),(n,(H,tH))) /\ is_typed_attr_gmor SIG Sd zc TG E0 tE H tH n` by
    metis_tac[fagt_4_11_c8_aux_hom] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`G`,`tG`,`H`,`tH`,`f`,`tB`,`tC`,`D0`,`tD`,`E0`,`tE`,`m`,`v0`,`n`]
    mp_tac fagt_10_7_aux_ini2 >>
  impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `tB`, Abbr `tC`, Abbr `B`, Abbr `Cx`]) >>
  simp[] >> strip_tac >>
  `mono (AGraphs_ATG SIG Sd zc TG) (D0,tD) (G,tG) ((D0,tD),(m,(G,tG))) /\
   mono (AGraphs_ATG SIG Sd zc TG) (E0,tE) (H,tH) ((E0,tE),(n,(H,tH)))` by
    metis_tac[fagt_8_11_c1] >>
  conj_tac
  >- (qexistsl_tac [`((B,tB),(bs,(D0,tD)))`,`((Cx,tC),(cs,(E0,tE)))`] >>
      asm_rewrite_tac[fagt_4_11_c8_aux_memM, fagt_4_11_c8_aux_comp] >>
      qpat_x_assum `is_pushout _ ((B,tB),(D0,tD),_,_) _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >>
  rpt (qpat_x_assum `mono _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_13_def])) >>
  metis_tac[]
QED

(* Fact 10.7 p212 l53 | deps: Def 10.5, Constr 10.5-u1, Def 6.1, Def 8.10, Fact 8.12, Fact A.19 | proof: own *)
Theorem fagt_10_7:
  (!(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     (H : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
     (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)).
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
     f IN (AGraphs SIG Sd).hom G H ==>
     is_bc_diagram SIG Sd G H f (bc_boundary G H f) (bc_context G H f)
       (bc_b G H f) (bc_g G H f) (bc_c G H f) /\
     is_initial_pushout (tag_cat (AGraphs SIG Sd)) (agraphs_M SIG Sd) G H (G,(f,H))
       (bc_boundary G H f) (bc_context G H f)
       (bc_boundary G H f,(bc_b G H f,G))
       (bc_boundary G H f,(bc_g G H f,bc_context G H f))
       (bc_context G H f,(bc_c G H f,H))) /\
  (!(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tG
     (H : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tH
     (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) tB tC.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_typed_attr_gmor SIG Sd zc TG G tG H tH f /\
     tB = (AGraphs SIG Sd).comp (bc_boundary G H f) G (TG,final_alg_on zc SIG) tG (bc_b G H f) /\
     tC = (AGraphs SIG Sd).comp (bc_context G H f) H (TG,final_alg_on zc SIG) tH (bc_c G H f) ==>
     is_bc_diagram_typed SIG Sd zc TG G tG H tH f (bc_boundary G H f) (bc_context G H f)
       (bc_b G H f) (bc_g G H f) (bc_c G H f) /\
     is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) (G,tG) (H,tH)
       ((G,tG),(f,(H,tH))) (bc_boundary G H f,tB) (bc_context G H f,tC)
       ((bc_boundary G H f,tB),(bc_b G H f,(G,tG)))
       ((bc_boundary G H f,tB),(bc_g G H f,(bc_context G H f,tC)))
       ((bc_context G H f,tC),(bc_c G H f,(H,tH))))
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >> irule fagt_10_7_1 >> asm_rewrite_tac[]) >>
  rewrite_tac[fagt_11_11_aux_33] >>
  rpt gen_tac >> strip_tac >> irule fagt_10_7_2 >> asm_rewrite_tac[]
QED
