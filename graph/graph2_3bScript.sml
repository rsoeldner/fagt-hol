Theory graph2_3b

Ancestors graph2_1 graph2_2 graph2_2b graph2_3 pred_set relation cardinal

(* aux for 2.25-c2: Graphs_TG case *)
Theorem fagt_2_25_c2_graphs_tg:
  !TG A tA B tB C tC D tD f g f' g'.
    is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\
    gmor_inj C D f /\ gmor_inj A B f' /\
    IMAGE f.fV C.V UNION IMAGE g.fV B.V = D.V /\
    IMAGE f.fE C.E UNION IMAGE g.fE B.E = D.E /\
    (!b1 b2. b1 IN B.V /\ b2 IN B.V /\ b1 <> b2 /\ g.fV b1 = g.fV b2 ==>
       b1 IN IMAGE f'.fV A.V /\ b2 IN IMAGE f'.fV A.V) /\
    (!e1 e2. e1 IN B.E /\ e2 IN B.E /\ e1 <> e2 /\ g.fE e1 = g.fE e2 ==>
       e1 IN IMAGE f'.fE A.E /\ e2 IN IMAGE f'.fE A.E) ==>
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f',g') (f,g)
Proof
  rpt strip_tac >>
  qpat_assum `is_pullback (GraphsTG TG) _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g /\
   is_typed_gmor TG A tA B tB f' /\ is_typed_gmor TG A tA C tC g'` by
    fs[GraphsTG_def, fagt_2_6_mor_def, fagt_2_6_def] >>
  `is_pullback Graphs (A,B,C,D) (f,g) (f',g')` by
    (irule fagt_2_25_c2_tg_pb_to_g >>
     rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
     qexistsl_tac [`TG`,`tA`,`tB`,`tC`,`tD`] >> fs[]) >>
  `is_pushout Graphs (A,B,C,D) (f',g') (f,g)` by
    (irule fagt_2_25_c2_graphs >> fs[pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
  qpat_assum `is_pushout Graphs (A,B,C,D) (f',g') (f,g)`
    (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  fs[Graphs_def] >>
  simp[fagt_2_16_def, GraphsTG_def, fagt_2_6_def, fagt_2_6_mor_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >>
  qpat_x_assum `∀X h k. _`
    (qspecl_then [`q`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def, Graphs_def] >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC EXISTS_UNIQUE_CONV >> conj_tac
  >- (qpat_assum `is_typed_gmor TG C tC D tD f`
        (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def, fagt_2_6_def]) >>
      qpat_assum `is_typed_gmor TG B tB D tD g`
        (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def, fagt_2_6_def]) >>
      `is_typed_gmor TG D tD q r x` by
        (simp[fagt_2_6_mor_def, fagt_2_6_def] >>
         conj_tac
         >- (rpt strip_tac >>
             `v IN IMAGE f.fV C.V \/ v IN IMAGE g.fV B.V` by
               (`v IN IMAGE f.fV C.V UNION IMAGE g.fV B.V` by metis_tac[] >>
                metis_tac[pred_setTheory.IN_UNION]) >>
             pop_assum strip_assume_tac
             >- (`?c. c IN C.V /\ f.fV c = v` by
                   (qspecl_then [`C.V`,`f.fV`,`v`] mp_tac fagt_2_25_c2_in_img >>
                    impl_tac >- (qpat_assum `v IN IMAGE f.fV C.V` (fn th => ACCEPT_TAC th)) >> simp[]) >>
                 pop_assum strip_assume_tac >>
                 `(gmor_comp C x f).fV = k.fV` by
                   (qpat_assum `gmor_comp C x f = k`
                      (fn th => ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE [gmor_component_equality] th)))) >>
                 `(gmor_comp C x f).fV c = k.fV c` by
                   (pop_assum (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
                    disch_then (qspec_then `c` mp_tac) >> simp[]) >>
                 `x.fV (f.fV c) = k.fV c` by
                   (qpat_assum `c IN C.V` (fn thc =>
                      qpat_assum `(gmor_comp C x f).fV c = k.fV c`
                        (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss())
                           [gmor_comp_def, restrict_def, EQT_INTRO thc] th)))) >>
                 `r.fV (k.fV c) = tC.fV c` by
                   (qpat_assum `∀v. v ∈ C.V ⇒ r.fV (k.fV v) = tC.fV v`
                      (fn th => qspec_then `c` mp_tac th) >> simp[]) >>
                 `tD.fV (f.fV c) = tC.fV c` by
                   (qpat_assum `∀v. v ∈ C.V ⇒ tD.fV (f.fV v) = tC.fV v`
                      (fn th => qspec_then `c` mp_tac th) >> simp[]) >>
                 qpat_assum `f.fV c = v` (fn th => REWRITE_TAC [GSYM th]) >>
                 qpat_assum `x.fV (f.fV c) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `r.fV (k.fV c) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `tD.fV (f.fV c) = _` (fn th => REWRITE_TAC [th]))
             >- (`?b. b IN B.V /\ g.fV b = v` by
                   (qspecl_then [`B.V`,`g.fV`,`v`] mp_tac fagt_2_25_c2_in_img >>
                    impl_tac >- (qpat_assum `v IN IMAGE g.fV B.V` (fn th => ACCEPT_TAC th)) >> simp[]) >>
                 pop_assum strip_assume_tac >>
                 `(gmor_comp B x g).fV = h.fV` by
                   (qpat_assum `gmor_comp B x g = h`
                      (fn th => ACCEPT_TAC (CONJUNCT1 (REWRITE_RULE [gmor_component_equality] th)))) >>
                 `(gmor_comp B x g).fV b = h.fV b` by
                   (pop_assum (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
                    disch_then (qspec_then `b` mp_tac) >> simp[]) >>
                 `x.fV (g.fV b) = h.fV b` by
                   (qpat_assum `b IN B.V` (fn thc =>
                      qpat_assum `(gmor_comp B x g).fV b = h.fV b`
                        (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss())
                           [gmor_comp_def, restrict_def, EQT_INTRO thc] th)))) >>
                 `r.fV (h.fV b) = tB.fV b` by
                   (qpat_assum `∀v. v ∈ B.V ⇒ r.fV (h.fV v) = tB.fV v`
                      (fn th => qspec_then `b` mp_tac th) >> simp[]) >>
                 `tD.fV (g.fV b) = tB.fV b` by
                   (qpat_assum `∀v. v ∈ B.V ⇒ tD.fV (g.fV v) = tB.fV v`
                      (fn th => qspec_then `b` mp_tac th) >> simp[]) >>
                 qpat_assum `g.fV b = v` (fn th => REWRITE_TAC [GSYM th]) >>
                 qpat_assum `x.fV (g.fV b) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `r.fV (h.fV b) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `tD.fV (g.fV b) = _` (fn th => REWRITE_TAC [th])))
         >- (rpt strip_tac >>
             `e IN IMAGE f.fE C.E \/ e IN IMAGE g.fE B.E` by
               (`e IN IMAGE f.fE C.E UNION IMAGE g.fE B.E` by metis_tac[] >>
                metis_tac[pred_setTheory.IN_UNION]) >>
             pop_assum strip_assume_tac
             >- (`?c. c IN C.E /\ f.fE c = e` by
                   (qspecl_then [`C.E`,`f.fE`,`e`] mp_tac fagt_2_25_c2_in_img >>
                    impl_tac >- (qpat_assum `e IN IMAGE f.fE C.E` (fn th => ACCEPT_TAC th)) >> simp[]) >>
                 pop_assum strip_assume_tac >>
                 `(gmor_comp C x f).fE = k.fE` by
                   (qpat_assum `gmor_comp C x f = k`
                      (fn th => ACCEPT_TAC (CONJUNCT2 (REWRITE_RULE [gmor_component_equality] th)))) >>
                 `(gmor_comp C x f).fE c = k.fE c` by
                   (pop_assum (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
                    disch_then (qspec_then `c` mp_tac) >> simp[]) >>
                 `x.fE (f.fE c) = k.fE c` by
                   (qpat_assum `c IN C.E` (fn thc =>
                      qpat_assum `(gmor_comp C x f).fE c = k.fE c`
                        (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss())
                           [gmor_comp_def, restrict_def, EQT_INTRO thc] th)))) >>
                 `r.fE (k.fE c) = tC.fE c` by
                   (qpat_assum `∀e. e ∈ C.E ⇒ r.fE (k.fE e) = tC.fE e`
                      (fn th => qspec_then `c` mp_tac th) >> simp[]) >>
                 `tD.fE (f.fE c) = tC.fE c` by
                   (qpat_assum `∀e. e ∈ C.E ⇒ tD.fE (f.fE e) = tC.fE e`
                      (fn th => qspec_then `c` mp_tac th) >> simp[]) >>
                 qpat_assum `f.fE c = e` (fn th => REWRITE_TAC [GSYM th]) >>
                 qpat_assum `x.fE (f.fE c) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `r.fE (k.fE c) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `tD.fE (f.fE c) = _` (fn th => REWRITE_TAC [th]))
             >- (`?b. b IN B.E /\ g.fE b = e` by
                   (qspecl_then [`B.E`,`g.fE`,`e`] mp_tac fagt_2_25_c2_in_img >>
                    impl_tac >- (qpat_assum `e IN IMAGE g.fE B.E` (fn th => ACCEPT_TAC th)) >> simp[]) >>
                 pop_assum strip_assume_tac >>
                 `(gmor_comp B x g).fE = h.fE` by
                   (qpat_assum `gmor_comp B x g = h`
                      (fn th => ACCEPT_TAC (CONJUNCT2 (REWRITE_RULE [gmor_component_equality] th)))) >>
                 `(gmor_comp B x g).fE b = h.fE b` by
                   (pop_assum (fn th => mp_tac (REWRITE_RULE [FUN_EQ_THM] th)) >>
                    disch_then (qspec_then `b` mp_tac) >> simp[]) >>
                 `x.fE (g.fE b) = h.fE b` by
                   (qpat_assum `b IN B.E` (fn thc =>
                      qpat_assum `(gmor_comp B x g).fE b = h.fE b`
                        (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss())
                           [gmor_comp_def, restrict_def, EQT_INTRO thc] th)))) >>
                 `r.fE (h.fE b) = tB.fE b` by
                   (qpat_assum `∀e. e ∈ B.E ⇒ r.fE (h.fE e) = tB.fE e`
                      (fn th => qspec_then `b` mp_tac th) >> simp[]) >>
                 `tD.fE (g.fE b) = tB.fE b` by
                   (qpat_assum `∀e. e ∈ B.E ⇒ tD.fE (g.fE e) = tB.fE e`
                      (fn th => qspec_then `b` mp_tac th) >> simp[]) >>
                 qpat_assum `g.fE b = e` (fn th => REWRITE_TAC [GSYM th]) >>
                 qpat_assum `x.fE (g.fE b) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `r.fE (h.fE b) = _` (fn th => REWRITE_TAC [th]) >>
                 qpat_assum `tD.fE (g.fE b) = _` (fn th => REWRITE_TAC [th])))) >>
      qexists_tac `x` >>
      qpat_assum `is_typed_gmor TG D tD q r x`
        (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def, fagt_2_6_def]) >>
      rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC))
  >- (rpt gen_tac >> strip_tac >>
      first_x_assum irule >> fs[fagt_2_6_mor_def] >> metis_tac[])
QED

(* Claim 2.25(2) p34 l38 | deps: Def 2.16, Fact 2.17, Def 2.22, Fact 2.23 | proof: own *)
Theorem fagt_2_25_c2:
  (!(A : 'a set) B C D (f : 'a -> 'a) g f' g'. is_pullback Sets (A,B,C,D) (f,g) (f',g') /\ INJ f C D /\ INJ f' A B /\ IMAGE f C UNION IMAGE g B = D /\ (!b1 b2. b1 IN B /\ b2 IN B /\ b1 <> b2 /\ g b1 = g b2 ==> b1 IN IMAGE f' A /\ b2 IN IMAGE f' A) ==> is_pushout Sets (A,B,C,D) (f',g') (f,g)) /\
  (!A B C D f g f' g'. is_pullback Graphs (A,B,C,D) (f,g) (f',g') /\ gmor_inj C D f /\ gmor_inj A B f' /\ IMAGE f.fV C.V UNION IMAGE g.fV B.V = D.V /\ IMAGE f.fE C.E UNION IMAGE g.fE B.E = D.E /\ (!b1 b2. b1 IN B.V /\ b2 IN B.V /\ b1 <> b2 /\ g.fV b1 = g.fV b2 ==> b1 IN IMAGE f'.fV A.V /\ b2 IN IMAGE f'.fV A.V) /\ (!e1 e2. e1 IN B.E /\ e2 IN B.E /\ e1 <> e2 /\ g.fE e1 = g.fE e2 ==> e1 IN IMAGE f'.fE A.E /\ e2 IN IMAGE f'.fE A.E) ==> is_pushout Graphs (A,B,C,D) (f',g') (f,g)) /\
  (!TG A tA B tB C tC D tD f g f' g'. is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\ gmor_inj C D f /\ gmor_inj A B f' /\ IMAGE f.fV C.V UNION IMAGE g.fV B.V = D.V /\ IMAGE f.fE C.E UNION IMAGE g.fE B.E = D.E /\ (!b1 b2. b1 IN B.V /\ b2 IN B.V /\ b1 <> b2 /\ g.fV b1 = g.fV b2 ==> b1 IN IMAGE f'.fV A.V /\ b2 IN IMAGE f'.fV A.V) /\ (!e1 e2. e1 IN B.E /\ e2 IN B.E /\ e1 <> e2 /\ g.fE e1 = g.fE e2 ==> e1 IN IMAGE f'.fE A.E /\ e2 IN IMAGE f'.fE A.E) ==> is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f',g') (f,g))
Proof
  rpt conj_tac
  >- (rpt strip_tac >> irule fagt_2_25_c2_sets >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)
  >- (rpt strip_tac >> irule fagt_2_25_c2_graphs >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)
  >- (rpt strip_tac >> irule fagt_2_25_c2_graphs_tg >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)
QED
