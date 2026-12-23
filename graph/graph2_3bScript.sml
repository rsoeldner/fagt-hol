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

(* aux for 2.25-c1: a pushout with the legs swapped *)
Theorem fagt_2_25_c1_aux_po_swap:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout C (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  rw[fagt_2_16_def] >>
  first_x_assum (qspecl_then [`X`,`k`,`h`] mp_tac) >>
  impl_tac >- simp[] >>
  `!x. (x IN C.hom D X /\ C.comp Cc D X x f' = h /\ C.comp B D X x g' = k) <=>
       (x IN C.hom D X /\ C.comp B D X x g' = k /\ C.comp Cc D X x f' = h)` by metis_tac[] >>
  pop_assum (fn th => REWRITE_TAC [th]) >> simp[]
QED

(* aux for 2.25-c1: a pullback with the legs swapped *)
Theorem fagt_2_25_c1_aux_pb_swap:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pullback C (A,Cc,B,D) (g,f) (g',f')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  rw[fagt_2_22_def] >>
  first_x_assum (qspecl_then [`X`,`k`,`h`] mp_tac) >>
  impl_tac >- simp[] >>
  `!x. (x IN C.hom X A /\ C.comp X A Cc g' x = h /\ C.comp X A B f' x = k) <=>
       (x IN C.hom X A /\ C.comp X A B f' x = k /\ C.comp X A Cc g' x = h)` by metis_tac[] >>
  pop_assum (fn th => REWRITE_TAC [th]) >> simp[]
QED

(* aux for 2.25-c1: Sets case, f injective; the test set is the whole type *)
Theorem fagt_2_25_c1_aux_sets:
  !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
    (?p q : 'a. p <> q) /\
    is_pushout Sets (A,B,C,D) (f,g) (f',g') /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) ==>
    is_pullback Sets (A,B,C,D) (f',g') (f,g)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  `!a. a IN A ==> g' (f a) = f' (g a)` by
    (qpat_x_assum `Sets.comp _ _ _ _ _ = _` mp_tac >>
     simp[Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  `is_pullback Sets (A,B,C,D) (f',g') (f,g) <=>
   !b c. b IN B /\ c IN C /\ g' b = f' c ==> ?!a. a IN A /\ f a = b /\ g a = c` by
    (irule pb_sets_sq >> simp[]) >>
  pop_assum SUBST1_TAC >> rpt strip_tac >>
  simp[EXISTS_UNIQUE_THM] >>
  spose_not_then assume_tac >>
  qabbrev_tac `k = \z : 'a. if z IN C then (if z = c then q else p) else ARB` >>
  qabbrev_tac `h = \z : 'a. if z IN B then
                     (if ?a1. a1 IN A /\ f a1 = z /\ g a1 = c then q else p)
                   else ARB` >>
  `(!a. a IN A ==> f a IN B) /\ (!a. a IN A ==> g a IN C)` by fs[Sets_def] >>
  `!a. a IN A ==> h (f a) = k (g a)` by
    (rpt strip_tac >> simp[Abbr `h`, Abbr `k`] >>
     `(?a1. a1 IN A /\ f a1 = f a /\ g a1 = c) <=> g a = c` by metis_tac[] >>
     simp[]) >>
  first_x_assum (qspecl_then [`UNIV`,`h`,`k`] mp_tac) >>
  impl_tac
  >- (simp[Sets_def, FUN_EQ_THM] >> simp[Abbr `h`, Abbr `k`]) >>
  simp[EXISTS_UNIQUE_THM] >> disj1_tac >> rpt strip_tac >>
  `x (g' b) = h b /\ x (f' c) = k c` by
    (rpt (qpat_x_assum `Sets.comp _ _ _ x _ = _` mp_tac) >>
     simp[Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  `h b = p /\ k c = q` by (simp[Abbr `h`, Abbr `k`] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 2.25-c1: over a one-element type the Sets claim fails *)
Theorem fagt_2_25_c1_aux_cex:
  ?(A : unit set) B C D f g f' g'.
    is_pushout Sets (A,B,C,D) (f,g) (f',g') /\ INJ f A B /\
    ~is_pullback Sets (A,B,C,D) (f',g') (f,g)
Proof
  qexistsl_tac [`{}`,`UNIV`,`UNIV`,`UNIV`,`I`,`I`,`I`,`I`] >>
  simp[fagt_2_16_def, fagt_2_22_def, Sets_def, FUN_EQ_THM, EXISTS_UNIQUE_THM] >>
  qexists_tac `UNIV` >> simp[]
QED

(* aux for 2.25-c1: a composite evaluated on nodes and edges *)
Theorem fagt_2_25_c1_aux_comp:
  !X p x h. gmor_comp X p x = h ==>
    (!v. v IN X.V ==> p.fV (x.fV v) = h.fV v) /\
    (!e. e IN X.E ==> p.fE (x.fE e) = h.fE e)
Proof
  rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >>
  simp_tac (srw_ss()) [gmor_comp_def, restrict_def]
QED

(* aux for 2.25-c1: a square that is a pullback on nodes and on edges is one in Graphs *)
Theorem fagt_2_25_c1_aux_gpb:
  !(A : ('a,'b) graph) (B : ('a,'b) graph) (C : ('a,'b) graph) (D : ('a,'b) graph) f g f' g'.
    wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
    is_gmor C D f /\ is_gmor B D g /\ is_gmor A B f' /\ is_gmor A C g' /\
    gmor_comp A g f' = gmor_comp A f g' /\
    (!b c. b IN B.V /\ c IN C.V /\ g.fV b = f.fV c ==>
           ?!a. a IN A.V /\ f'.fV a = b /\ g'.fV a = c) /\
    (!b c. b IN B.E /\ c IN C.E /\ g.fE b = f.fE c ==>
           ?!a. a IN A.E /\ f'.fE a = b /\ g'.fE a = c) ==>
    is_pullback Graphs (A,B,C,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  simp[fagt_2_22_def, Graphs_def] >> rpt strip_tac >>
  `(!v. v IN X.V ==> f.fV (k.fV v) = g.fV (h.fV v)) /\
   (!e. e IN X.E ==> f.fE (k.fE e) = g.fE (h.fE e))` by
    (qpat_x_assum `gmor_comp X f k = _` mp_tac >>
     simp[gmor_comp_def, gmor_component_equality, restrict_def, FUN_EQ_THM] >>
     metis_tac[]) >>
  `(!v. v IN X.V ==> h.fV v IN B.V /\ k.fV v IN C.V) /\
   (!e. e IN X.E ==> h.fE e IN B.E /\ k.fE e IN C.E)` by fs[fagt_2_4_def] >>
  `!v. v IN X.V ==> ?!a. a IN A.V /\ f'.fV a = h.fV v /\ g'.fV a = k.fV v` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `!e. e IN X.E ==> ?!a. a IN A.E /\ f'.fE a = h.fE e /\ g'.fE a = k.fE e` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  rpt (qpat_x_assum `!b c. _ ==> ?!a. _` kall_tac) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [EXISTS_UNIQUE_THM]) >>
  simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (`?xv. !v. v IN X.V ==> xv v IN A.V /\ f'.fV (xv v) = h.fV v /\ g'.fV (xv v) = k.fV v` by
        (simp_tac bool_ss [GSYM SKOLEM_THM, GSYM RIGHT_EXISTS_IMP_THM] >>
         gen_tac >> Cases_on `v IN X.V` >> ASM_REWRITE_TAC [] >>
         qpat_x_assum `!v. v IN X.V ==> (?a. _) /\ _` drule >> strip_tac >>
         qexists_tac `a` >> ASM_REWRITE_TAC []) >>
      `?xe. !e. e IN X.E ==> xe e IN A.E /\ f'.fE (xe e) = h.fE e /\ g'.fE (xe e) = k.fE e` by
        (simp_tac bool_ss [GSYM SKOLEM_THM, GSYM RIGHT_EXISTS_IMP_THM] >>
         gen_tac >> Cases_on `e IN X.E` >> ASM_REWRITE_TAC [] >>
         qpat_x_assum `!e. e IN X.E ==> (?a. _) /\ _` drule >> strip_tac >>
         qexists_tac `a` >> ASM_REWRITE_TAC []) >>
      `!v a a'. v IN X.V /\ a IN A.V /\ a' IN A.V /\ f'.fV a = h.fV v /\ g'.fV a = k.fV v /\
                f'.fV a' = h.fV v /\ g'.fV a' = k.fV v ==> a = a'` by
        (rpt strip_tac >> qpat_x_assum `!v. v IN X.V ==> (?a. _) /\ _` drule >>
         strip_tac >> first_x_assum irule >> ASM_REWRITE_TAC []) >>
      rpt (qpat_x_assum `!v. _ ==> (?a. _) /\ _` kall_tac) >>
      qexists_tac `<| fV := restrict X.V xv ; fE := restrict X.E xe |>` >>
      rpt conj_tac
      >- (`!e. e IN X.E ==> X.s e IN X.V /\ X.t e IN X.V` by metis_tac[fagt_2_1_def] >>
          `!e. e IN A.E ==> A.s e IN A.V /\ A.t e IN A.V` by metis_tac[fagt_2_1_def] >>
          `!e. e IN X.E ==> h.fV (X.s e) = B.s (h.fE e) /\ h.fV (X.t e) = B.t (h.fE e) /\
                            k.fV (X.s e) = C.s (k.fE e) /\ k.fV (X.t e) = C.t (k.fE e)` by
            metis_tac[fagt_2_4_def] >>
          `!e. e IN A.E ==> f'.fV (A.s e) = B.s (f'.fE e) /\ f'.fV (A.t e) = B.t (f'.fE e) /\
                            g'.fV (A.s e) = C.s (g'.fE e) /\ g'.fV (A.t e) = C.t (g'.fE e)` by
            metis_tac[fagt_2_4_def] >>
          rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
          rpt (qpat_x_assum `wf_graph _` kall_tac) >>
          rpt (qpat_x_assum `gmor_comp _ _ _ = _` kall_tac) >>
          simp_tac (srw_ss()) [fagt_2_4_def, restrict_def] >>
          rpt (qpat_x_assum `!v. v IN X.V ==> f.fV _ = _` kall_tac) >>
          rpt (qpat_x_assum `!e. e IN X.E ==> f.fE _ = _` kall_tac) >>
          rpt conj_tac >> rpt strip_tac
          >- metis_tac[]
          >- metis_tac[]
          >- (`X.s e IN X.V` by metis_tac[] >> ASM_REWRITE_TAC [] >>
              qpat_x_assum `!v a a'. _ ==> a = a'` irule >>
              rpt conj_tac >- metis_tac[] >- metis_tac[] >>
              qexists_tac `X.s e` >> metis_tac[])
          >- (`X.t e IN X.V` by metis_tac[] >> ASM_REWRITE_TAC [] >>
              qpat_x_assum `!v a a'. _ ==> a = a'` irule >>
              rpt conj_tac >- metis_tac[] >- metis_tac[] >>
              qexists_tac `X.t e` >> metis_tac[]))
      >- (`(!v. v NOTIN X.V ==> h.fV v = ARB) /\ (!e. e NOTIN X.E ==> h.fE e = ARB)` by
            metis_tac[fagt_2_4_def] >>
          simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, restrict_def,
                               FUN_EQ_THM] >>
          conj_tac >> gen_tac >> COND_CASES_TAC >> metis_tac[])
      >- (`(!v. v NOTIN X.V ==> k.fV v = ARB) /\ (!e. e NOTIN X.E ==> k.fE e = ARB)` by
            metis_tac[fagt_2_4_def] >>
          simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, restrict_def,
                               FUN_EQ_THM] >>
          conj_tac >> gen_tac >> COND_CASES_TAC >> metis_tac[]))
  >- (rpt strip_tac >>
      `(!v. v IN X.V ==> f'.fV (x.fV v) = h.fV v /\ g'.fV (x.fV v) = k.fV v /\
                         f'.fV (x'.fV v) = h.fV v /\ g'.fV (x'.fV v) = k.fV v) /\
       (!e. e IN X.E ==> f'.fE (x.fE e) = h.fE e /\ g'.fE (x.fE e) = k.fE e /\
                         f'.fE (x'.fE e) = h.fE e /\ g'.fE (x'.fE e) = k.fE e)` by
        metis_tac[fagt_2_25_c1_aux_comp] >>
      `(!v. v IN X.V ==> x.fV v IN A.V /\ x'.fV v IN A.V) /\
       (!e. e IN X.E ==> x.fE e IN A.E /\ x'.fE e IN A.E) /\
       (!v. v NOTIN X.V ==> x.fV v = ARB /\ x'.fV v = ARB) /\
       (!e. e NOTIN X.E ==> x.fE e = ARB /\ x'.fE e = ARB)` by metis_tac[fagt_2_4_def] >>
      rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
      rpt (qpat_x_assum `wf_graph _` kall_tac) >>
      rpt (qpat_x_assum `gmor_comp _ _ _ = _` kall_tac) >>
      simp_tac (srw_ss()) [gmor_component_equality, FUN_EQ_THM] >> conj_tac >> gen_tac
      >- (Cases_on `x'' IN X.V` >- metis_tac[] >> metis_tac[])
      >- (Cases_on `x'' IN X.E` >- metis_tac[] >> metis_tac[]))
QED

(* aux for 2.25-c1: a Graphs pullback of typed morphisms is one in Graphs_TG *)
Theorem fagt_2_25_c1_aux_tgpb:
  !TG (A : ('a,'b) graph) tA (B : ('a,'b) graph) tB (C : ('a,'b) graph) tC
      (D : ('a,'b) graph) tD f g f' g'.
    is_pullback Graphs (A,B,C,D) (f,g) (f',g') /\
    is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g /\
    is_typed_gmor TG A tA B tB f' /\ is_typed_gmor TG A tA C tC g' ==>
    is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  fs[Graphs_def] >>
  `is_typed_graph TG A tA /\ is_typed_graph TG B tB /\ is_typed_graph TG C tC /\
   is_typed_graph TG D tD` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  simp[fagt_2_22_def, GraphsTG_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `X` >> fs[] >> rename1 `is_typed_gmor TG Xg tX B tB h` >>
  qpat_x_assum `!X h k. _` (qspecl_then [`Xg`,`h`,`k`] mp_tac) >>
  impl_tac >- fs[fagt_2_6_mor_def] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `x` >> ASM_REWRITE_TAC [] >>
      `(!v. v IN Xg.V ==> f'.fV (x.fV v) = h.fV v) /\
       (!e. e IN Xg.E ==> f'.fE (x.fE e) = h.fE e)` by
        metis_tac[fagt_2_25_c1_aux_comp] >>
      `(!v. v IN Xg.V ==> x.fV v IN A.V) /\ (!e. e IN Xg.E ==> x.fE e IN A.E)` by
        metis_tac[fagt_2_4_def] >>
      `(!v. v IN A.V ==> tB.fV (f'.fV v) = tA.fV v) /\
       (!e. e IN A.E ==> tB.fE (f'.fE e) = tA.fE e) /\
       (!v. v IN Xg.V ==> tB.fV (h.fV v) = tX.fV v) /\
       (!e. e IN Xg.E ==> tB.fE (h.fE e) = tX.fE e)` by metis_tac[fagt_2_6_mor_def] >>
      ASM_REWRITE_TAC [fagt_2_6_mor_def] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> first_x_assum irule >>
      metis_tac[fagt_2_6_mor_def])
QED

(* aux for 2.25-c1: the claim for a pushout that is iso to the constructed one *)
Theorem fagt_2_25_c1_aux_core:
  !(A : ('a,'b) graph) B C D f g f' g' D0 f0 g0 d.
    wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
    gmor_inj A B f /\ is_gmor A C g /\ is_gmor C D f' /\ is_gmor B D g' /\
    gmor_comp A f' g = gmor_comp A g' f /\
    gpo A B C f g D0 f0 g0 /\ gmor_iso D0 D d /\
    gmor_comp C d f0 = f' /\ gmor_comp B d g0 = g' ==>
    is_pullback Graphs (A,B,C,D) (f',g') (f,g)
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor A B f` by fs[fagt_2_4_inj_def] >>
  `po_props A.V B.V C.V f.fV g.fV D0.V f0.fV g0.fV /\
   po_props A.E B.E C.E f.fE g.fE D0.E f0.fE g0.fE`
    by metis_tac[fagt_2_17_aux_gprops] >>
  `is_gmor C D0 f0 /\ is_gmor B D0 g0` by fs[gpo_def] >>
  `(!c. c IN C.V ==> f'.fV c = d.fV (f0.fV c)) /\
   (!c. c IN C.E ==> f'.fE c = d.fE (f0.fE c)) /\
   (!b. b IN B.V ==> g'.fV b = d.fV (g0.fV b)) /\
   (!b. b IN B.E ==> g'.fE b = d.fE (g0.fE b))`
    by (rpt (qpat_x_assum `gmor_comp _ d _ = _` (SUBST_ALL_TAC o SYM)) >>
        simp[gmor_comp_def, restrict_def]) >>
  `(!x y. x IN D0.V /\ y IN D0.V /\ d.fV x = d.fV y ==> x = y) /\
   (!x y. x IN D0.E /\ y IN D0.E /\ d.fE x = d.fE y ==> x = y)`
    by fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  `(!c. c IN C.V ==> f0.fV c IN D0.V) /\ (!c. c IN C.E ==> f0.fE c IN D0.E) /\
   (!b. b IN B.V ==> g0.fV b IN D0.V) /\ (!b. b IN B.E ==> g0.fE b IN D0.E)`
    by fs[fagt_2_4_def] >>
  `(!a1 a2. a1 IN A.V /\ a2 IN A.V /\ f.fV a1 = f.fV a2 ==> a1 = a2) /\
   (!a1 a2. a1 IN A.E /\ a2 IN A.E /\ f.fE a1 = f.fE a2 ==> a1 = a2)`
    by fs[fagt_2_4_inj_def] >>
  `!b c. b IN B.V /\ c IN C.V /\ g0.fV b = f0.fV c ==>
         ?!a. a IN A.V /\ f.fV a = b /\ g.fV a = c` by
    (qpat_x_assum `po_props A.V _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [po_props_def]) >>
     qpat_x_assum `_ ==> !b c. _ ==> ?!a. _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  `!b c. b IN B.E /\ c IN C.E /\ g0.fE b = f0.fE c ==>
         ?!a. a IN A.E /\ f.fE a = b /\ g.fE a = c` by
    (qpat_x_assum `po_props A.E _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [po_props_def]) >>
     qpat_x_assum `_ ==> !b c. _ ==> ?!a. _` mp_tac >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  rpt (qpat_x_assum `po_props _ _ _ _ _ _ _ _` kall_tac) >>
  irule fagt_2_25_c1_aux_gpb >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> TRY (first_assum (ACCEPT_TAC o SYM)) >>
  rpt strip_tac >>
  FIRST [qpat_x_assum `!b c. b IN B.E /\ _ ==> _` irule >> metis_tac[],
         qpat_x_assum `!b c. b IN B.V /\ _ ==> _` irule >> metis_tac[]]
QED

(* aux for 2.25-c1: Graphs case, f injective *)
Theorem fagt_2_25_c1_aux_graphs:
  !(A : ('v,'e) graph) B C D f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (A,B,C,D) (f,g) (f',g') /\ gmor_inj A B f ==>
    is_pullback Graphs (A,B,C,D) (f',g') (f,g)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_gmor A B f /\ is_gmor A C g /\ is_gmor C D f' /\ is_gmor B D g' /\
   gmor_comp A f' g = gmor_comp A g' f` by fs[fagt_2_16_def, Graphs_def] >>
  `?D0 f0 g0. gpo A B C f g D0 f0 g0` by metis_tac[fagt_2_17_aux_gex] >>
  `is_pushout Graphs (A,B,C,D0) (f,g) (f0,g0)`
    by metis_tac[fagt_2_17_aux_graphs] >>
  `wf_graph D0` by fs[gpo_def] >>
  qspecl_then [`Graphs`,`A`,`B`,`C`,`D0`,`D`,`f`,`g`,`f0`,`g0`,`f'`,`g'`]
    mp_tac (CONJUNCT1 fagt_2_20) >>
  simp[fagt_2_12_c2] >> strip_tac >>
  `gmor_iso D0 D d` by metis_tac[fagt_2_15] >>
  irule fagt_2_25_c1_aux_core >> simp[] >>
  qexistsl_tac [`D0`,`d`,`f0`,`g0`] >> fs[Graphs_def]
QED

(* aux for 2.25-c1: Graphs_TG case, f injective *)
Theorem fagt_2_25_c1_aux_graphs_tg:
  !(TG : ('v,'e) graph) (A : ('v,'e) graph) tA B tB C tC D tD f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\
    gmor_inj A B f ==>
    is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f',g') (f,g)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_typed_graph TG D tD /\
   is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG A tA C tC g /\
   is_typed_gmor TG C tC D tD f' /\ is_typed_gmor TG B tB D tD g' /\
   gmor_comp A f' g = gmor_comp A g' f`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  `is_gmor A B f /\ is_gmor A C g /\ is_gmor C D f' /\ is_gmor B D g'`
    by fs[fagt_2_6_mor_def] >>
  `?D0 f0 g0. gpo A B C f g D0 f0 g0` by metis_tac[fagt_2_17_aux_gex] >>
  qabbrev_tac `tD0 = gmed B C D0 f0 g0 tC tB` >>
  `is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D0,tD0)) (f,g) (f0,g0)`
    by (qunabbrev_tac `tD0` >> irule fagt_2_17_aux_tgpo >> simp[]) >>
  `wf_graph D0 /\ is_typed_graph TG D0 tD0`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  qspecl_then [`GraphsTG TG`,`(A,tA)`,`(B,tB)`,`(C,tC)`,`(D0,tD0)`,`(D,tD)`,
               `f`,`g`,`f0`,`g0`,`f'`,`g'`]
    mp_tac (CONJUNCT1 fagt_2_20) >>
  simp[fagt_2_12_c3] >> strip_tac >>
  `gmor_iso D0 D d` by metis_tac[fagt_2_15] >>
  irule fagt_2_25_c1_aux_tgpb >> simp[] >>
  irule fagt_2_25_c1_aux_core >> simp[] >>
  qexistsl_tac [`D0`,`d`,`f0`,`g0`] >> fs[GraphsTG_def]
QED

(* Claim 2.25-c1 p34 l34 | deps: Def 2.16, Fact 2.17, Def 2.22, Fact 2.23, Fact 2.15, Fact 2.20 | proof: own *)
Theorem fagt_2_25_c1:
  ((?p q : 'a. p <> q) ==>
   !(A : 'a set) B C D (f : 'a -> 'a) g f' g'.
     is_pushout Sets (A,B,C,D) (f,g) (f',g') /\ (INJ f A B \/ INJ g A C) ==>
     is_pullback Sets (A,B,C,D) (f',g') (f,g)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(A : ('v,'e) graph) B C D f g f' g'.
     is_pushout Graphs (A,B,C,D) (f,g) (f',g') /\
     (gmor_inj A B f \/ gmor_inj A C g) ==>
     is_pullback Graphs (A,B,C,D) (f',g') (f,g)) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('v,'e) graph) (A : ('v,'e) graph) tA B tB C tC D tD f g f' g'.
     wf_graph TG /\
     is_pushout (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\
     (gmor_inj A B f \/ gmor_inj A C g) ==>
     is_pullback (GraphsTG TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f',g') (f,g))
Proof
  rpt conj_tac >> rpt strip_tac
  >- (irule fagt_2_25_c1_aux_sets >> fs[INJ_DEF] >> metis_tac[])
  >- (irule fagt_2_25_c1_aux_pb_swap >> irule fagt_2_25_c1_aux_sets >>
      imp_res_tac fagt_2_25_c1_aux_po_swap >> fs[INJ_DEF] >> metis_tac[])
  >- (irule fagt_2_25_c1_aux_graphs >> simp[])
  >- (irule fagt_2_25_c1_aux_pb_swap >> irule fagt_2_25_c1_aux_graphs >>
      imp_res_tac fagt_2_25_c1_aux_po_swap >> simp[])
  >- (irule fagt_2_25_c1_aux_graphs_tg >> simp[])
  >- (irule fagt_2_25_c1_aux_pb_swap >> irule fagt_2_25_c1_aux_graphs_tg >>
      imp_res_tac fagt_2_25_c1_aux_po_swap >> simp[])
QED
