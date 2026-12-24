Theory hlr4_6t

Ancestors hlr4_4 hlr4_1 hlr4_1b hlr4_26c1 hlr4_15c3 graph3_18 graph2_3b graph2_3 graph2_2b graph2_2 graph2_1 catA_1b catA_1 pred_set

(* aux for 4.6: a VK square with the legs swapped *)
Theorem fagt_4_6_aux_1:
  !(C : ('o,'m) cat) A B Cc D m f g n.
    is_category C /\ is_van_kampen_square C A B Cc D m f g n ==>
    is_van_kampen_square C A Cc B D f m n g
Proof
  rpt gen_tac >> strip_tac >> pop_assum mp_tac >>
  rw[fagt_4_1_def] >> metis_tac[fagt_4_26_c1]
QED

(* aux for 4.6: Sets is adhesive *)
Theorem fagt_4_6_aux_2:
  INFINITE univ(:'a) ==> is_adhesive_category (Sets : ('a -> 'a, 'a set) cat)
Proof
  strip_tac >> rewrite_tac[fagt_4_5_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> metis_tac[spo_exists, spo_sets_pushout])
  >- (rpt gen_tac >> strip_tac >> metis_tac[pb_exists_p, pb_sets_pb])
  >> rpt gen_tac >> strip_tac
  >- (irule fagt_4_2 >> asm_rewrite_tac[])
  >> irule fagt_4_6_aux_1 >> rewrite_tac[fagt_2_12_c1] >>
  irule fagt_4_2 >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_26_c1, fagt_2_12_c1]
QED

(* aux for 4.6: the components of a graph morphism are maps of sets *)
Theorem fagt_4_6_aux_3:
  !(G : ('e,'v) graph) (H : ('e,'v) graph) f.
    is_gmor G H f ==>
    f.fV IN Sets.hom G.V H.V /\ f.fE IN Sets.hom G.E H.E
Proof
  simp[fagt_2_4_def, Sets_def]
QED

(* aux for 4.6: the components of a graph isomorphism are bijections *)
Theorem fagt_4_6_aux_4:
  !(G : ('e,'v) graph) (H : ('e,'v) graph) d.
    gmor_iso G H d ==> BIJ d.fV G.V H.V /\ BIJ d.fE G.E H.E
Proof
  rw[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def, fagt_2_4_def,
     BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED

(* aux for 4.6: composites in Graphs agree iff they agree on nodes and on edges *)
Theorem fagt_4_6_aux_5:
  !(X : ('e,'v) graph) q p
     q' p' Y Z Y' Z' Ye Ze Ye' Ze'.
    gmor_comp X q p = gmor_comp X q' p' <=>
    Sets.comp X.V Y Z q.fV p.fV = Sets.comp X.V Y' Z' q'.fV p'.fV /\
    Sets.comp X.E Ye Ze q.fE p.fE = Sets.comp X.E Ye' Ze' q'.fE p'.fE
Proof
  simp[gmor_comp_def, restrict_def, Sets_def, gmor_component_equality]
QED

(* aux for 4.6: a set that is in bijection with the constructed pullback *)
Theorem fagt_4_6_aux_6:
  !(p : 'a # 'a -> 'a) A B C f g f' g' d.
    pb_inj p /\
    (!a. a IN A ==> d a IN pb_set p C B f g) /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ d a1 = d a2 ==> a1 = a2) /\
    (!z. z IN pb_set p C B f g ==> ?a. a IN A /\ d a = z) /\
    (!a. a IN A ==> pb_pr2 p (pb_set p C B f g) (d a) = f' a /\
                    pb_pr1 p (pb_set p C B f g) (d a) = g' a) ==>
    !b c. b IN B /\ c IN C /\ g b = f c ==>
          ?!a. a IN A /\ f' a = b /\ g' a = c
Proof
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (`p (c,b) IN pb_set p C B f g /\
       pb_pr1 p (pb_set p C B f g) (p (c,b)) = c /\
       pb_pr2 p (pb_set p C B f g) (p (c,b)) = b` by metis_tac[pb_pr_p] >>
      metis_tac[])
  >> rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
  `d a IN pb_set p C B f g /\ d a' IN pb_set p C B f g` by metis_tac[] >>
  metis_tac[pb_set_mem]
QED

(* aux for 4.6: a pullback in Graphs is one on nodes and on edges *)
Theorem fagt_4_6_aux_7:
  !(A : ('e,'v) graph) B C D f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pullback Graphs (A,B,C,D) (f,g) (f',g') ==>
    is_pullback Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pullback Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE)
Proof
  rpt gen_tac >> strip_tac >>
  `?pv : 'v # 'v -> 'v. pb_inj pv` by metis_tac[pb_exists_p] >>
  `?pe : 'e # 'e -> 'e. pb_inj pe` by metis_tac[pb_exists_p] >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_gmor C D f /\ is_gmor B D g /\ is_gmor A B f' /\ is_gmor A C g' /\
   gmor_comp A g f' = gmor_comp A f g'` by
    fs[fagt_2_22_def, Graphs_def] >>
  qabbrev_tac `P = pgraph pv pe C B f g` >>
  `is_pullback Graphs (P,B,C,D) (f,g)
     (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)` by
    (qunabbrev_tac `P` >> irule pg_pullback >> asm_rewrite_tac[]) >>
  `wf_graph P` by (qunabbrev_tac `P` >> metis_tac[pg_graph]) >>
  qspecl_then [`Graphs`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`pgpr2 pv pe C B f g`,
               `pgpr1 pv pe C B f g`,`f'`,`g'`] mp_tac (cj 1 fagt_2_27) >>
  asm_rewrite_tac[fagt_2_12_c2] >> strip_tac >>
  `gmor_iso A P d` by metis_tac[fagt_2_15_aux_18] >>
  `gmor_comp A (pgpr2 pv pe C B f g) d = f' /\
   gmor_comp A (pgpr1 pv pe C B f g) d = g'` by fs[Graphs_def] >>
  `(!v. v IN A.V ==>
        pb_pr2 pv (pb_set pv C.V B.V f.fV g.fV) (d.fV v) = f'.fV v /\
        pb_pr1 pv (pb_set pv C.V B.V f.fV g.fV) (d.fV v) = g'.fV v) /\
   (!e. e IN A.E ==>
        pb_pr2 pe (pb_set pe C.E B.E f.fE g.fE) (d.fE e) = f'.fE e /\
        pb_pr1 pe (pb_set pe C.E B.E f.fE g.fE) (d.fE e) = g'.fE e)` by
    (imp_res_tac fagt_2_25_c1_aux_comp >> fs[pgpr1_def, pgpr2_def]) >>
  `P.V = pb_set pv C.V B.V f.fV g.fV /\ P.E = pb_set pe C.E B.E f.fE g.fE` by
    simp[Abbr `P`, pgraph_def] >>
  `BIJ d.fV A.V P.V /\ BIJ d.fE A.E P.E` by metis_tac[fagt_4_6_aux_4] >>
  `f.fV IN Sets.hom C.V D.V /\ f.fE IN Sets.hom C.E D.E /\
   g.fV IN Sets.hom B.V D.V /\ g.fE IN Sets.hom B.E D.E /\
   f'.fV IN Sets.hom A.V B.V /\ f'.fE IN Sets.hom A.E B.E /\
   g'.fV IN Sets.hom A.V C.V /\ g'.fE IN Sets.hom A.E C.E` by
    metis_tac[fagt_4_6_aux_3] >>
  `(!a. a IN A.V ==> g.fV (f'.fV a) = f.fV (g'.fV a)) /\
   (!a. a IN A.E ==> g.fE (f'.fE a) = f.fE (g'.fE a))` by
    (imp_res_tac fagt_2_25_c1_aux_comp >>
     fs[gmor_comp_def, restrict_def]) >>
  conj_tac >> irule fagt_4_2_aux_pb_mk >> asm_rewrite_tac[]
  >- (qspecl_then [`pv`,`A.V`,`B.V`,`C.V`,`f.fV`,`g.fV`,`f'.fV`,`g'.fV`,`d.fV`]
        mp_tac fagt_4_6_aux_6 >>
      impl_tac >- (rfs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]) >>
      disch_then ACCEPT_TAC)
  >> qspecl_then [`pe`,`A.E`,`B.E`,`C.E`,`f.fE`,`g.fE`,`f'.fE`,`g'.fE`,`d.fE`]
       mp_tac fagt_4_6_aux_6 >>
  impl_tac >- (rfs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

(* aux for 4.6: composites of components *)
Theorem fagt_4_6_aux_8:
  !(X : ('e,'v) graph) q p q' p'.
    gmor_comp X q p = gmor_comp X q' p' ==>
    (!Y Z Y' Z'. Sets.comp X.V Y Z q.fV p.fV = Sets.comp X.V Y' Z' q'.fV p'.fV) /\
    (!Y Z Y' Z'. Sets.comp X.E Y Z q.fE p.fE = Sets.comp X.E Y' Z' q'.fE p'.fE)
Proof
  simp[gmor_comp_def, restrict_def, Sets_def, gmor_component_equality]
QED

(* aux for 4.6: a pushout in Graphs is one on nodes and on edges *)
Theorem fagt_4_6_aux_9:
  !(A : ('e,'v) graph) B C D f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (A,B,C,D) (f,g) (f',g') ==>
    is_pushout Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pushout Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
   is_gmor A B f /\ is_gmor A C g` by fs[fagt_2_16_def, Graphs_def] >>
  `?D0 f0 g0 d. gpo A B C f g D0 f0 g0 /\ gmor_iso D0 D d /\
                gmor_comp C d f0 = f' /\ gmor_comp B d g0 = g'` by
    metis_tac[fagt_3_18_aux_gpo] >>
  `f.fV IN Sets.hom A.V B.V /\ f.fE IN Sets.hom A.E B.E /\
   g.fV IN Sets.hom A.V C.V /\ g.fE IN Sets.hom A.E C.E` by
    metis_tac[fagt_4_6_aux_3] >>
  `is_pushout Sets (A.V,B.V,C.V,D0.V) (f.fV,g.fV) (f0.fV,g0.fV) /\
   is_pushout Sets (A.E,B.E,C.E,D0.E) (f.fE,g.fE) (f0.fE,g0.fE)` by
    (fs[gpo_def] >> metis_tac[spo_sets_pushout]) >>
  `is_gmor D0 D d` by fs[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  `iso Sets D0.V D.V d.fV /\ iso Sets D0.E D.E d.fE` by
    (rewrite_tac[fagt_2_15_aux_3] >>
     metis_tac[fagt_4_6_aux_3, fagt_4_6_aux_4]) >>
  `Sets.comp C.V D0.V D.V d.fV f0.fV = f'.fV /\
   Sets.comp B.V D0.V D.V d.fV g0.fV = g'.fV /\
   Sets.comp C.E D0.E D.E d.fE f0.fE = f'.fE /\
   Sets.comp B.E D0.E D.E d.fE g0.fE = g'.fE` by
    (rpt (qpat_x_assum `gmor_comp _ _ _ = _` (SUBST1_TAC o SYM)) >>
     simp[gmor_comp_def, restrict_def, Sets_def]) >>
  metis_tac[cj 2 fagt_A_18_c1, fagt_2_12_c1]
QED

(* aux for 4.6: a square of graphs that is a pushout on nodes and on edges *)
Theorem fagt_4_6_aux_10:
  !(A : ('e,'v) graph) B C D f g f' g'.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    wf_graph A /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
    is_gmor A B f /\ is_gmor A C g /\ is_gmor C D f' /\ is_gmor B D g' /\
    gmor_comp A f' g = gmor_comp A g' f /\
    is_pushout Sets (A.V,B.V,C.V,D.V) (f.fV,g.fV) (f'.fV,g'.fV) /\
    is_pushout Sets (A.E,B.E,C.E,D.E) (f.fE,g.fE) (f'.fE,g'.fE) ==>
    is_pushout Graphs (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  `?D0 f0 g0. gpo A B C f g D0 f0 g0` by metis_tac[fagt_2_17_aux_gex] >>
  `is_pushout Graphs (A,B,C,D0) (f,g) (f0,g0)` by
    metis_tac[fagt_2_17_aux_graphs] >>
  `wf_graph D0` by fs[gpo_def] >>
  qspecl_then [`Graphs`,`A`,`B`,`C`,`D0`,`f`,`g`,`f0`,`g0`,`D`,`g'`,`f'`]
    mp_tac fagt_2_20_aux_2 >>
  impl_tac >- (asm_rewrite_tac[] >> simp[Graphs_def]) >>
  strip_tac >>
  `is_gmor D0 D x /\ gmor_comp B x g0 = g' /\ gmor_comp C x f0 = f'` by
    fs[Graphs_def] >>
  `f.fV IN Sets.hom A.V B.V /\ f.fE IN Sets.hom A.E B.E /\
   g.fV IN Sets.hom A.V C.V /\ g.fE IN Sets.hom A.E C.E /\
   x.fV IN Sets.hom D0.V D.V /\ x.fE IN Sets.hom D0.E D.E` by
    metis_tac[fagt_4_6_aux_3] >>
  `is_pushout Sets (A.V,B.V,C.V,D0.V) (f.fV,g.fV) (f0.fV,g0.fV) /\
   is_pushout Sets (A.E,B.E,C.E,D0.E) (f.fE,g.fE) (f0.fE,g0.fE)` by
    (fs[gpo_def] >> metis_tac[spo_sets_pushout]) >>
  `Sets.comp C.V D0.V D.V x.fV f0.fV = f'.fV /\
   Sets.comp B.V D0.V D.V x.fV g0.fV = g'.fV /\
   Sets.comp C.E D0.E D.E x.fE f0.fE = f'.fE /\
   Sets.comp B.E D0.E D.E x.fE g0.fE = g'.fE` by
    (rpt (qpat_x_assum `gmor_comp _ _ _ = _` (SUBST1_TAC o SYM)) >>
     simp[gmor_comp_def, restrict_def, Sets_def]) >>
  `iso Sets D0.V D.V x.fV` by
    (qspecl_then [`Sets`,`A.V`,`B.V`,`C.V`,`D0.V`,`D.V`,`f.fV`,`g.fV`,
                  `f0.fV`,`g0.fV`,`f'.fV`,`g'.fV`] mp_tac (cj 1 fagt_A_18_c1) >>
     asm_rewrite_tac[fagt_2_12_c1] >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
     `x' = x.fV` suffices_by (disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     qspecl_then [`Sets`,`A.V`,`B.V`,`C.V`,`D0.V`,`f.fV`,`g.fV`,`f0.fV`,
                  `g0.fV`,`D.V`,`x'`,`x.fV`] mp_tac fagt_2_20_aux_1 >>
     asm_rewrite_tac[fagt_2_12_c1] >> disch_then irule >> simp[Sets_def]) >>
  `iso Sets D0.E D.E x.fE` by
    (qspecl_then [`Sets`,`A.E`,`B.E`,`C.E`,`D0.E`,`D.E`,`f.fE`,`g.fE`,
                  `f0.fE`,`g0.fE`,`f'.fE`,`g'.fE`] mp_tac (cj 1 fagt_A_18_c1) >>
     asm_rewrite_tac[fagt_2_12_c1] >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
     `x' = x.fE` suffices_by (disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     qspecl_then [`Sets`,`A.E`,`B.E`,`C.E`,`D0.E`,`f.fE`,`g.fE`,`f0.fE`,
                  `g0.fE`,`D.E`,`x'`,`x.fE`] mp_tac fagt_2_20_aux_1 >>
     asm_rewrite_tac[fagt_2_12_c1] >> disch_then irule >> simp[Sets_def]) >>
  `gmor_iso D0 D x` by
    (fs[fagt_2_15_aux_3, BIJ_DEF, INJ_DEF, SURJ_DEF] >>
     simp[fagt_2_4_iso_def, fagt_2_4_inj_def, fagt_2_4_surj_def] >>
     metis_tac[]) >>
  `iso Graphs D0 D x` by metis_tac[fagt_2_15_aux_18] >>
  qspecl_then [`Graphs`,`A`,`B`,`C`,`D0`,`D`,`f`,`g`,`f0`,`g0`,`x`]
    mp_tac (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_2_12_c2] >>
  `Graphs.comp C D0 D x f0 = f' /\ Graphs.comp B D0 D x g0 = g'` by
    fs[Graphs_def] >>
  asm_rewrite_tac[]
QED

(* aux for 4.6: pushouts along injective morphisms in Graphs are VK squares *)
Theorem fagt_4_6_aux_11:
  !(A : ('e,'v) graph) B Cc D m f n g.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    is_pushout Graphs (A,B,Cc,D) (m,f) (n,g) /\ gmor_inj A B m ==>
    is_van_kampen_square Graphs A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout Sets (A.V,B.V,Cc.V,D.V) (m.fV,f.fV) (n.fV,g.fV) /\
   is_pushout Sets (A.E,B.E,Cc.E,D.E) (m.fE,f.fE) (n.fE,g.fE)` by
    metis_tac[fagt_4_6_aux_9] >>
  `mono Sets A.V B.V m.fV /\ mono Sets A.E B.E m.fE` by
    (fs[fagt_2_4_inj_def] >> imp_res_tac fagt_4_6_aux_3 >>
     asm_rewrite_tac[fagt_2_15_aux_1] >> simp[INJ_DEF] >>
     fs[fagt_2_4_def]) >>
  `is_van_kampen_square Sets A.V B.V Cc.V D.V m.fV f.fV g.fV n.fV /\
   is_van_kampen_square Sets A.E B.E Cc.E D.E m.fE f.fE g.fE n.fE` by
    (conj_tac >> irule fagt_4_2 >> asm_rewrite_tac[]) >>
  rewrite_tac[fagt_4_1_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph Cc /\ wf_graph D /\
   wf_graph A' /\ wf_graph B' /\ wf_graph Cc' /\ wf_graph D' /\
   is_gmor A B m /\ is_gmor A Cc f /\ is_gmor Cc D n /\ is_gmor B D g /\
   is_gmor A' A a /\ is_gmor B' B b /\ is_gmor Cc' Cc c /\ is_gmor D' D d /\
   is_gmor A' B' m' /\ is_gmor A' Cc' f' /\ is_gmor B' D' g' /\
   is_gmor Cc' D' n'` by fs[Graphs_def, fagt_2_16_def] >>
  `gmor_comp A' f a = gmor_comp A' c f' /\
   gmor_comp A' m a = gmor_comp A' b m' /\
   gmor_comp A' g' m' = gmor_comp A' n' f' /\
   gmor_comp Cc' d n' = gmor_comp Cc' n c /\
   gmor_comp B' d g' = gmor_comp B' g b /\
   gmor_comp A g m = gmor_comp A n f` by fs[Graphs_def] >>
  `is_pullback Sets (A'.V,Cc'.V,A.V,Cc.V) (f.fV,c.fV) (f'.fV,a.fV) /\
   is_pullback Sets (A'.E,Cc'.E,A.E,Cc.E) (f.fE,c.fE) (f'.fE,a.fE) /\
   is_pullback Sets (A'.V,B'.V,A.V,B.V) (m.fV,b.fV) (m'.fV,a.fV) /\
   is_pullback Sets (A'.E,B'.E,A.E,B.E) (m.fE,b.fE) (m'.fE,a.fE)` by
    metis_tac[fagt_4_6_aux_7] >>
  qpat_x_assum `is_van_kampen_square Sets A.V _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then [`A'.V`,`B'.V`,`Cc'.V`,`D'.V`,`a.fV`,`b.fV`,`c.fV`,
    `d.fV`,`m'.fV`,`f'.fV`,`g'.fV`,`n'.fV`] mp_tac) >>
  impl_tac
  >- (imp_res_tac fagt_4_6_aux_3 >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >>
      TRY (simp_tac (srw_ss()) [Sets_def] >> NO_TAC) >>
      TRY (irule (cj 1 fagt_4_6_aux_8) >> first_assum ACCEPT_TAC) >>
      irule (cj 2 fagt_4_6_aux_8) >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `is_van_kampen_square Sets A.E _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then [`A'.E`,`B'.E`,`Cc'.E`,`D'.E`,`a.fE`,`b.fE`,`c.fE`,
    `d.fE`,`m'.fE`,`f'.fE`,`g'.fE`,`n'.fE`] mp_tac) >>
  impl_tac
  >- (imp_res_tac fagt_4_6_aux_3 >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >>
      TRY (simp_tac (srw_ss()) [Sets_def] >> NO_TAC) >>
      TRY (irule (cj 1 fagt_4_6_aux_8) >> first_assum ACCEPT_TAC) >>
      irule (cj 2 fagt_4_6_aux_8) >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  eq_tac >> strip_tac
  >- (`is_pushout Sets (A'.V,B'.V,Cc'.V,D'.V) (m'.fV,f'.fV) (n'.fV,g'.fV) /\
       is_pushout Sets (A'.E,B'.E,Cc'.E,D'.E) (m'.fE,f'.fE) (n'.fE,g'.fE)` by
        metis_tac[fagt_4_6_aux_9] >>
      qpat_x_assum `is_pushout Sets (A'.V,_,_,_) _ _ <=> _`
        (fn th => qpat_x_assum `is_pushout Sets (A'.V,_,_,_) _ _`
                    (strip_assume_tac o EQ_MP th)) >>
      qpat_x_assum `is_pushout Sets (A'.E,_,_,_) _ _ <=> _`
        (fn th => qpat_x_assum `is_pushout Sets (A'.E,_,_,_) _ _`
                    (strip_assume_tac o EQ_MP th)) >>
      map_every (fn q => qpat_x_assum q
                   (assume_tac o MATCH_MP fagt_4_2_aux_pb_cond))
        [`is_pullback Sets (Cc'.V,_,_,_) _ _`,
         `is_pullback Sets (Cc'.E,_,_,_) _ _`,
         `is_pullback Sets (B'.V,_,_,_) _ _`,
         `is_pullback Sets (B'.E,_,_,_) _ _`] >>
      conj_tac >> irule fagt_2_25_c1_aux_gpb >> rpt conj_tac >>
      first_assum ACCEPT_TAC)
  >> `is_pullback Sets (Cc'.V,D'.V,Cc.V,D.V) (n.fV,d.fV) (n'.fV,c.fV) /\
      is_pullback Sets (Cc'.E,D'.E,Cc.E,D.E) (n.fE,d.fE) (n'.fE,c.fE) /\
      is_pullback Sets (B'.V,D'.V,B.V,D.V) (g.fV,d.fV) (g'.fV,b.fV) /\
      is_pullback Sets (B'.E,D'.E,B.E,D.E) (g.fE,d.fE) (g'.fE,b.fE)` by
       metis_tac[fagt_4_6_aux_7] >>
  irule fagt_4_6_aux_10 >> asm_rewrite_tac[]
QED

(* aux for 4.6: Graphs is adhesive *)
Theorem fagt_4_6_aux_12:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)
Proof
  strip_tac >> rewrite_tac[fagt_4_5_def] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> fs[Graphs_def] >>
      metis_tac[fagt_2_17_aux_gex, fagt_2_17_aux_graphs, Graphs_def])
  >- (rpt gen_tac >> strip_tac >> fs[Graphs_def] >>
      metis_tac[pb_exists_p, pg_pullback, Graphs_def])
  >> rpt gen_tac >> strip_tac >>
  `wf_graph A /\ wf_graph B /\ wf_graph Cc` by fs[fagt_2_16_def, Graphs_def]
  >- (irule fagt_4_6_aux_11 >> asm_rewrite_tac[] >>
      metis_tac[fagt_2_15_aux_16])
  >> irule fagt_4_6_aux_1 >> rewrite_tac[fagt_2_12_c2] >>
  irule fagt_4_6_aux_11 >> asm_rewrite_tac[] >>
  metis_tac[fagt_2_15_aux_16, fagt_4_26_c1, fagt_2_12_c2]
QED
