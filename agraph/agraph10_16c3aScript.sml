Theory agraph10_16c3a

Ancestors agraph10_13 agraph8_9c2 agraph9_8 agraph9_2 agraph9_1 agraph8_10 agraph8_7 agraph9_12 agraph9_11 agraph9_9 agraph4_11c8 agraph8_16 catA_28c3 agraph9_6u1 agraph9_6u1a agraph9_23 agraph12_2c3 agraph9_20 hlr5_25 agraph8_12 agraph8_8 agraph8_6 agraph8_4 agraph8_1 algB_11c1 algB_8 catA_1b catA_1 pred_set pair

(* aux for 10.16-c3: the class E'_2 of Constr 9.22-u2, pairs with one codomain jointly surjective on graph nodes and all kinds of edges *)
Definition agE2p_def:
  agE2p SIG Sd zc TG =
    {(e1,e2) |
       e1 IN (AGraphs_ATG SIG Sd zc TG).hom (FST e1) (SND (SND e1)) /\
       e2 IN (AGraphs_ATG SIG Sd zc TG).hom (FST e2) (SND (SND e2)) /\
       SND (SND e1) = SND (SND e2) /\
       f923_jsurj (FST (FST (FST e1))) (FST (FST (FST e2))) (FST (FST (SND (SND e1))))
         (FST (FST (SND e1))) (FST (FST (SND e2)))}
End

(* aux for 10.16-c3: the union of the images of p1 and p2 in G3, with all data nodes of G3 *)
Definition c1016_jimg_def:
  c1016_jimg (G1 : ('eea1,'eg1,'ena1,'vd1,'vg1) egraph) (G2 : ('eea2,'eg2,'ena2,'vd2,'vg2) egraph)
             (G3 : ('eea,'eg,'ena,'vd,'vg) egraph) p1 p2 =
    G3 with <| VG := IMAGE p1.fVG G1.VG UNION IMAGE p2.fVG G2.VG ;
               EG := IMAGE p1.fEG G1.EG UNION IMAGE p2.fEG G2.EG ;
               ENA := IMAGE p1.fENA G1.ENA UNION IMAGE p2.fENA G2.ENA ;
               EEA := IMAGE p1.fEEA G1.EEA UNION IMAGE p2.fEEA G2.EEA |>
End

(* aux for 10.16-c3: the inclusion of a subgraph with the same data *)
Definition c1016_jm_def:
  c1016_jm (J : ('eea,'eg,'ena,'vd,'vg) egraph) (D : ('vd,'o,'s) alg) =
    (egmor_id J, (\s x. if x IN D.carrier s then x else ARB))
End

(* aux for 10.16-c3: the joint image is an attributed graph *)
Theorem fagt_10_16_c3_aux_jobj:
  !SIG Sd G1 D1 G2 D2 G3 D3 p1 h1 p2 h2.
    is_attr_gmor SIG Sd G1 D1 G3 D3 p1 h1 /\ is_attr_gmor SIG Sd G2 D2 G3 D3 p2 h2 ==>
    is_attr_graph SIG Sd (c1016_jimg G1 G2 G3 p1 p2) D3
Proof
  rw[fagt_8_4_mor_def] >> fs[fagt_8_4_def, fagt_8_1_def, fagt_8_1_egmor_def, c1016_jimg_def] >>
  rw[] >> fs[PULL_EXISTS] >> metis_tac[]
QED

(* aux for 10.16-c3: a morphism into G3 with image in a subgraph J is a morphism into J *)
Theorem fagt_10_16_c3_aux_je:
  !SIG Sd G1 D1 G3 D3 p1 h1 (J : ('eea,'eg,'ena,'vd,'vg) egraph).
    is_attr_gmor SIG Sd G1 D1 G3 D3 p1 h1 /\ is_attr_graph SIG Sd J D3 /\
    J.VD = G3.VD /\ J.sourceG = G3.sourceG /\ J.targetG = G3.targetG /\
    J.sourceNA = G3.sourceNA /\ J.targetNA = G3.targetNA /\
    J.sourceEA = G3.sourceEA /\ J.targetEA = G3.targetEA /\
    IMAGE p1.fVG G1.VG SUBSET J.VG /\ IMAGE p1.fEG G1.EG SUBSET J.EG /\
    IMAGE p1.fENA G1.ENA SUBSET J.ENA /\ IMAGE p1.fEEA G1.EEA SUBSET J.EEA ==>
    is_attr_gmor SIG Sd G1 D1 J D3 p1 h1
Proof
  rw[fagt_8_4_mor_def, fagt_8_1_egmor_def] >> fs[SUBSET_DEF, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 10.16-c3: the inclusion of the subgraph J into G3 *)
Theorem fagt_10_16_c3_aux_jm:
  !SIG Sd (J : ('eea,'eg,'ena,'vd,'vg) egraph) D3 G3.
    is_attr_graph SIG Sd J D3 /\ is_attr_graph SIG Sd G3 D3 /\
    J.VD = G3.VD /\ J.sourceG = G3.sourceG /\ J.targetG = G3.targetG /\
    J.sourceNA = G3.sourceNA /\ J.targetNA = G3.targetNA /\
    J.sourceEA = G3.sourceEA /\ J.targetEA = G3.targetEA /\
    J.VG SUBSET G3.VG /\ J.EG SUBSET G3.EG /\ J.ENA SUBSET G3.ENA /\ J.EEA SUBSET G3.EEA ==>
    is_attr_gmor SIG Sd J D3 G3 D3 (FST (c1016_jm J D3)) (SND (c1016_jm J D3))
Proof
  rw[fagt_8_4_mor_def, c1016_jm_def] >>
  TRY (irule fagt_B_11_c1_aux_7 >> fs[fagt_8_4_def] >> NO_TAC) >>
  fs[fagt_8_1_egmor_def, egmor_id_def, fagt_8_4_def, fagt_8_1_def, SUBSET_DEF] >>
  rw[] >> gvs[IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 10.16-c3: the inclusion after the corestriction is the morphism itself *)
Theorem fagt_10_16_c3_aux_jcomp:
  !SIG Sd G1 D1 (J : ('eea,'eg,'ena,'vd,'vg) egraph) D3 G3 p1 h1.
    is_attr_gmor SIG Sd G1 D1 J D3 p1 h1 ==>
    (AGraphs SIG Sd).comp (G1,D1) (J,D3) (G3,D3) (c1016_jm J D3) (p1,h1) = (p1,h1)
Proof
  rw[fagt_8_6_def, egmor_comp_def, egmor_id_def, c1016_jm_def, fagt_8_4_mor_def] >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rw[] >> metis_tac[]
QED

(* aux for 10.16-c3: composition of AGraphs stays in the hom-sets *)
val c1016_comp_hom = fagt_8_12_aux_cat |> SPEC_ALL |> REWRITE_RULE [fagt_2_10_def]
                     |> CONJUNCTS |> el 2;

(* aux for 10.16-c3: composition of AGraphs is associative *)
val c1016_comp_assoc = fagt_8_12_aux_cat |> SPEC_ALL |> REWRITE_RULE [fagt_2_10_def]
                       |> CONJUNCTS |> el 3;

(* aux for 10.16-c3: E'_2 and M'_2 form a pair factorization of AGraphs_ATG: K is the joint image with the data of the codomain *)
Theorem fagt_10_16_c3_aux_pf:
  !SIG Sd zc TG. fagt_9_20 SIG Sd zc TG (agE2p SIG Sd zc TG) (agM2 SIG Sd zc TG)
Proof
  rewrite_tac[fagt_9_20_def, fagt_5_25_def] >> rpt gen_tac >>
  `?G1 D1 t1. A1 = ((G1,D1),t1)` by metis_tac[pair_CASES] >>
  `?G2 D2 t2. A2 = ((G2,D2),t2)` by metis_tac[pair_CASES] >>
  `?G3 D3 Cc1. Cc = ((G3,D3),Cc1)` by metis_tac[pair_CASES] >>
  rw[] >> qpat_x_assum `f1 IN _` mp_tac >> qpat_x_assum `f2 IN _` mp_tac >>
  simp[fagt_8_8_def, fagt_A_5_def] >> rpt strip_tac >>
  `?p1 h1. m' = (p1,h1)` by metis_tac[pair_CASES] >>
  `?p2 h2. m = (p2,h2)` by metis_tac[pair_CASES] >>
  gvs[] >> fs[fagt_8_8_def, fagt_A_5_def] >>
  `is_attr_gmor SIG Sd G1 D1 G3 D3 p1 h1 /\ is_attr_gmor SIG Sd G2 D2 G3 D3 p2 h2` by
    fs[fagt_8_6_def] >>
  qabbrev_tac `J = c1016_jimg G1 G2 G3 p1 p2` >>
  `is_attr_graph SIG Sd J D3` by metis_tac[fagt_10_16_c3_aux_jobj] >>
  `is_attr_graph SIG Sd G3 D3` by fs[fagt_8_4_mor_def] >>
  `J.VD = G3.VD /\ J.sourceG = G3.sourceG /\ J.targetG = G3.targetG /\
   J.sourceNA = G3.sourceNA /\ J.targetNA = G3.targetNA /\
   J.sourceEA = G3.sourceEA /\ J.targetEA = G3.targetEA` by simp[Abbr`J`, c1016_jimg_def] >>
  `J.VG SUBSET G3.VG /\ J.EG SUBSET G3.EG /\ J.ENA SUBSET G3.ENA /\ J.EEA SUBSET G3.EEA` by
    (fs[Abbr`J`, c1016_jimg_def, fagt_8_4_mor_def, fagt_8_1_egmor_def, SUBSET_DEF, PULL_EXISTS] >>
     metis_tac[]) >>
  `is_attr_gmor SIG Sd G1 D1 J D3 p1 h1 /\ is_attr_gmor SIG Sd G2 D2 J D3 p2 h2` by
    (conj_tac >> irule fagt_10_16_c3_aux_je >> simp[] >> 
     simp[Abbr`J`, c1016_jimg_def, SUBSET_DEF] >> metis_tac[]) >>
  `is_attr_gmor SIG Sd J D3 G3 D3 (FST (c1016_jm J D3)) (SND (c1016_jm J D3))` by
    (irule fagt_10_16_c3_aux_jm >> simp[]) >>
  `c1016_jm J D3 IN (AGraphs SIG Sd).hom (J,D3) (G3,D3) /\
   (p1,h1) IN (AGraphs SIG Sd).hom (G1,D1) (J,D3) /\
   (p2,h2) IN (AGraphs SIG Sd).hom (G2,D2) (J,D3)` by simp[fagt_8_6_def] >>
  `(J,D3) IN (AGraphs SIG Sd).obj` by simp[fagt_8_6_def] >>
  qabbrev_tac `X = (TG, final_alg_on zc SIG)` >>
  qabbrev_tac `tK = (AGraphs SIG Sd).comp (J,D3) (G3,D3) X Cc1 (c1016_jm J D3)` >>
  `X IN (AGraphs SIG Sd).obj` by
    (qpat_x_assum `Cc1 IN _` mp_tac >> simp[Abbr`X`, fagt_8_6_def, fagt_8_4_mor_def]) >>
  `tK IN (AGraphs SIG Sd).hom (J,D3) X` by
    (simp[Abbr`tK`] >>
     irule c1016_comp_hom >> simp[] >> qexists_tac `(G3,D3)` >> simp[]) >>
  `(AGraphs SIG Sd).comp (G1,D1) (J,D3) (G3,D3) (c1016_jm J D3) (p1,h1) = (p1,h1) /\
   (AGraphs SIG Sd).comp (G2,D2) (J,D3) (G3,D3) (c1016_jm J D3) (p2,h2) = (p2,h2)` by
    metis_tac[fagt_10_16_c3_aux_jcomp] >>
  `(AGraphs SIG Sd).comp (G1,D1) (J,D3) X tK (p1,h1) =
     (AGraphs SIG Sd).comp (G1,D1) (G3,D3) X Cc1 (p1,h1) /\
   (AGraphs SIG Sd).comp (G2,D2) (J,D3) X tK (p2,h2) =
     (AGraphs SIG Sd).comp (G2,D2) (G3,D3) X Cc1 (p2,h2)` by
    (simp[Abbr`tK`] >> conj_tac
     >- (qspecl_then [`(G1,D1)`,`(J,D3)`,`(G3,D3)`,`X`,`(p1,h1)`,`c1016_jm J D3`,`Cc1`]
           mp_tac c1016_comp_assoc >> simp[])
     >> qspecl_then [`(G2,D2)`,`(J,D3)`,`(G3,D3)`,`X`,`(p2,h2)`,`c1016_jm J D3`,`Cc1`]
          mp_tac c1016_comp_assoc >> simp[]) >>
  qexistsl_tac [`((J,D3),tK)`,
                `(((G1,D1),(AGraphs SIG Sd).comp (G1,D1) (G3,D3) X Cc1 (p1,h1)),((p1,h1),((J,D3),tK)))`,
                `(((G2,D2),(AGraphs SIG Sd).comp (G2,D2) (G3,D3) X Cc1 (p2,h2)),((p2,h2),((J,D3),tK)))`,
                `(((J,D3),tK),(c1016_jm J D3,((G3,D3),Cc1)))`] >>
  simp[agE2p_def, agM2_def, fagt_8_8_def, fagt_A_5_def] >>
  simp[Abbr`tK`] >>
  simp[c1016_jm_def, egmor_id_def, INJ_DEF] >>
  fs[Abbr`J`, c1016_jimg_def, f923_jsurj_def, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.16-c3: the morphism between graphs of mm_gr that renames the items by rn and is the identity on data *)
Definition mm_map_def:
  mm_map (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) rn =
    (<| fVG := (\v. if v IN G.VG then rn v else ARB) ;
        fVD := (\x. if x IN G.VD then x else ARB) ;
        fEG := (\e. if e IN G.EG then rn e else ARB) ;
        fENA := (\e. if e IN G.ENA then rn e else ARB) ;
        fEEA := (\e. if e IN G.EEA then rn e else ARB) |>,
     (\s x. if x IN A.carrier s then x else ARB))
End

(* aux for 10.16-c3: a renaming that keeps structure, types and data values is a morphism of AGraphs_ATG *)
Theorem fagt_10_16_c3_aux_map:
  !(A : (mm_el, dsig_op, mm_el) alg) Fm ty V E NA EA Fm' ty' V' E' NA' EA' rn.
    is_alg mm_sig A /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    mm_ok A Fm ty V E NA EA /\ mm_ok A Fm' ty' V' E' NA' EA' /\
    (!v. v IN V ==> rn v IN V' /\ mm_fn ty' (rn v) = mm_fn ty v) /\
    (!e. e IN E ==> rn e IN E' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn (FST Fm') (rn e) = rn (mm_fn (FST Fm) e) /\
         mm_fn (FST (SND Fm')) (rn e) = rn (mm_fn (FST (SND Fm)) e)) /\
    (!e. e IN NA ==> rn e IN NA' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn (FST (SND (SND Fm'))) (rn e) = rn (mm_fn (FST (SND (SND Fm))) e) /\
         mm_fn (FST (SND (SND (SND Fm')))) (rn e) = mm_fn (FST (SND (SND (SND Fm)))) e) /\
    (!e. e IN EA ==> rn e IN EA' /\ mm_fn ty' (rn e) = mm_fn ty e /\
         mm_fn (FST (SND (SND (SND (SND Fm'))))) (rn e) =
           rn (mm_fn (FST (SND (SND (SND (SND Fm))))) e) /\
         mm_fn (SND (SND (SND (SND (SND Fm'))))) (rn e) =
           mm_fn (SND (SND (SND (SND (SND Fm))))) e) ==>
    (((mm_gr A Fm V E NA EA, A), mm_ty A ty (mm_gr A Fm V E NA EA)),
     (mm_map A (mm_gr A Fm V E NA EA) rn,
      ((mm_gr A Fm' V' E' NA' EA', A), mm_ty A ty' (mm_gr A Fm' V' E' NA' EA')))) IN
    (AGraphs_ATG mm_sig mm_SD I mm_TG).hom
      ((mm_gr A Fm V E NA EA, A), mm_ty A ty (mm_gr A Fm V E NA EA))
      ((mm_gr A Fm' V' E' NA' EA', A), mm_ty A ty' (mm_gr A Fm' V' E' NA' EA'))
Proof
  rpt gen_tac >> PairCases_on `Fm` >> PairCases_on `Fm'` >> simp[] >> strip_tac >>
  `((mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA, A),
    mm_ty A ty (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr A (Fm'0,Fm'1,Fm'2,Fm'3,Fm'4,Fm'5) V' E' NA' EA', A),
    mm_ty A ty' (mm_gr A (Fm'0,Fm'1,Fm'2,Fm'3,Fm'4,Fm'5) V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by metis_tac[fagt_9_6_u1_aux_obj] >>
  `is_hom mm_sig A A (\s x. if x IN A.carrier s then x else ARB)` by
    metis_tac[fagt_B_11_c1_aux_7] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  `is_attr_graph mm_sig mm_SD (mm_gr A (Fm0,Fm1,Fm2,Fm3,Fm4,Fm5) V E NA EA) A /\
   is_attr_graph mm_sig mm_SD (mm_gr A (Fm'0,Fm'1,Fm'2,Fm'3,Fm'4,Fm'5) V' E' NA' EA') A` by
    fs[fagt_8_6_def] >>
  conj_tac
  >- (simp[fagt_8_6_def, fagt_8_4_mor_def, mm_map_def] >>
      simp[fagt_8_1_egmor_def, mm_gr_def] >> rw[] >>
      gvs[mm_gr_def, IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >>
      rpt (qpat_x_assum `_ IN (AGraphs _ _).obj` kall_tac) >>
      rpt (qpat_x_assum `_ IN (AGraphs _ _).hom _ _` kall_tac) >>
      rpt (qpat_x_assum `is_attr_graph _ _ _ _` kall_tac) >>
      TRY (qpat_x_assum `!s. v NOTIN s \/ _` (qspec_then `A.carrier x` mp_tac) >>
           simp[] >> disch_then (qspec_then `x` mp_tac) >> simp[] >> NO_TAC) >>
      `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
       (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
      fs[mm_ok_def] >> res_tac >> fs[] >> metis_tac[])
  >> simp[fagt_8_6_def, mm_map_def, mm_ty_def, egmor_comp_def, egmor_component_equality,
          FUN_EQ_THM] >>
  simp[mm_gr_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 10.16-c3: if m2 maps a node attribute edge of L2 outside the image of f1, no j has f1 o j = m2 *)
Theorem fagt_10_16_c3_aux_noj:
  !SIG Sd zc TG L D G f m j e.
    e IN (FST (FST L)).ENA /\
    (!y. y IN (FST (FST D)).ENA ==> (FST (FST (SND f))).fENA y <> (FST m).fENA e) /\
    j IN (AGraphs_ATG SIG Sd zc TG).hom L D ==>
    (AGraphs_ATG SIG Sd zc TG).comp L D G f j <> (L,(m,G))
Proof
  rw[fagt_8_8_def, fagt_A_28_c3_aux_3, fagt_A_28_c3_aux_4] >>
  simp[fagt_8_6_def, egmor_comp_def] >> strip_tac >>
  `(FST m).fENA e = (FST (FST (SND f))).fENA ((FST m').fENA e)` by
    (qpat_x_assum `_ = m` (SUBST1_TAC o SYM) >> simp[]) >>
  fs[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >> metis_tac[]
QED

(* aux for 10.16-c3: a deleted attribute edge used by the other match makes two steps parallel dependent *)
Theorem fagt_10_16_c3_aux_dep:
  !SIG Sd zc TG p1 Alg2 GL2 tL2 K2 R2 l2 r2 G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 H2 n2 g2 e.
    e IN GL2.ENA /\
    (!y. y IN (FST (FST D1)).ENA ==> (FST (FST (SND f1))).fENA y <> (FST m2).fENA e) ==>
    ~attr_par_indep SIG Sd zc TG p1 (Alg2,(GL2,tL2),K2,R2,l2,r2) G
       (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,H2,n2,g2)
Proof
  rpt gen_tac >> strip_tac >> PairCases_on `p1` >> PairCases_on `K2` >>
  PairCases_on `R2` >> rw[fagt_9_12_def] >>
  CCONTR_TAC >> fs[] >>
  drule_at (Pos last) fagt_10_16_c3_aux_noj >> simp[] >> metis_tac[]
QED

(* aux for 10.16-c3: two parallel dependent steps whose overlap lies in E' form a critical pair *)
Theorem fagt_10_16_c3_aux_cp:
  !SIG Sd zc TG E' M' Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1
     Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2 K
     o1 D1 k1 f1 P1 n1 g1 o2 D2 k2 f2 P2 n2 g2 e.
    fagt_9_20 SIG Sd zc TG E' M' /\
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      K o1 D1 k1 f1 P1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      K o2 D2 k2 f2 P2 n2 g2 /\
    ((((GL1,Alg1),tL1),(o1,K)), (((GL2,Alg2),tL2),(o2,K))) IN E' /\
    e IN GL2.ENA /\
    (!y. y IN (FST (FST D1)).ENA ==> (FST (FST (SND f1))).fENA y <> (FST o2).fENA e) ==>
    attr_critical_pair SIG Sd zc TG E' M'
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
      (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) K
      (o1,D1,k1,f1,P1,n1,g1) (o2,D2,k2,f2,P2,n2,g2)
Proof
  rw[fagt_10_13_def] >> irule fagt_10_16_c3_aux_dep >> metis_tac[]
QED

(* aux for 10.16-c3: under the gluing condition a step exists whose context omits the images of the deleted attribute edges *)
Theorem fagt_10_16_c3_aux_step:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G tG m.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
    (((GL,Ad),tL),(m,(G,tG))) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) (G,tG) /\
    gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G l r m ==>
    ?D k f H n g.
      attr_dpo_step SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r (G,tG) m D k f H n g /\
      !y e. y IN (FST (FST D)).ENA /\ e IN GL.ENA /\ e NOTIN IMAGE (FST l).fENA GK.ENA ==>
            (FST (FST (SND f))).fENA y <> (FST m).fENA e
Proof
  rpt strip_tac >>
  `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l` by fs[fagt_9_1_def] >>
  `INJ zc SIG.sorts UNIV` by
    fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
  `is_typed_attr_gmor SIG Sd zc TG (GL,Ad) tL G tG m` by
    (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _` mp_tac >>
     simp[fagt_4_11_c8_aux_hom]) >>
  qabbrev_tac `D0 = ctx_ag (GK,Ad) (GL,Ad) G l m` >>
  qabbrev_tac `tD = (AGraphs SIG Sd).comp D0 G (TG, final_alg_on zc SIG) tG (ctx_f_ag D0)` >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GL,Ad)`,`tL`,`(GR,Ad)`,`G`,`tG`,
               `l`,`r`,`m`,`D0`,`tD`] mp_tac fagt_9_9_aux_7 >>
  impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `tD`, Abbr `D0`]) >> strip_tac >>
  `D0 IN (AGraphs SIG Sd).obj /\ ctx_k_ag (GK,Ad) l m IN (AGraphs SIG Sd).hom (GK,Ad) D0` by
    metis_tac[fagt_9_9_aux_5] >>
  `(D0,tD) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   (((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D0,tD))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) (D0,tD)` by
    (qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     fs[fagt_8_8_def, fagt_A_5_def]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ad`,`GL`,`tL`,`GK`,`tK`,`GR`,`tR`,`l`,`r`,`(D0,tD)`,
               `(((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D0,tD)))`] mp_tac fagt_9_11_aux_po2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`(D0,tD)`,`(((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D0,tD)))`,
                `((D0,tD),(ctx_f_ag D0,(G,tG)))`, `H`, `n`, `g`] >>
  conj_tac >- (simp[fagt_9_2_def] >> asm_rewrite_tac[]) >>
  simp[Abbr `D0`, ctx_f_ag_def, ctx_ag_def, egmor_id_def, ctx_set_def] >>
  `!a. a IN ip_ena (GL,Ad) m ==> a IN gp_ena (GL,Ad) (GK,Ad) l` by fs[fagt_9_8_def] >>
  `!x. x IN GK.ENA ==> (FST l).fENA x IN GL.ENA` by
    (fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_6_def, fagt_8_4_mor_def,
        fagt_8_1_egmor_def] >> metis_tac[]) >>
  fs[ip_ena_def, gp_ena_def] >>
  rpt gen_tac >> CCONTR_TAC >> fs[] >> metis_tac[]
QED

(* aux for 10.16-c3: two matches of addParameter that satisfy the gluing condition, agree on the noOfPars edge and are jointly surjective give a critical pair *)
Theorem fagt_10_16_c3_aux_cpg:
  !G tG m1 m2.
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m1,(G,tG))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) (G,tG) /\
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m2,(G,tG))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) (G,tG) /\
    gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_L,mm_T) (mm_addParameter_K,mm_T)
      (mm_addParameter_R,mm_T) G mm_addParameter_k mm_addParameter_k m1 /\
    gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_L,mm_T) (mm_addParameter_K,mm_T)
      (mm_addParameter_R,mm_T) G mm_addParameter_k mm_addParameter_k m2 /\
    (FST m1).fENA (MM_it 4) = (FST m2).fENA (MM_it 4) /\
    f923_jsurj mm_addParameter_L mm_addParameter_L (FST G) (FST m1) (FST m2) ==>
    ?D1 k1 f1 P1 n1 g1 D2 k2 f2 P2 n2 g2.
      attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
        mm_addParameter mm_addParameter (G,tG)
        (m1,D1,k1,f1,P1,n1,g1) (m2,D2,k2,f2,P2,n2,g2)
Proof
  rpt strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `MM_it 4 IN mm_addParameter_L.ENA /\ mm_addParameter_K.ENA = {}` by
    simp[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_F_def, mm_gr_def] >>
  qspecl_then [`mm_sig`,`mm_SD`,`I`,`mm_TG`,`mm_T`,`mm_addParameter_L`,`mm_addParameter_tL`,
               `mm_addParameter_K`,`mm_addParameter_tK`,`mm_addParameter_R`,`mm_addParameter_tR`,
               `mm_addParameter_k`,`mm_addParameter_k`,`G`,`tG`] mp_tac fagt_10_16_c3_aux_step >>
  simp[fagt_9_6_u1_aux_addParameter] >> strip_tac >>
  first_assum (qspec_then `m1` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  first_x_assum (qspec_then `m2` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  rename1 `attr_dpo_step _ _ _ _ _ _ _ _ _ _ _ m2 D2 k2 f2 P2 n2 g2` >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`n`,`g`,`D2`,`k2`,`f2`,`P2`,`n2`,`g2`] >>
  simp[mm_addParameter_def] >> irule fagt_10_16_c3_aux_cp >>
  simp[fagt_10_16_c3_aux_pf] >> conj_tac
  >- (qexists_tac `MM_it 4` >> rpt strip_tac >>
      first_x_assum (qspecl_then [`y`,`MM_it 4`] mp_tac) >> simp[] >> metis_tac[])
  >> simp[agE2p_def]
QED

(* aux for 10.16-c3: addParameter keeps all nodes and L has one attribute edge and no others, so every match satisfies the gluing condition *)
Theorem fagt_10_16_c3_aux_glue:
  !G tG m.
    (((mm_addParameter_L,mm_T),mm_addParameter_tL),(m,(G,tG))) IN
      (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL) (G,tG) ==>
    gluing_condition_AGraphs mm_sig mm_SD (mm_addParameter_L,mm_T) (mm_addParameter_K,mm_T)
      (mm_addParameter_R,mm_T) G mm_addParameter_k mm_addParameter_k m
Proof
  rpt strip_tac >>
  assume_tac fagt_9_6_u1_aux_addParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_8_def, fagt_A_28_c3_aux_3] >>
  simp[fagt_9_8_def, ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def, dp_vg_def, dp_eg_def,
       gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def] >>
  simp[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_F_def, mm_gr_def,
       mm_addParameter_k_def, mm_inc_def, egmor_id_def] >>
  rpt strip_tac >> qexists_tac `a` >> gvs[]
QED

(* aux for 10.16-c3: the types of K', the items of L and a second class node 2' *)
Definition c1016_typ_def:
  c1016_typ = (MM_it 11, MM_vg T_Class) :: mm_addParameter_typ
End

(* aux for 10.16-c3: the graph K' with nodes 1, 2, 2' and the attribute edge noOfPars(1) = n *)
Definition c1016_Kp_def:
  c1016_Kp = mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 11} ({} : mm_el set) {MM_it 4} ({} : mm_el set)
End

(* aux for 10.16-c3: the typing of K' *)
Definition c1016_tKp_def:
  c1016_tKp = mm_ty mm_T c1016_typ c1016_Kp
End

(* aux for 10.16-c3: the renaming of o'_2, class node 2 to 2' *)
Definition c1016_rn_def:
  c1016_rn = (\x. if x = MM_it 2 then MM_it 11 else x)
End

(* aux for 10.16-c3: the matches o_1 = o_2 = id into K = L *)
Definition c1016_o_def:
  c1016_o = mm_map mm_T mm_addParameter_L I
End

(* aux for 10.16-c3: the match o'_1, 1 to 1 and 2 to 2 *)
Definition c1016_o1p_def:
  c1016_o1p = mm_map mm_T mm_addParameter_L I
End

(* aux for 10.16-c3: the match o'_2, 1 to 1 and 2 to 2' *)
Definition c1016_o2p_def:
  c1016_o2p = mm_map mm_T mm_addParameter_L c1016_rn
End

val c1016_ok_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
                   DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF, mm_addParameter_F_def,
                   mm_addParameter_typ_def, c1016_typ_def, c1016_rn_def];

(* aux for 10.16-c3: the three matches are morphisms of AGraphs_ATG *)
Theorem fagt_10_16_c3_aux_hom:
  (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1016_o,((mm_addParameter_L,mm_T),mm_addParameter_tL))) IN
    (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL)
      ((mm_addParameter_L,mm_T),mm_addParameter_tL) /\
  (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1016_o1p,((c1016_Kp,mm_T),c1016_tKp))) IN
    (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL)
      ((c1016_Kp,mm_T),c1016_tKp) /\
  (((mm_addParameter_L,mm_T),mm_addParameter_tL),(c1016_o2p,((c1016_Kp,mm_T),c1016_tKp))) IN
    (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((mm_addParameter_L,mm_T),mm_addParameter_tL)
      ((c1016_Kp,mm_T),c1016_tKp)
Proof
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
           DISJOINT (mm_T.carrier s1) (mm_T.carrier s2)` by simp[fagt_9_6_u1_aux_disj] >>
  simp[mm_addParameter_tL_def, c1016_tKp_def, mm_addParameter_L_def, c1016_Kp_def,
       c1016_o_def, c1016_o1p_def, c1016_o2p_def] >>
  rpt conj_tac >> irule fagt_10_16_c3_aux_map >> simp c1016_ok_ss
QED

(* Claim 10.16-c3 p216 l36 | deps: Def 10.13, Def 9.20, Def 9.12, Ex 9.6 | proof: book *)
Theorem fagt_10_16_c3:
  f923_jsurj mm_addParameter_L mm_addParameter_L mm_addParameter_L (FST c1016_o) (FST c1016_o) /\
  f923_jsurj mm_addParameter_L mm_addParameter_L c1016_Kp (FST c1016_o1p) (FST c1016_o2p) /\
  (?D1 k1 f1 P1 n1 g1 D2 k2 f2 P2 n2 g2.
     attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
       mm_addParameter mm_addParameter ((mm_addParameter_L,mm_T),mm_addParameter_tL)
       (c1016_o,D1,k1,f1,P1,n1,g1) (c1016_o,D2,k2,f2,P2,n2,g2)) /\
  (?D1 k1 f1 P1 n1 g1 D2 k2 f2 P2 n2 g2.
     attr_critical_pair mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG) (agM2 mm_sig mm_SD I mm_TG)
       mm_addParameter mm_addParameter ((c1016_Kp,mm_T),c1016_tKp)
       (c1016_o1p,D1,k1,f1,P1,n1,g1) (c1016_o2p,D2,k2,f2,P2,n2,g2))
Proof
  `f923_jsurj mm_addParameter_L mm_addParameter_L mm_addParameter_L (FST c1016_o) (FST c1016_o) /\
   f923_jsurj mm_addParameter_L mm_addParameter_L c1016_Kp (FST c1016_o1p) (FST c1016_o2p)` by
    (simp[f923_jsurj_def, c1016_o_def, c1016_o1p_def, c1016_o2p_def, mm_map_def, c1016_rn_def,
          mm_addParameter_L_def, c1016_Kp_def, mm_addParameter_F_def, mm_gr_def] >>
     rw[] >> TRY (qexists_tac `x` >> simp[] >> NO_TAC) >> metis_tac[]) >>
  simp[] >> assume_tac fagt_10_16_c3_aux_hom >> fs[] >> conj_tac
  >- (irule fagt_10_16_c3_aux_cpg >> simp[] >> metis_tac[fagt_10_16_c3_aux_glue])
  >> irule fagt_10_16_c3_aux_cpg >> simp[] >> rpt conj_tac >> TRY (metis_tac[fagt_10_16_c3_aux_glue])
  >- simp[c1016_o1p_def, c1016_o2p_def, mm_map_def, c1016_rn_def, mm_addParameter_L_def,
          mm_addParameter_F_def, mm_gr_def]
  >> metis_tac[fagt_10_16_c3_aux_glue]
QED
