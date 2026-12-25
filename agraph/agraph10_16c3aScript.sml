Theory agraph10_16c3a

Ancestors agraph9_23 agraph12_2c3 agraph9_20 hlr5_25 agraph8_12 agraph8_8 agraph8_6 agraph8_4 agraph8_1 algB_11c1 algB_8 catA_1 pred_set pair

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
