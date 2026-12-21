Theory hlr7_12c1

Ancestors graph2_1 graph2_2 catA_1

(* aux for 7.12-c1 *)
Theorem f712_aux_edge_surj:
  INFINITE univ(:'v) ==>
  !(R : ('v,'e) graph) (P : ('v,'e) graph) (Sg : ('v,'e) graph)
   s p.
    wf_graph R /\ wf_graph P /\ wf_graph Sg /\
    is_gmor R Sg s /\ is_gmor P Sg p /\
    jointly_epi Graphs R P Sg s p ==>
    !e2. e2 IN Sg.E ==>
      e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_16_def, Graphs_def] >> CCONTR_TAC >> fs[] >>
  qabbrev_tac `jinv = \x. @y. y IN Sg.E /\ i y = x` >>
  `!y. y IN Sg.E ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = Sg with <| E := z INSERT IMAGE i Sg.E;
         s := (\x. if x = z then Sg.s e2 else Sg.s (jinv x));
         t := (\x. if x = z then Sg.t e2 else Sg.t (jinv x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict Sg.V (\x. x); fE := restrict Sg.E i |>` >>
  qabbrev_tac `g2 = <| fV := restrict Sg.V (\x. x);
                       fE := restrict Sg.E (\x. if x = e2 then z else i x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor Sg C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor Sg C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `!a. a IN R.E ==> s.fE a IN Sg.E /\ s.fE a <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!b. b IN P.E ==> p.fE b IN Sg.E /\ p.fE b <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `gmor_comp R g1 s = gmor_comp R g2 s` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `gmor_comp P g1 p = gmor_comp P g2 p` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by metis_tac[] >>
  `g1.fE e2 = g2.fE e2` by simp[] >>
  pop_assum mp_tac >> simp[Abbr `g1`, Abbr `g2`, restrict_def]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_vert_surj:
  INFINITE univ(:'e) ==>
  !(R : ('v,'e) graph) (P : ('v,'e) graph) (Sg : ('v,'e) graph)
   s p.
    wf_graph R /\ wf_graph P /\ wf_graph Sg /\
    is_gmor R Sg s /\ is_gmor P Sg p /\
    jointly_epi Graphs R P Sg s p /\
    (!e2. e2 IN Sg.E ==> e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E) ==>
    !v2. v2 IN Sg.V ==> v2 IN IMAGE s.fV R.V UNION IMAGE p.fV P.V
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_16_def, Graphs_def] >> CCONTR_TAC >> fs[] >>
  `!d. d IN Sg.E ==> Sg.s d <> v2 /\ Sg.t d <> v2` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `∀e2. e2 IN Sg.E ==> _` (qspec_then `d` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     fs[] >> fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  qabbrev_tac `C = Sg with <| V := z INSERT IMAGE i Sg.V;
         s := (\x. i (Sg.s x)); t := (\x. i (Sg.t x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict Sg.V i; fE := restrict Sg.E (\x. x) |>` >>
  qabbrev_tac `g2 = <| fV := restrict Sg.V (\x. if x = v2 then z else i x);
                       fE := restrict Sg.E (\x. x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> metis_tac[]) >>
  `is_gmor Sg C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor Sg C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `!a. a IN R.V ==> s.fV a IN Sg.V /\ s.fV a <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!b. b IN P.V ==> p.fV b IN Sg.V /\ p.fV b <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!a. a IN R.E ==> s.fE a IN Sg.E` by fs[fagt_2_4_def] >>
  `!b. b IN P.E ==> p.fE b IN Sg.E` by fs[fagt_2_4_def] >>
  `gmor_comp R g1 s = gmor_comp R g2 s` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `gmor_comp P g1 p = gmor_comp P g2 p` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by metis_tac[] >>
  `g1.fV v2 = g2.fV v2` by simp[] >>
  pop_assum mp_tac >> simp[Abbr `g1`, Abbr `g2`, restrict_def]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_pointwise:
 !(A : ('v,'e) graph) (Sg : ('v,'e) graph) (Z : ('v,'e) graph)
  s f g.
   is_gmor A Sg s /\ is_gmor Sg Z f /\ is_gmor Sg Z g /\
   gmor_comp A f s = gmor_comp A g s ==>
   (!v. v IN A.V ==> f.fV (s.fV v) = g.fV (s.fV v)) /\
   (!e. e IN A.E ==> f.fE (s.fE e) = g.fE (s.fE e))
Proof
  rpt strip_tac >>
  fs[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_surj_epi:
  !(R : ('v,'e) graph) (P : ('v,'e) graph) (Sg : ('v,'e) graph)
   s p.
    wf_graph R /\ wf_graph P /\ wf_graph Sg /\
    is_gmor R Sg s /\ is_gmor P Sg p /\
    IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V /\
    IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E ==>
    jointly_epi Graphs R P Sg s p
Proof
  rpt strip_tac >>
  rw[fagt_A_16_def, Graphs_def] >>
  rpt strip_tac >>
  `!v. v IN R.V ==> g.fV (s.fV v) = h.fV (s.fV v)` by
    (rpt strip_tac >>
     `gmor_comp R g s = gmor_comp R h s` by simp[] >>
     metis_tac[f712_aux_pointwise]) >>
  `!e. e IN R.E ==> g.fE (s.fE e) = h.fE (s.fE e)` by
    (rpt strip_tac >>
     `gmor_comp R g s = gmor_comp R h s` by simp[] >>
     metis_tac[f712_aux_pointwise]) >>
  `!v. v IN P.V ==> g.fV (p.fV v) = h.fV (p.fV v)` by
    (rpt strip_tac >>
     `gmor_comp P g p = gmor_comp P h p` by simp[] >>
     metis_tac[f712_aux_pointwise]) >>
  `!e. e IN P.E ==> g.fE (p.fE e) = h.fE (p.fE e)` by
    (rpt strip_tac >>
     `gmor_comp P g p = gmor_comp P h p` by simp[] >>
     metis_tac[f712_aux_pointwise]) >>
  `!v. v IN Sg.V ==> g.fV v = h.fV v` by
    (rpt strip_tac >>
     `v IN IMAGE s.fV R.V UNION IMAGE p.fV P.V` by metis_tac[] >>
     fs[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
  `!e. e IN Sg.E ==> g.fE e = h.fE e` by
    (rpt strip_tac >>
     `e IN IMAGE s.fE R.E UNION IMAGE p.fE P.E` by metis_tac[] >>
     fs[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE] >> metis_tac[]) >>
  fs[fagt_2_4_def, gmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_tedge_surj:
  INFINITE univ(:'v) ==>
  !TG (R : ('v,'e) graph) tR (P : ('v,'e) graph) tP
   (Sg : ('v,'e) graph) tS s p.
    wf_graph R /\ is_typed_graph TG R tR /\
    wf_graph P /\ is_typed_graph TG P tP /\
    wf_graph Sg /\ is_typed_graph TG Sg tS /\
    is_typed_gmor TG R tR Sg tS s /\
    is_typed_gmor TG P tP Sg tS p /\
    jointly_epi (GraphsTG TG) (R,tR) (P,tP) (Sg,tS) s p ==>
    !e2. e2 IN Sg.E ==> e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_16_def, GraphsTG_def] >> CCONTR_TAC >> fs[fagt_2_6_mor_def] >>
  qabbrev_tac `jinv = \x. @y. y IN Sg.E /\ i y = x` >>
  `!y. y IN Sg.E ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = Sg with <| E := z INSERT IMAGE i Sg.E;
         s := (\x. if x = z then Sg.s e2 else Sg.s (jinv x));
         t := (\x. if x = z then Sg.t e2 else Sg.t (jinv x)) |>` >>
  qabbrev_tac `tC = <| fV := tS.fV;
         fE := restrict (z INSERT IMAGE i Sg.E)
                 (\x. if x = z then tS.fE e2 else tS.fE (jinv x)) |>` >>
  qabbrev_tac `g1 = <| fV := restrict Sg.V (\x. x); fE := restrict Sg.E i |>` >>
  qabbrev_tac `g2 = <| fV := restrict Sg.V (\x. x);
                       fE := restrict Sg.E (\x. if x = e2 then z else i x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_typed_graph TG C tC` by
    (fs[Abbr `C`, Abbr `tC`, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
        restrict_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor Sg C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor Sg C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `(!v. v IN Sg.V ==> tC.fV (g1.fV v) = tS.fV v) /\
   (!d. d IN Sg.E ==> tC.fE (g1.fE d) = tS.fE d) /\
   (!v. v IN Sg.V ==> tC.fV (g2.fV v) = tS.fV v) /\
   (!d. d IN Sg.E ==> tC.fE (g2.fE d) = tS.fE d)` by
     (fs[Abbr `tC`, Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `!a. a IN R.E ==> s.fE a IN Sg.E /\ s.fE a <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!b. b IN P.E ==> p.fE b IN Sg.E /\ p.fE b <> e2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `gmor_comp R g1 s = gmor_comp R g2 s` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `gmor_comp P g1 p = gmor_comp P g2 p` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by
    (first_x_assum (qspecl_then [`(C,tC)`, `g1`, `g2`] mp_tac) >> simp[]) >>
  `g1.fE e2 = g2.fE e2` by simp[] >>
  pop_assum mp_tac >> fs[Abbr `g1`, Abbr `g2`, restrict_def] >> rfs[] >> metis_tac[]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_tvert_surj:
  INFINITE univ(:'e) ==>
  !TG (R : ('v,'e) graph) tR (P : ('v,'e) graph) tP
   (Sg : ('v,'e) graph) tS s p.
    wf_graph R /\ is_typed_graph TG R tR /\
    wf_graph P /\ is_typed_graph TG P tP /\
    wf_graph Sg /\ is_typed_graph TG Sg tS /\
    is_typed_gmor TG R tR Sg tS s /\
    is_typed_gmor TG P tP Sg tS p /\
    jointly_epi (GraphsTG TG) (R,tR) (P,tP) (Sg,tS) s p /\
    (!e2. e2 IN Sg.E ==> e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E) ==>
    !v2. v2 IN Sg.V ==> v2 IN IMAGE s.fV R.V UNION IMAGE p.fV P.V
Proof
  strip_tac >> drule fagt_2_15_aux_9 >> strip_tac >>
  rw[fagt_A_16_def, GraphsTG_def] >> CCONTR_TAC >> fs[fagt_2_6_mor_def] >>
  `!d. d IN Sg.E ==> Sg.s d <> v2 /\ Sg.t d <> v2` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `∀e2. e2 IN Sg.E ==> _` (qspec_then `d` mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     fs[] >> fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]) >>
  qabbrev_tac `jinv = \x. @y. y IN Sg.V /\ i y = x` >>
  `!y. y IN Sg.V ==> jinv (i y) = y` by
    (rw[Abbr `jinv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qabbrev_tac `C = Sg with <| V := z INSERT IMAGE i Sg.V;
         s := (\x. i (Sg.s x)); t := (\x. i (Sg.t x)) |>` >>
  qabbrev_tac `tC = <| fV := restrict (z INSERT IMAGE i Sg.V)
                 (\x. if x = z then tS.fV v2 else tS.fV (jinv x));
         fE := tS.fE |>` >>
  qabbrev_tac `g1 = <| fV := restrict Sg.V i; fE := restrict Sg.E (\x. x) |>` >>
  qabbrev_tac `g2 = <| fV := restrict Sg.V (\x. if x = v2 then z else i x);
                       fE := restrict Sg.E (\x. x) |>` >>
  `wf_graph C` by (fs[Abbr `C`, fagt_2_1_def] >> rw[] >> metis_tac[]) >>
  `is_typed_graph TG C tC` by
    (fs[Abbr `C`, Abbr `tC`, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
        restrict_def] >> rw[] >> fs[] >> metis_tac[]) >>
  `is_gmor Sg C g1` by
    (fs[Abbr `C`, Abbr `g1`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `is_gmor Sg C g2` by
    (fs[Abbr `C`, Abbr `g2`, fagt_2_4_def, fagt_2_1_def, restrict_def] >>
     rw[] >> metis_tac[]) >>
  `(!v. v IN Sg.V ==> tC.fV (g1.fV v) = tS.fV v) /\
   (!d. d IN Sg.E ==> tC.fE (g1.fE d) = tS.fE d) /\
   (!v. v IN Sg.V ==> tC.fV (g2.fV v) = tS.fV v) /\
   (!d. d IN Sg.E ==> tC.fE (g2.fE d) = tS.fE d)` by
     (fs[Abbr `tC`, Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `!a. a IN R.V ==> s.fV a IN Sg.V /\ s.fV a <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!b. b IN P.V ==> p.fV b IN Sg.V /\ p.fV b <> v2` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!a. a IN R.E ==> s.fE a IN Sg.E` by fs[fagt_2_4_def] >>
  `!b. b IN P.E ==> p.fE b IN Sg.E` by fs[fagt_2_4_def] >>
  `gmor_comp R g1 s = gmor_comp R g2 s` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `gmor_comp P g1 p = gmor_comp P g2 p` by
    (irule fagt_2_15_aux_22 >>
     simp[Abbr `g1`, Abbr `g2`, restrict_def] >> rw[] >> metis_tac[]) >>
  `g1 = g2` by
    (first_x_assum (qspecl_then [`(C,tC)`, `g1`, `g2`] mp_tac) >> simp[]) >>
  `g1.fV v2 = g2.fV v2` by simp[] >>
  pop_assum mp_tac >> fs[Abbr `g1`, Abbr `g2`, restrict_def] >> rfs[] >> metis_tac[]
QED

(* aux for 7.12-c1 *)
Theorem f712_aux_typed_surj_epi:
  !TG (R : ('v,'e) graph) tR (P : ('v,'e) graph) tP
   (Sg : ('v,'e) graph) tS s p.
    wf_graph R /\ is_typed_graph TG R tR /\
    wf_graph P /\ is_typed_graph TG P tP /\
    wf_graph Sg /\ is_typed_graph TG Sg tS /\
    is_typed_gmor TG R tR Sg tS s /\
    is_typed_gmor TG P tP Sg tS p /\
    IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V /\
    IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E ==>
    jointly_epi (GraphsTG TG) (R,tR) (P,tP) (Sg,tS) s p
Proof
  rpt strip_tac >>
  `is_gmor R Sg s /\ is_gmor P Sg p` by fs[fagt_2_6_mor_def] >>
  `jointly_epi Graphs R P Sg s p` by metis_tac[f712_aux_surj_epi] >>
  rw[fagt_A_16_def, GraphsTG_def] >> rpt strip_tac >>
  fs[fagt_2_6_mor_def] >>
  qpat_x_assum `jointly_epi Graphs R P Sg s p`
    (fn th => assume_tac (REWRITE_RULE [fagt_A_16_def, Graphs_def] th)) >>
  fs[] >> metis_tac[]
QED

(* Claim 7.12-c1 p157 l25 | deps: Def A.16, Def 7.11 | proof: own *)
Theorem fagt_7_12_c1:
  ((INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
    !(R : ('v,'e) graph) (P : ('v,'e) graph) (Sg : ('v,'e) graph) s p.
      wf_graph R /\ wf_graph P /\ wf_graph Sg /\
      is_gmor R Sg s /\ is_gmor P Sg p ==>
      (jointly_epi Graphs R P Sg s p <=>
       IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V /\
       IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E)) /\
   (!TG.
     INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
     !(R : ('v,'e) graph) tR (P : ('v,'e) graph) tP
      (Sg : ('v,'e) graph) tS s p.
       wf_graph R /\ is_typed_graph TG R tR /\
       wf_graph P /\ is_typed_graph TG P tP /\
       wf_graph Sg /\ is_typed_graph TG Sg tS /\
       is_typed_gmor TG R tR Sg tS s /\
       is_typed_gmor TG P tP Sg tS p ==>
       (jointly_epi (GraphsTG TG) (R,tR) (P,tP) (Sg,tS) s p <=>
        IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V /\
        IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E)))
Proof
  conj_tac
  >- (rpt strip_tac >> eq_tac
      >- (rpt strip_tac >>
          `!e2. e2 IN Sg.E ==> e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E` by
            metis_tac[f712_aux_edge_surj] >>
          `!v2. v2 IN Sg.V ==> v2 IN IMAGE s.fV R.V UNION IMAGE p.fV P.V` by
            metis_tac[f712_aux_vert_surj] >>
          `!a. a IN R.V ==> s.fV a IN Sg.V` by fs[fagt_2_4_def] >>
          `!b. b IN P.V ==> p.fV b IN Sg.V` by fs[fagt_2_4_def] >>
          `!a. a IN R.E ==> s.fE a IN Sg.E` by fs[fagt_2_4_def] >>
          `!b. b IN P.E ==> p.fE b IN Sg.E` by fs[fagt_2_4_def] >>
          `IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V` by
            (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_UNION,
                pred_setTheory.IN_IMAGE] >>
             eq_tac
             >- (rpt strip_tac >> metis_tac[])
             >- (rpt strip_tac >>
                 metis_tac[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE])) >>
          `IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E` by
            (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_UNION,
                pred_setTheory.IN_IMAGE] >>
             eq_tac
             >- (rpt strip_tac >> metis_tac[])
             >- (rpt strip_tac >>
                 metis_tac[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE])) >>
          metis_tac[])
      >- (rpt strip_tac >> metis_tac[f712_aux_surj_epi]))
  >- (rpt strip_tac >> eq_tac
      >- (rpt strip_tac >>
          `!e2. e2 IN Sg.E ==> e2 IN IMAGE s.fE R.E UNION IMAGE p.fE P.E` by
            metis_tac[f712_aux_tedge_surj] >>
          `!v2. v2 IN Sg.V ==> v2 IN IMAGE s.fV R.V UNION IMAGE p.fV P.V` by
            metis_tac[f712_aux_tvert_surj] >>
          `!a. a IN R.V ==> s.fV a IN Sg.V` by fs[fagt_2_6_mor_def, fagt_2_4_def] >>
          `!b. b IN P.V ==> p.fV b IN Sg.V` by fs[fagt_2_6_mor_def, fagt_2_4_def] >>
          `!a. a IN R.E ==> s.fE a IN Sg.E` by fs[fagt_2_6_mor_def, fagt_2_4_def] >>
          `!b. b IN P.E ==> p.fE b IN Sg.E` by fs[fagt_2_6_mor_def, fagt_2_4_def] >>
          `IMAGE s.fV R.V UNION IMAGE p.fV P.V = Sg.V` by
            (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_UNION,
                pred_setTheory.IN_IMAGE] >>
             eq_tac
             >- (rpt strip_tac >> metis_tac[])
             >- (rpt strip_tac >>
                 metis_tac[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE])) >>
          `IMAGE s.fE R.E UNION IMAGE p.fE P.E = Sg.E` by
            (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_UNION,
                pred_setTheory.IN_IMAGE] >>
             eq_tac
             >- (rpt strip_tac >> metis_tac[])
             >- (rpt strip_tac >>
                 metis_tac[pred_setTheory.IN_UNION, pred_setTheory.IN_IMAGE])) >>
          metis_tac[])
      >- (rpt strip_tac >> metis_tac[f712_aux_typed_surj_epi]))
QED
