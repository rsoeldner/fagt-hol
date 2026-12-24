Theory agraph9_23

Ancestors agraph9_23c agraph9_23b agraph9_23a agraph9_22c1 agraph9_17u1 agraph8_12 agraph8_11c4 agraph8_11c1 agraph8_8 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_8 catA_1 pred_set

(* aux for 9.23: e^1, e^2 jointly surjective on graph nodes and all kinds of edges *)
Definition f923_jsurj_def:
  f923_jsurj G1 G2 G0 f g <=>
    (!x. x IN G0.VG ==> (?a. a IN G1.VG /\ f.fVG a = x) \/ (?a. a IN G2.VG /\ g.fVG a = x)) /\
    (!x. x IN G0.EG ==> (?a. a IN G1.EG /\ f.fEG a = x) \/ (?a. a IN G2.EG /\ g.fEG a = x)) /\
    (!x. x IN G0.ENA ==> (?a. a IN G1.ENA /\ f.fENA a = x) \/ (?a. a IN G2.ENA /\ g.fENA a = x)) /\
    (!x. x IN G0.EEA ==> (?a. a IN G1.EEA /\ f.fEEA a = x) \/ (?a. a IN G2.EEA /\ g.fEEA a = x))
End

(* aux for 9.23: m injective on graph nodes and all kinds of edges *)
Definition f923_inj_def:
  f923_inj G0 G3 f <=>
    INJ f.fVG G0.VG G3.VG /\ INJ f.fEG G0.EG G3.EG /\
    INJ f.fENA G0.ENA G3.ENA /\ INJ f.fEEA G0.EEA G3.EEA
End

(* aux for 9.23: the factorisation in AGraphs, data part over the copy D0 of T(X1+X2) *)
Theorem fagt_9_23_aux_fact:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 ==>
    ?G0 fe1 eD1 fe2 eD2 fm mD.
      is_attr_graph SIG Sd G0 D0 /\
      is_attr_gmor SIG Sd G1 D1 G0 D0 fe1 eD1 /\
      is_attr_gmor SIG Sd G2 D2 G0 D0 fe2 eD2 /\
      is_attr_gmor SIG Sd G0 D0 G3 D3 fm mD /\
      (AGraphs SIG Sd).comp (G1,D1) (G0,D0) (G3,D3) (fm,mD) (fe1,eD1) = (f1,h1) /\
      (AGraphs SIG Sd).comp (G2,D2) (G0,D0) (G3,D3) (fm,mD) (fe2,eD2) = (f2,h2) /\
      f923_jsurj G1 G2 G0 fe1 fe2 /\ f923_inj G0 G3 fm
Proof
  rpt strip_tac >>
  qabbrev_tac `v = c922_asg iX1 iX2 h1 h2` >>
  qabbrev_tac `G0 = f923_G0 Sd D0 D3 i0 X1 X2 v G1 G2 G3 f1 f2` >>
  `is_attr_graph SIG Sd G0 D0` by metis_tac[fagt_9_23_aux_G0] >>
  `is_attr_gmor SIG Sd G0 D0 G3 D3
     (FST (f923_m SIG Sd X1 X2 i0 D0 D3 v G0)) (SND (f923_m SIG Sd X1 X2 i0 D0 D3 v G0))` by
    metis_tac[fagt_9_23_aux_m] >>
  `!s y. s IN SIG.sorts /\ y IN varsum X1 X2 s ==> v s y IN D3.carrier s` by
    (simp[Abbr`v`] >> drule fagt_9_23_aux_vals >> simp[]) >>
  qpat_x_assum `f923_hyp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[f923_hyp_def] >> strip_tac >>
  `is_egmor G1 G3 f1 /\ is_egmor G2 G3 f2` by fs[fagt_8_4_mor_def] >>
  `G0.VG = IMAGE f1.fVG G1.VG UNION IMAGE f2.fVG G2.VG /\
   G0.EG = IMAGE f1.fEG G1.EG UNION IMAGE f2.fEG G2.EG /\
   G0.ENA = IMAGE f1.fENA G1.ENA UNION IMAGE f2.fENA G2.ENA /\
   G0.EEA = IMAGE f1.fEEA G1.EEA UNION IMAGE f2.fEEA G2.EEA /\
   G0.sourceG = G3.sourceG /\ G0.targetG = G3.targetG /\
   G0.sourceNA = G3.sourceNA /\ G0.sourceEA = G3.sourceEA /\
   G0.targetNA = (\a. f923_tgt Sd D3 i0 X1 X2 v (G3.targetNA a)) /\
   G0.targetEA = (\a. f923_tgt Sd D3 i0 X1 X2 v (G3.targetEA a))` by
    simp[Abbr`G0`, f923_G0_def] >>
  qabbrev_tac `e1 = f923_lift Sd G1 D1 f1 (f923_eD SIG X1 iX1 D1 D0 i0 X1 X2 v INL)` >>
  qabbrev_tac `e2 = f923_lift Sd G2 D2 f2 (f923_eD SIG X2 iX2 D2 D0 i0 X1 X2 v INR)` >>
  qabbrev_tac `mm = f923_m SIG Sd X1 X2 i0 D0 D3 v G0` >>
  `is_attr_gmor SIG Sd G1 D1 G0 D0 (FST e1) (SND e1)` by
    (simp[Abbr`e1`] >> irule fagt_9_23_aux_e >> simp[] >>
     qexistsl_tac [`D3`,`G3`,`h1`] >> fs[fagt_8_1_egmor_def] >>
     simp[Abbr`v`, c922_asg_def, varsum_def]) >>
  `is_attr_gmor SIG Sd G2 D2 G0 D0 (FST e2) (SND e2)` by
    (simp[Abbr`e2`] >> irule fagt_9_23_aux_e >> simp[] >>
     qexistsl_tac [`D3`,`G3`,`h2`] >> fs[fagt_8_1_egmor_def] >>
     simp[Abbr`v`, c922_asg_def, varsum_def]) >>
  qexistsl_tac [`G0`, `FST e1`, `SND e1`, `FST e2`, `SND e2`, `FST mm`, `SND mm`] >>
  simp[] >>
  `(FST mm).fVG = (\x. if x IN G0.VG then x else ARB) /\
   (FST mm).fEG = (\x. if x IN G0.EG then x else ARB) /\
   (FST mm).fENA = (\x. if x IN G0.ENA then x else ARB) /\
   (FST mm).fEEA = (\x. if x IN G0.EEA then x else ARB) /\
   SND mm = f923_pull SIG (varsum X1 X2) i0 D0 D3 v` by
    simp[Abbr`mm`, f923_m_def, f923_lift_def] >>
  `(FST e1).fVG = f1.fVG /\ (FST e1).fEG = f1.fEG /\
   (FST e1).fENA = f1.fENA /\ (FST e1).fEEA = f1.fEEA /\
   SND e1 = f923_eD SIG X1 iX1 D1 D0 i0 X1 X2 v INL` by
    simp[Abbr`e1`, f923_lift_def] >>
  `(FST e2).fVG = f2.fVG /\ (FST e2).fEG = f2.fEG /\
   (FST e2).fENA = f2.fENA /\ (FST e2).fEEA = f2.fEEA /\
   SND e2 = f923_eD SIG X2 iX2 D2 D0 i0 X1 X2 v INR` by
    simp[Abbr`e2`, f923_lift_def] >>
  rpt conj_tac
  >- (`(AGraphs SIG Sd).comp (G1,D1) (G0,D0) (G3,D3) (FST mm,SND mm) (FST e1,SND e1) =
       (f1,h1)` suffices_by simp[] >>
      irule fagt_9_23_aux_comp >> simp[] >> rpt strip_tac >>
      TRY (rw[] >> fs[fagt_8_1_egmor_def] >> metis_tac[] >> NO_TAC) >>
      irule fagt_9_23_aux_dcomp >> simp[] >>
      simp[c922_asg_def, varsum_def, Abbr`v`] >> fs[fagt_8_4_mor_def])
  >- (`(AGraphs SIG Sd).comp (G2,D2) (G0,D0) (G3,D3) (FST mm,SND mm) (FST e2,SND e2) =
       (f2,h2)` suffices_by simp[] >>
      irule fagt_9_23_aux_comp >> simp[] >> rpt strip_tac >>
      TRY (rw[] >> fs[fagt_8_1_egmor_def] >> metis_tac[] >> NO_TAC) >>
      irule fagt_9_23_aux_dcomp >> simp[] >>
      simp[c922_asg_def, varsum_def, Abbr`v`] >> fs[fagt_8_4_mor_def])
  >- (simp[f923_jsurj_def] >> metis_tac[])
  >> simp[f923_inj_def, INJ_DEF] >> fs[fagt_8_1_egmor_def] >> metis_tac[]
QED
