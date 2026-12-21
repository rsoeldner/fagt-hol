Theory agraph8_11c3

Ancestors agraph8_1 pred_set

(* inverse of f on the set S, ARB outside the image set T *)
Definition set_inv_def:
  set_inv Q0 U f = \y. if y IN U then (@x. x IN Q0 /\ f x = y) else ARB
End

Definition egmor_inv_def:
  egmor_inv G1 G2 f =
    <| fVG := set_inv G1.VG G2.VG f.fVG; fVD := set_inv G1.VD G2.VD f.fVD;
       fEG := set_inv G1.EG G2.EG f.fEG; fENA := set_inv G1.ENA G2.ENA f.fENA;
       fEEA := set_inv G1.EEA G2.EEA f.fEEA |>
End

Theorem set_inv_props[local]:
  BIJ f Q0 U ==>
  (!y. y IN U ==> set_inv Q0 U f y IN Q0 /\ f (set_inv Q0 U f y) = y) /\
  (!x. x IN Q0 ==> set_inv Q0 U f (f x) = x) /\
  (!y. y NOTIN U ==> set_inv Q0 U f y = ARB)
Proof
  strip_tac >> fs[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rpt conj_tac >>
  rpt strip_tac >> simp[set_inv_def]
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (SELECT_ELIM_TAC >> metis_tac[])
  >- (`f x IN U` by res_tac >> simp[] >> SELECT_ELIM_TAC >> metis_tac[])
QED

(* Claim 8.11-c3 p177 l22 | deps: Def 8.4, Def 8.7 | proof: own *)
Theorem fagt_8_11_c3:
  wf_egraph G1 /\ wf_egraph G2 /\ is_egmor G1 G2 f /\
  BIJ f.fVG G1.VG G2.VG /\ BIJ f.fVD G1.VD G2.VD /\ BIJ f.fEG G1.EG G2.EG /\
  BIJ f.fENA G1.ENA G2.ENA /\ BIJ f.fEEA G1.EEA G2.EEA ==>
  is_egmor G2 G1 (egmor_inv G1 G2 f)
Proof
  strip_tac >>
  rpt (qpat_x_assum `BIJ _ _ _` (strip_assume_tac o MATCH_MP set_inv_props o
                                 (fn th => th))) >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def, egmor_inv_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[]
QED
