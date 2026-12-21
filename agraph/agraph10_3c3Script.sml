Theory agraph10_3c3

Ancestors agraph8_1 pred_set pair

(* Constr 10.3-c3 p209 l17 | deps: Fact 2.23, Def 8.4 | proof: own *)
Definition fagt_10_3_c3_def:
  fagt_10_3_c3 A B f g =
    <| VG := {(a,b) | a IN A.VG /\ b IN B.VG /\ f.fVG a = g.fVG b} ;
       VD := {(a,b) | a IN A.VD /\ b IN B.VD /\ f.fVD a = g.fVD b} ;
       EG := {(a,b) | a IN A.EG /\ b IN B.EG /\ f.fEG a = g.fEG b} ;
       ENA := {(a,b) | a IN A.ENA /\ b IN B.ENA /\ f.fENA a = g.fENA b} ;
       EEA := {(a,b) | a IN A.EEA /\ b IN B.EEA /\ f.fEEA a = g.fEEA b} ;
       sourceG := (\(a,b). (A.sourceG a, B.sourceG b)) ;
       targetG := (\(a,b). (A.targetG a, B.targetG b)) ;
       sourceNA := (\(a,b). (A.sourceNA a, B.sourceNA b)) ;
       targetNA := (\(a,b). (A.targetNA a, B.targetNA b)) ;
       sourceEA := (\(a,b). (A.sourceEA a, B.sourceEA b)) ;
       targetEA := (\(a,b). (A.targetEA a, B.targetEA b)) |>
End

(* the two projections of the pullback E-graph *)
Definition pb_proj1_def:
  pb_proj1 A B f g =
    <| fVG := (\p. if p IN (fagt_10_3_c3 A B f g).VG then FST p else ARB) ;
       fVD := (\p. if p IN (fagt_10_3_c3 A B f g).VD then FST p else ARB) ;
       fEG := (\p. if p IN (fagt_10_3_c3 A B f g).EG then FST p else ARB) ;
       fENA := (\p. if p IN (fagt_10_3_c3 A B f g).ENA then FST p else ARB) ;
       fEEA := (\p. if p IN (fagt_10_3_c3 A B f g).EEA then FST p else ARB) |>
End

Definition pb_proj2_def:
  pb_proj2 A B f g =
    <| fVG := (\p. if p IN (fagt_10_3_c3 A B f g).VG then SND p else ARB) ;
       fVD := (\p. if p IN (fagt_10_3_c3 A B f g).VD then SND p else ARB) ;
       fEG := (\p. if p IN (fagt_10_3_c3 A B f g).EG then SND p else ARB) ;
       fENA := (\p. if p IN (fagt_10_3_c3 A B f g).ENA then SND p else ARB) ;
       fEEA := (\p. if p IN (fagt_10_3_c3 A B f g).EEA then SND p else ARB) |>
End

(* Constr 10.3-c3 p209 l17 | deps: Fact 2.23, Def 8.4 | proof: own *)
Theorem fagt_10_3_c3_thm:
  wf_egraph A /\ wf_egraph B /\ is_egmor A C f /\ is_egmor B C g ==>
  wf_egraph (fagt_10_3_c3 A B f g) /\
  is_egmor (fagt_10_3_c3 A B f g) A (pb_proj1 A B f g) /\
  is_egmor (fagt_10_3_c3 A B f g) B (pb_proj2 A B f g)
Proof
  strip_tac >> rpt conj_tac
  >- (fs[fagt_8_1_def, fagt_8_1_egmor_def, fagt_10_3_c3_def] >>
      rpt conj_tac >> rpt gen_tac >> Cases_on `e` >>
      simp[] >> strip_tac >> res_tac >>
      fs[fagt_8_1_egmor_def] >> res_tac >> gvs[])
  >- (fs[fagt_8_1_def, fagt_8_1_egmor_def, fagt_10_3_c3_def, pb_proj1_def] >>
      rpt conj_tac >> rpt gen_tac >> TRY (Cases_on `v`) >> TRY (Cases_on `e`) >>
      simp[] >> rw[] >> gvs[] >> rw[] >> gvs[])
  >- (fs[fagt_8_1_def, fagt_8_1_egmor_def, fagt_10_3_c3_def, pb_proj2_def] >>
      rpt conj_tac >> rpt gen_tac >> TRY (Cases_on `v`) >> TRY (Cases_on `e`) >>
      simp[] >> rw[] >> gvs[] >> rw[] >> gvs[])
QED
