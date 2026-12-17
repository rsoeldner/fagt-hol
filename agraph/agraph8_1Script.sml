Theory agraph8_1

Ancestors pred_set catA_1

Datatype:
  egraph = <| VG : 'vg set ;
              EG : 'eg set ;
              VD : 'vd set ;
              ENA : 'ena set ;
              EEA : 'eea set ;
              sourceG : 'eg -> 'vg ;
              targetG : 'eg -> 'vg ;
              sourceNA : 'ena -> 'vg ;
              targetNA : 'ena -> 'vd ;
              sourceEA : 'eea -> 'eg ;
              targetEA : 'eea -> 'vd |>
End

Datatype:
  egmor = <| fVG : 'vg1 -> 'vg2 ;
             fVD : 'vd1 -> 'vd2 ;
             fEG : 'eg1 -> 'eg2 ;
             fENA : 'ena1 -> 'ena2 ;
             fEEA : 'eea1 -> 'eea2 |>
End

(* Def 8.1 p172 l17 | deps: Def 2.1 | proof: book *)
Definition fagt_8_1_def:
  wf_egraph (G : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) <=>
    (!e. e IN G.EG ==> G.sourceG e IN G.VG) /\
    (!e. e IN G.EG ==> G.targetG e IN G.VG) /\
    (!e. e IN G.ENA ==> G.sourceNA e IN G.VG) /\
    (!e. e IN G.ENA ==> G.targetNA e IN G.VD) /\
    (!e. e IN G.EEA ==> G.sourceEA e IN G.EG) /\
    (!e. e IN G.EEA ==> G.targetEA e IN G.VD)
End

Definition fagt_8_1_egmor_def:
  is_egmor
    (G1 : ('vg1, 'eg1, 'vd1, 'ena1, 'eea1) egraph)
    (G2 : ('vg2, 'eg2, 'vd2, 'ena2, 'eea2) egraph)
    f <=>
    (!v. v IN G1.VG ==> f.fVG v IN G2.VG) /\
    (!v. v IN G1.VD ==> f.fVD v IN G2.VD) /\
    (!e. e IN G1.EG ==> f.fEG e IN G2.EG) /\
    (!e. e IN G1.ENA ==> f.fENA e IN G2.ENA) /\
    (!e. e IN G1.EEA ==> f.fEEA e IN G2.EEA) /\
    (!v. v NOTIN G1.VG ==> f.fVG v = ARB) /\
    (!v. v NOTIN G1.VD ==> f.fVD v = ARB) /\
    (!e. e NOTIN G1.EG ==> f.fEG e = ARB) /\
    (!e. e NOTIN G1.ENA ==> f.fENA e = ARB) /\
    (!e. e NOTIN G1.EEA ==> f.fEEA e = ARB) /\
    (!e. e IN G1.EG ==> f.fVG (G1.sourceG e) = G2.sourceG (f.fEG e)) /\
    (!e. e IN G1.EG ==> f.fVG (G1.targetG e) = G2.targetG (f.fEG e)) /\
    (!e. e IN G1.ENA ==> f.fVG (G1.sourceNA e) = G2.sourceNA (f.fENA e)) /\
    (!e. e IN G1.ENA ==> f.fVD (G1.targetNA e) = G2.targetNA (f.fENA e)) /\
    (!e. e IN G1.EEA ==> f.fEG (G1.sourceEA e) = G2.sourceEA (f.fEEA e)) /\
    (!e. e IN G1.EEA ==> f.fVD (G1.targetEA e) = G2.targetEA (f.fEEA e))
End

(* aux for 8.3 *)
Definition egmor_id_def:
  egmor_id (G : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) =
    <| fVG := (\v. if v IN G.VG then v else ARB); fVD := (\v. if v IN G.VD then v else ARB);
       fEG := (\e. if e IN G.EG then e else ARB); fENA := (\e. if e IN G.ENA then e else ARB);
       fEEA := (\e. if e IN G.EEA then e else ARB) |>
End

Definition egmor_comp_def:
  egmor_comp (G1 : ('vg1, 'eg1, 'vd1, 'ena1, 'eea1) egraph) g f =
    <| fVG := (\v. if v IN G1.VG then g.fVG (f.fVG v) else ARB);
       fVD := (\v. if v IN G1.VD then g.fVD (f.fVD v) else ARB);
       fEG := (\e. if e IN G1.EG then g.fEG (f.fEG e) else ARB);
       fENA := (\e. if e IN G1.ENA then g.fENA (f.fENA e) else ARB);
       fEEA := (\e. if e IN G1.EEA then g.fEEA (f.fEEA e) else ARB) |>
End

(* Def 8.3 p173 l10 | deps: Def 8.1 | proof: book *)
Definition fagt_8_3_def:
  EGraphs =
    <| obj := {G | wf_egraph G};
       hom := \G1 G2. {f | is_egmor G1 G2 f};
       id := \G. egmor_id G;
       comp := \G1 G2 G3 g f. egmor_comp G1 g f |>
End
