Theory case13_18

Ancestors case13_17 case13_16 case13_14 case13_8 case13_1 agraph9_8 agraph8_6 agraph8_4 agraph8_1 catA_1b catA_1 pred_set

(* Def 13.18 p274 l37 | deps: Def 13.16, Def 13.14, Def 13.17, Def 9.8, Assum 12.1-u1, Def 8.6 | proof: book *)
Definition fagt_13_18_def:
  fagt_13_18 SIG Sd zc TG Ig A Mp L K R l r tyL NAC G tyG m <=>
    gluing_condition_AGraphs SIG Sd L K R G l r m /\
    fagt_13_14 SIG Sd zc TG Ig A (FST L) (SND L) (egmor_comp (FST L) tyG (FST m)) tyL /\
    (!x1 x2. x1 IN (FST K).VG /\ x2 IN (FST K).VG /\
             (FST r).fVG x1 = (FST r).fVG x2 ==>
             (egmor_comp (FST K) (egmor_comp (FST L) tyG (FST m)) (FST l)).fVG x1 =
             (egmor_comp (FST K) (egmor_comp (FST L) tyG (FST m)) (FST l)).fVG x2) /\
    (!N n tyN o'.
       (N,n,tyN) IN NAC /\ o' IN Mp /\
       o' IN (AGraphs SIG Sd).hom N G /\
       (AGraphs SIG Sd).comp L N G o' n = m /\
       fagt_13_14 SIG Sd zc TG Ig A (FST N) (SND N)
         (egmor_comp (FST N) tyG (FST o')) tyN ==> F)
End

(* Def 13.18 p275 l10 | deps: Def 13.18, Def 13.14, Def 8.6 | proof: book *)
Definition fagt_13_18_trans_def:
  fagt_13_18_trans SIG Sd zc TG Ig A Mp L K R l r tyL tyR NAC G tyG m D H
      k l' r' m' tyD tyH <=>
    fagt_13_18 SIG Sd zc TG Ig A Mp L K R l r tyL NAC G tyG m /\
    is_pushout (AGraphs SIG Sd) (K,L,D,G) (l,k) (l',m) /\
    is_pushout (AGraphs SIG Sd) (K,R,D,H) (r,k) (r',m') /\
    tyD = egmor_comp (FST D) tyG (FST l') /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH /\
    (!x'. x' IN (FST D).VG ==> tyH.fVG ((FST r').fVG x') = tyD.fVG x') /\
    (!x'. x' IN (FST D).VD ==> tyH.fVD ((FST r').fVD x') = tyD.fVD x') /\
    (!x'. x' IN (FST D).EG ==> tyH.fEG ((FST r').fEG x') = tyD.fEG x') /\
    (!x'. x' IN (FST D).ENA ==> tyH.fENA ((FST r').fENA x') = tyD.fENA x') /\
    (!x'. x' IN (FST D).EEA ==> tyH.fEEA ((FST r').fEEA x') = tyD.fEEA x') /\
    (!x''. x'' IN (FST R).VG /\
           (FST m').fVG x'' NOTIN IMAGE (FST r').fVG (FST D).VG ==>
           tyH.fVG ((FST m').fVG x'') = tyR.fVG x'') /\
    (!x''. x'' IN (FST R).VD /\
           (FST m').fVD x'' NOTIN IMAGE (FST r').fVD (FST D).VD ==>
           tyH.fVD ((FST m').fVD x'') = tyR.fVD x'') /\
    (!x''. x'' IN (FST R).EG /\
           (FST m').fEG x'' NOTIN IMAGE (FST r').fEG (FST D).EG ==>
           tyH.fEG ((FST m').fEG x'') = tyR.fEG x'') /\
    (!x''. x'' IN (FST R).ENA /\
           (FST m').fENA x'' NOTIN IMAGE (FST r').fENA (FST D).ENA ==>
           tyH.fENA ((FST m').fENA x'') = tyR.fENA x'') /\
    (!x''. x'' IN (FST R).EEA /\
           (FST m').fEEA x'' NOTIN IMAGE (FST r').fEEA (FST D).EEA ==>
           tyH.fEEA ((FST m').fEEA x'') = tyR.fEEA x'')
End
