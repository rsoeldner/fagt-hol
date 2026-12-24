Theory case13_17

Ancestors catA_1b case13_16 case13_14 case13_8 case13_1 agraph9_8 agraph8_6 agraph8_4 agraph8_1 catA_1 pred_set

(* Def 13.17 p273 l32 | deps: Def 13.16, Def 9.8, Lem 13.13, Assum 12.1-u1, Def 12.5, Def 13.8, Def 8.6 | proof: book *)
Definition fagt_13_17_def:
  fagt_13_17 SIG Sd zc TG Ig A Mp L K R l r tL NACbar G tyG m <=>
    gluing_condition_AGraphs SIG Sd L K R G l r m /\
    egmor_comp (FST L) tyG (FST m) = tL /\
    (!N n tN o'.
       (N,n,tN) IN NACbar /\ o' IN Mp /\
       o' IN (AGraphs SIG Sd).hom N G /\
       (AGraphs SIG Sd).comp L N G o' n = m /\
       egmor_comp (FST N) tyG (FST o') = tN ==> F)
End

(* Def 13.17 p274 l1 | deps: Def 13.17, Lem 13.13 | proof: book *)
Definition fagt_13_17_trans_def:
  fagt_13_17_trans SIG Sd zc TG Ig A Mp L K R l r tL tK tR NACbar G tyG m D H
      k l' r' m' tyD tyH <=>
    fagt_13_17 SIG Sd zc TG Ig A Mp L K R l r tL NACbar G tyG m /\
    is_pushout (AGraphs SIG Sd) (K,L,D,G) (l,k) (l',m) /\
    is_pushout (AGraphs SIG Sd) (K,R,D,H) (r,k) (r',m') /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST D) (SND D) tyD /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH /\
    egmor_comp (FST D) tyG (FST l') = tyD /\
    egmor_comp (FST K) tyD (FST k) = tK /\
    egmor_comp (FST D) tyH (FST r') = tyD /\
    egmor_comp (FST R) tyH (FST m') = tR
End
