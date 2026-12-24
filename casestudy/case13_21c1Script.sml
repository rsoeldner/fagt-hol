Theory case13_21c1

Ancestors case13_16 case13_14 case13_8 case13_1 agraph8_1 pred_set

(* Claim 13.21-c1 p277 l3 | deps: Def 13.16, Ex 13.3, Def 13.1, Def 13.8 | proof: own *)
Theorem fagt_13_21_c1:
  !SIG Sd zc TG Ig A L DL K DK R DR lG lD rG rD tyL tyK tyR NAC Figure.
    Figure IN A /\
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (K,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC ==>
    (!x. x IN R.VG /\ x NOTIN IMAGE rG.fVG K.VG ==> tyR.fVG x <> Figure) /\
    (!x. x IN R.VG /\ x NOTIN IMAGE rG.fVG K.VG ==> tyR.fVG x NOTIN A) /\
    (!tL tK tR NACbar.
       fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (K,DK) (R,DR) (lG,lD) (rG,rD)
         (tyL,tyK,tyR) NAC (tL,tK,tR) NACbar ==>
       !x. x IN R.VG /\ x NOTIN IMAGE rG.fVG K.VG ==> tR.fVG x NOTIN A)
Proof
  rpt strip_tac >> gvs[fagt_13_16_concrete] >> gvs[fagt_13_16] >>
  rpt strip_tac >> gvs[] >> first_x_assum drule_all >> simp[] >> metis_tac[]
QED
