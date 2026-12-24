Theory case13_16

Ancestors case13_14 case13_8 case13_1 agraph8_4 agraph8_1 agraph8_6 algB_8 pred_set

(* Def 13.16 p272 l32 | deps: Def 13.14, Def 13.8, Def 13.1, Fact 13.11, Def 8.4, Def 8.6, Def 12.5 | proof: book *)
Definition fagt_13_16:
  fagt_13_16 SIG Sd zc TG Ig A
      (L,DL) (K,DK) (R,DR) (lG,lD) (rG,rD) (tyL,tyK,tyR) NAC <=>
    is_clan_morphism SIG Sd zc TG Ig A L DL tyL /\
    is_clan_morphism SIG Sd zc TG Ig A K DK tyK /\
    is_clan_morphism SIG Sd zc TG Ig A R DR tyR /\
    is_attr_gmor SIG Sd K DK L DL lG lD /\
    is_attr_gmor SIG Sd K DK R DR rG rD /\
    (* type_L o l = type_K = type_R o r *)
    egmor_comp K tyL lG = tyK /\ egmor_comp K tyR rG = tyK /\
    (* created nodes are not typed by abstract types *)
    (!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG K.VG ==> tyR.fVG v NOTIN A) /\
    (* data-preserving l, r *)
    (!s x. x IN DK.carrier s ==> lD s x = x) /\
    (!s x. x IN DK.carrier s ==> rD s x = x) /\
    (!N DN nG nD tyN. (N,DN,(nG,nD),tyN) IN NAC ==>
       is_clan_morphism SIG Sd zc TG Ig A N DN tyN /\
       is_attr_gmor SIG Sd L DL N DN nG nD /\
       (!s x. x IN DL.carrier s ==> nD s x = x) /\
       fagt_13_14 SIG Sd zc TG Ig A L DL (egmor_comp L tyN nG) tyL)
End

(* Def 13.16 p273 l10 | deps: Def 13.16, Def 13.14, Def 13.8 | proof: book *)
Definition fagt_13_16_concrete:
  fagt_13_16_concrete SIG Sd zc TG Ig A
      (L,DL) (K,DK) (R,DR) (lG,lD) (rG,rD) (tyL,tyK,tyR) NAC
      (tL,tK,tR) NACbar <=>
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (K,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A L DL tL /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A K DK tK /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A R DR tR /\
    egmor_comp K tL lG = tK /\ egmor_comp K tR rG = tK /\
    fagt_13_14 SIG Sd zc TG Ig A L DL tL tyL /\
    fagt_13_14 SIG Sd zc TG Ig A K DK tK tyK /\
    fagt_13_14 SIG Sd zc TG Ig A R DR tR tyR /\
    (!v. v IN R.VG /\ v NOTIN IMAGE rG.fVG K.VG ==> tR.fVG v = tyR.fVG v) /\
    (!N DN nG nD tN.
       (N,DN,(nG,nD),tN) IN NACbar <=>
       (?tyN. (N,DN,(nG,nD),tyN) IN NAC /\
              is_concrete_clan_morphism SIG Sd zc TG Ig A N DN tN /\
              egmor_comp L tN nG = tL /\
              fagt_13_14 SIG Sd zc TG Ig A N DN tN tyN))
End
