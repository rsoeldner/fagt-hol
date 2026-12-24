Theory case13_14

Ancestors case13_8 case13_1 agraph8_4 agraph8_1 pred_set

(* Def 13.14 p272 l21 | deps: Def 13.8, Def 13.1, Def 8.4 | proof: book *)
Definition fagt_13_14_def:
  fagt_13_14 SIG Sd zc TG Ig A G D ty' ty <=>
    is_clan_morphism SIG Sd zc TG Ig A G D ty /\
    is_clan_morphism SIG Sd zc TG Ig A G D ty' /\
    (!n. n IN G.VG ==> ty'.fVG n IN clan Ig (ty.fVG n)) /\
    (!v. v IN G.VD ==> ty'.fVD v = ty.fVD v) /\
    (!e. e IN G.EG ==> ty'.fEG e = ty.fEG e) /\
    (!e. e IN G.ENA ==> ty'.fENA e = ty.fENA e) /\
    (!e. e IN G.EEA ==> ty'.fEEA e = ty.fEEA e)
End
