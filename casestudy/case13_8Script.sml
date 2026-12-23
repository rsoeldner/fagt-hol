Theory case13_8

Ancestors case13_1 case13_1u1 agraph8_7 agraph8_4 agraph8_1 algB_11 graph2_1 pred_set

(* Def 13.8 p266 l7 | deps: Def 13.1, Def 8.1, Def 8.4, Def 13.1-u1, Def B.11, Def 8.7 | proof: book *)
Definition fagt_13_8_def:
  is_clan_morphism SIG Sd zc TG I A
      (G : ('vg, 'eg, 'vd, 'ena, 'eea) egraph) D ty <=>
    is_atgi SIG Sd zc TG I A /\
    is_attr_graph SIG Sd G D /\
    (* component types *)
    (!v. v IN G.VG ==> ty.fVG v IN TG.VG) /\
    (!v. v IN G.VD ==> ty.fVD v IN TG.VD) /\
    (!e. e IN G.EG ==> ty.fEG e IN TG.EG) /\
    (!e. e IN G.ENA ==> ty.fENA e IN TG.ENA) /\
    (!e. e IN G.EEA ==> ty.fEEA e IN TG.EEA) /\
    (* 1: data nodes of sort s are typed by its representative zc s *)
    (!s d. s IN Sd /\ d IN D.carrier s ==> ty.fVD d = zc s) /\
    (* 2, 3: graph edges, ends in clans *)
    (!e. e IN G.EG ==>
         ty.fVG (G.sourceG e) IN clan I (TG.sourceG (ty.fEG e))) /\
    (!e. e IN G.EG ==>
         ty.fVG (G.targetG e) IN clan I (TG.targetG (ty.fEG e))) /\
    (* 4, 5: node attribute edges *)
    (!e. e IN G.ENA ==>
         ty.fVG (G.sourceNA e) IN clan I (TG.sourceNA (ty.fENA e))) /\
    (!e. e IN G.ENA ==>
         ty.fVD (G.targetNA e) = TG.targetNA (ty.fENA e)) /\
    (* 6, 7: edge attribute edges *)
    (!e. e IN G.EEA ==>
         ty.fEG (G.sourceEA e) = TG.sourceEA (ty.fEEA e)) /\
    (!e. e IN G.EEA ==>
         ty.fVD (G.targetEA e) = TG.targetEA (ty.fEEA e))
End

(* Def 13.8 p266 l34 | deps: Def 13.8 | proof: book *)
Definition fagt_13_8_concrete_def:
  is_concrete_clan_morphism SIG Sd zc TG I A G D ty <=>
    is_clan_morphism SIG Sd zc TG I A G D ty /\
    (!n. n IN G.VG ==> ty.fVG n NOTIN A)
End
