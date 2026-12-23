Theory agraph8_10

Ancestors agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* Def 8.10 p177 l13 | deps: Def 8.4, Def 8.7, Def 8.1, Def B.9 | proof: book *)
Definition fagt_8_10_def:
  is_M_attr_mor SIG Sd P Q f <=>
    f IN (AGraphs SIG Sd).hom P Q /\
    INJ (FST f).fVG (FST P).VG (FST Q).VG /\
    INJ (FST f).fEG (FST P).EG (FST Q).EG /\
    INJ (FST f).fENA (FST P).ENA (FST Q).ENA /\
    INJ (FST f).fEEA (FST P).EEA (FST Q).EEA /\
    (!s. s IN SIG.sorts ==> BIJ ((SND f) s) ((SND P).carrier s) ((SND Q).carrier s))
End

(* Def 8.10 p177 l17 | deps: Def 8.10, Def 8.7 | proof: book *)
Definition fagt_8_10_typed_def:
  is_M_typed_mor SIG Sd zc TG AG1 t1 AG2 t2 f <=>
    is_typed_attr_gmor SIG Sd zc TG AG1 t1 AG2 t2 f /\
    is_M_attr_mor SIG Sd AG1 AG2 f
End
