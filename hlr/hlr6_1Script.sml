Theory hlr6_1

Ancestors catA_1b catA_1 graph2_2 pred_set

(* Def 6.1 p126 l3 | deps: Def 4.9, Def 4.13, Def A.17, Def A.20 | proof: book *)
Definition fagt_6_1_def:
  is_initial_pushout C M A A' f B Cc b u c <=>
    A IN C.obj /\ A' IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A A' /\ b IN C.hom B A /\ u IN C.hom B Cc /\
    c IN C.hom Cc A' /\ b IN M /\
    is_pushout C (B,A,Cc,A') (b,u) (c,f) /\
    (!D E b' v c'.
       D IN C.obj /\ E IN C.obj /\
       b' IN C.hom D A /\ v IN C.hom D E /\ c' IN C.hom E A' /\
       b' IN M /\ is_pushout C (D,A,E,A') (b',v) (c',f) ==>
       ?!p.
         let bs = FST p; cs = SND p in
         bs IN C.hom B D /\ cs IN C.hom Cc E /\ bs IN M /\ cs IN M /\
         C.comp B D A b' bs = b /\ C.comp Cc E A' c' cs = c /\
         is_pushout C (B,D,Cc,E) (bs,u) (cs,v))
End
