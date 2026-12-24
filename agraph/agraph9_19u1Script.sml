Theory agraph9_19u1

Ancestors agraph8_10 agraph8_8 agraph8_7 agraph8_6 catA_1b catA_1 pred_set

(* aux for 9.19-u1: M of Def 8.10 as a class of morphisms of AGraphs_ATG *)
Definition ag919_M_def:
  ag919_M SIG Sd zc TG =
    {h | ?P m Q. h = (P,(m,Q)) /\
         is_M_typed_mor SIG Sd zc TG (FST P) (SND P) (FST Q) (SND Q) m}
End

(* Assum 9.19-u1 p195 l3 | deps: Def 8.10, Def A.17, Def A.22, Def 5.25 | proof: book *)
Definition fagt_9_19_u1_def:
  closed_under_po_pb_along_M C M M' <=>
    !A B Cc D m f g n.
      m IN M /\ n IN M /\
      m IN C.hom A B /\ f IN C.hom A Cc /\
      g IN C.hom B D /\ n IN C.hom Cc D /\
      C.comp A B D g m = C.comp A Cc D n f ==>
      ((is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ f IN M' ==> g IN M') /\
       (is_pullback C (A,B,Cc,D) (n,g) (m,f) /\ g IN M' ==> f IN M'))
End
