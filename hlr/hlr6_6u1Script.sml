Theory hlr6_6u1

Ancestors catA_1b catA_1 graph2_2 pred_set

(* Def 6.6-u1 p128 l26 | deps: Def 4.9, Def 4.13, Def A.17, Def A.22 | proof: book *)
Definition fagt_6_6_u1_def:
  po_closed_along_M C M M' <=>
    !A B Cc D m f n g.
      is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
      m IN M /\ n IN M /\ f IN M' ==> g IN M'
End

(* Def 6.6-u1 p128 l31 | deps: Def 4.9, Def 4.13, Def A.17, Def A.22 | proof: book *)
Definition fagt_6_6_u1_pb_def:
  pb_closed_along_M C M M' <=>
    !A B Cc D m f n g.
      is_pullback C (A,B,Cc,D) (n,g) (m,f) /\
      m IN M /\ n IN M /\ g IN M' ==> f IN M'
End
