Theory hlr5_27

Ancestors hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* Def 5.27 p123 l9 | deps: Def 4.9, Def 4.13, Thm 4.26, Def A.17, Def A.22 | proof: book *)
Definition fagt_5_27_def:
  has_M_Mprime_po_pb_decomp C M Mp <=>
    !A B Cc D E F k l r s u v w.
      A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
      D IN C.obj /\ E IN C.obj /\ F IN C.obj /\
      k IN C.hom A B /\ l IN C.hom A Cc /\
      r IN C.hom B E /\ s IN C.hom B D /\
      u IN C.hom Cc D /\ v IN C.hom E F /\ w IN C.hom D F /\
      C.comp A B D s k = C.comp A Cc D u l /\
      C.comp B E F v r = C.comp B D F w s /\
      l IN M /\ w IN Mp /\
      is_pushout C (A,E,Cc,F)
        (C.comp A B E r k, l)
        (C.comp Cc D F w u, v) /\
      is_pullback C (B,E,D,F) (w,v) (r,s) ==>
      is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
      is_pushout C (B,E,D,F) (r,s) (w,v) /\
      is_pullback C (A,B,Cc,D) (u,s) (k,l) /\
      is_pullback C (B,E,D,F) (w,v) (r,s)
End
