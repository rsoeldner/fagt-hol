Theory hlr5_25

Ancestors catA_1 pred_set

(* Def 5.25 p122 l21 | deps: Def 4.9, Def 4.13 | proof: book *)
Definition fagt_5_25_def:
  has_pair_factorization C E' M' <=>
    !A1 A2 Cc f1 f2.
      A1 IN C.obj /\ A2 IN C.obj /\ Cc IN C.obj /\
      f1 IN C.hom A1 Cc /\ f2 IN C.hom A2 Cc ==>
      ?K e1 e2 m.
        K IN C.obj /\ e1 IN C.hom A1 K /\ e2 IN C.hom A2 K /\
        m IN C.hom K Cc /\ (e1,e2) IN E' /\ m IN M' /\
        C.comp A1 K Cc m e1 = f1 /\ C.comp A2 K Cc m e2 = f2
End
