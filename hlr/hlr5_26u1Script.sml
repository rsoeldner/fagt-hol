Theory hlr5_26u1

Ancestors catA_1 pred_set

(* Constr 5.26-u1 p122 l38 | deps: Def 5.25, Def A.16, Def A.15, Def A.26 | proof: book *)
Definition fagt_5_26_u1_def:
  is_coprod_pair_fact C E0 M0 A1 A2 Cc f1 f2 K e1 e2 m <=>
    ?S i1 i2 f e.
      is_coproduct C (A1,A2,S) (i1,i2) /\
      Cc IN C.obj /\ f1 IN C.hom A1 Cc /\ f2 IN C.hom A2 Cc /\
      f IN C.hom S Cc /\
      C.comp A1 S Cc f i1 = f1 /\ C.comp A2 S Cc f i2 = f2 /\
      is_em_fact C E0 M0 S Cc K e m f /\
      e1 = C.comp A1 S K e i1 /\ e2 = C.comp A2 S K e i2
End
