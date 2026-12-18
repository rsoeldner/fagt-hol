Theory graph3_12u1

Ancestors graph2_2 graph3_2

(* Def 3.12-u1 p45 l43 | deps: Def 2.16, Def 3.7 | proof: book *)
Definition fagt_3_12_u1_def:
  is_po_complement C (K,L,G) l m (D,k,f) <=>
    is_pushout C (K,L,D,G) (l,k) (f,m)
End
