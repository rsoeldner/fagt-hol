Theory hlr7_21u1

Ancestors hlr7_10

(* Def 7.21-u1 p164 l19 | deps: Def 5.1, Def 5.2, Def 7.10 | proof: book *)
Definition fagt_7_21_u1_def:
  ext_direct_trans C M Mp
    (L,K,R,l,r) (AL, AR)
    (G,D,H) (m,k,n,f,g) <=>
    satisfies_appcond_prod C M Mp (L,K,R,l,r) (G,D,H) (m,k,n,f,g) AL AR
End
