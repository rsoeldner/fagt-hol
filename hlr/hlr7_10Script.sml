Theory hlr7_10

Ancestors hlr7_6 hlr5_2

(* Def 7.10 p156 l11 | deps: Def 7.6, Def 5.1, Def 5.2 | proof: book *)
Definition fagt_7_10_def:
  satisfies_appcond_prod (C : ('o,'m) cat) M Mp
    (L,K,R,l,r) (G,D,H) (m,k,n,f,g) AL AR <=>
    is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) /\
    acon_sat C Mp L G m AL /\
    acon_sat C Mp R H n AR
End
