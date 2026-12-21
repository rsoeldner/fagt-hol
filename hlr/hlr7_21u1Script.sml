Theory hlr7_21u1

Ancestors hlr7_10 hlr5_1

(* Def 7.21-u1 p164 l19 | deps: Def 5.1, Def 5.2, Def 7.10 | proof: book *)
Definition fagt_7_21_u1_def:
  is_ext_prod (C : ('o,'m) cat) M L K R l r AL AR <=>
    is_production C M L K R l r
End

(* aux for 7.21-u1 *)
Definition fagt_7_21_u1_trans_def:
  is_ext_direct_trans (C : ('o,'m) cat) M Mp
    (L,K,R,l,r) (G,D,H) (m,k,n,f,g) AL AR <=>
    is_ext_prod C M L K R l r AL AR /\
    satisfies_appcond_prod C M Mp (L,K,R,l,r) (G,D,H) (m,k,n,f,g) AL AR
End
