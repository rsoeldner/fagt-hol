Theory hlr7_22

Ancestors hlr7_21u1 hlr7_2

(* Def 7.22 p164 l28 | deps: Def 7.21-u1, Def 7.2, Def 7.10, Def 5.2 | proof: book *)
Definition fagt_7_22_def:
  c_guaranteeing C M Mp p A c <=>
    !G D H t. ext_direct_trans C M Mp p A (G,D,H) t ==> con_sat C Mp H c
End

(* Def 7.22 p164 l31 | deps: Def 7.21-u1, Def 7.2, Def 7.10, Def 5.2 | proof: book *)
Definition fagt_7_22_preserving_def:
  c_preserving C M Mp p A c <=>
    !G D H t. ext_direct_trans C M Mp p A (G,D,H) t ==>
              con_sat C Mp G c ==> con_sat C Mp H c
End
