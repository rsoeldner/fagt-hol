Theory hlr4_14c1

Ancestors hlr4_21 hlr4_21u1 agraph11_11 hlr4_13 catA_1

(* Claim 4.14-c1 p88 l9 | deps: Def 4.13, Fact 4.21 | proof: elsewhere *)
Theorem fagt_4_14_c1:
  INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat))
    ptnets_M
Proof
  metis_tac[fagt_4_21]
QED
