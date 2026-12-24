Theory hlr4_11c4

Ancestors hlr4_20f hlr4_20 hlr4_13 hlr4_6 hlr4_4 hlr4_1 catA_1

(* Claim 4.11-c4 p87 l28 | deps: Def 4.9, Fact 4.20, Def 4.13 | proof: elsewhere *)
Theorem fagt_4_11_c4:
  (INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
   is_weak_adhesive_hlr_category
     (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
     enets_M) /\
  ((?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
   ~is_adhesive_hlr_category
      (tag_cat (ElemNets : (('p,'p,'t,'t) enmor, ('p,'t) enet) cat))
      enets_M)
Proof
  ACCEPT_TAC fagt_4_20
QED
