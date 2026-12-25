Theory hlr4_21

Ancestors hlr4_21h hlr4_21g hlr4_21u1 agraph11_11 hlr4_13 hlr4_4 hlr4_1 catA_1

(* Fact 4.21 p92 l3 | deps: Def 4.21-u1, Def 4.9, Def 4.13, Def 4.1, Lem A.40 | proof: own *)
Theorem fagt_4_21:
  (INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
   is_weak_adhesive_hlr_category
     (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat))
     ptnets_M) /\
  ((?(a:'p) b c d. a <> b /\ a <> c /\ a <> d /\ b <> c /\ b <> d /\ c <> d) ==>
   ~is_adhesive_hlr_category
      (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat))
      ptnets_M)
Proof
  conj_tac
  >- metis_tac[fagt_4_21_aux_weak]
  >> disch_then (ACCEPT_TAC o MATCH_MP fagt_4_21_aux_63)
QED
