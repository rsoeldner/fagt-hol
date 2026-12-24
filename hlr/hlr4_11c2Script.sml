Theory hlr4_11c2

Ancestors hlr4_17

(* Claim 4.11-c2 p87 l22 | deps: Def 4.9, Fact 4.17 | proof: own *)
Theorem fagt_4_11_c2:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category
    (tag_cat (HyperGraphs : (('e,'e,'v,'v) hmor, ('e,'v) hgraph) cat))
    hgraphs_M
Proof
  simp[fagt_4_17]
QED
