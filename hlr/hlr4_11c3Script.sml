Theory hlr4_11c3

Ancestors hlr4_19 catA_1

(* Claim 4.11-c3 p87 l25 | deps: Def 4.9, Fact 4.19 | proof: own *)
Theorem fagt_4_11_c3:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  is_adhesive_hlr_category
    (tag_cat (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat))
    sig_M
Proof
  metis_tac[fagt_4_19]
QED
