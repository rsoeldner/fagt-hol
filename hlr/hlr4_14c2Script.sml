Theory hlr4_14c2

Ancestors hlr4_24 hlr4_24u1 hlr4_13 agraph11_11 graph2_2 algB_1 catA_1

(* Claim 4.14-c2 p88 l9 | deps: Def 4.13, Fact 4.24, Fact 4.19 | proof: elsewhere *)
Theorem fagt_4_14_c2:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                      ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
    spec_strictM
Proof
  ACCEPT_TAC (CONJUNCT1 fagt_4_24)
QED
