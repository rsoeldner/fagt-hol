Theory hlr4_14c3

Ancestors hlr4_25

(* Claim 4.14-c3 p88 l9 | deps: Def 4.13, Fact 4.25 | proof: book *)
Theorem fagt_4_14_c3:
  !SP A.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
    is_weak_adhesive_hlr_category
      (tag_cat (AHLNets SP A :
                  (('p,'p,'t,'t) ptmor, ('a,'o,'p,'s,'t,'v) ahlnet) cat))
      ahlnets_M
Proof
  rpt strip_tac >> irule fagt_4_25 >> asm_rewrite_tac[]
QED
