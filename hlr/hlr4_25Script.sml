Theory hlr4_25

Ancestors hlr4_25g hlr4_25u1 hlr4_24u1 hlr4_21u1 agraph11_11 hlr4_13 algB_14 algB_7 algB_1 catA_1

(* Fact 4.25 p95 l38 | deps: Def 4.25-u1, Def 4.13, Fact 4.21, Lem A.40, Thm 4.15 | proof: own *)
Theorem fagt_4_25:
  !SP A.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) ==>
    is_weak_adhesive_hlr_category
      (tag_cat (AHLNets SP A :
                  (('p,'p,'t,'t) ptmor, ('a,'o,'p,'s,'t,'v) ahlnet) cat))
      ahlnets_M
Proof
  rpt strip_tac >> irule fagt_4_25_aux_weak >> asm_rewrite_tac[]
QED
