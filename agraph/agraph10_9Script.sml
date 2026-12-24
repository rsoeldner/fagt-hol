Theory agraph10_9

Ancestors agraph10_7 agraph10_2 agraph8_8 hlr6_12 hlr6_1 catA_1 pred_set

(* Def 10.9 p213 l43 | deps: Def 10.2, Def 6.1, Fact 10.7, Def 10.5, Def 8.10, Def 6.12 | proof: book *)
Definition fagt_10_9_def:
  attr_consistent SIG Sd zc TG ts G0 D Gn d0 dn G0' k0 <=>
    attr_derived_span SIG Sd zc TG ts G0 D Gn d0 dn /\
    G0' IN (AGraphs_ATG SIG Sd zc TG).obj /\
    k0 IN (AGraphs_ATG SIG Sd zc TG).hom G0 G0' /\
    ?B Cc b0 u c b.
      is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
        G0 G0' k0 B Cc b0 u c /\
      b IN (AGraphs_ATG SIG Sd zc TG).hom B D /\ b IN agraphs_atg_M SIG Sd zc TG /\
      (AGraphs_ATG SIG Sd zc TG).comp B D G0 d0 b = b0
End
