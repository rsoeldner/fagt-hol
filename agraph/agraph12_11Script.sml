Theory agraph12_11

Ancestors agraph12_7u2 agraph12_4 hlr7_16 agraph11_5

(* Def 12.11 p245 l30 | deps: Assum 12.7-u2, Def 9.1, Def 12.4, Def 7.16, Thm 4.26 | proof: book *)
Definition fagt_12_11_def:
  agraph_lp_acon DSIG Sd zc TG Mp (L,K,R,l,r) acc =
    lp_acon (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp L K R l r acc
End
