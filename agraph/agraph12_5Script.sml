Theory agraph12_5

Ancestors agraph12_4 hlr7_8 agraph12_1u1

(* Def 12.5 p241 l8 | deps: Assum 12.1-u1, Def 12.4, Def 7.8 | proof: book *)
Definition fagt_12_5_def:
  agraph_nac_sat DSIG Sd zc TG Mp L G m X x <=>
    nac_sat (AGraphs_ATG DSIG Sd zc TG) Mp L G m X x
End
