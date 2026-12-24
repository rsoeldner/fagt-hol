Theory agraph12_7u1

Ancestors agraph12_5 agraph12_4 hlr7_8 agraph12_1u1

(* Def 12.7-u1 p242 l28 | deps: Assum 12.1-u1, Def 12.4, Def 7.8 | proof: book *)
Definition fagt_12_7_u1_def:
  agraph_nacon_sat DSIG Sd zc TG Mp L G m X x I Cf xif <=>
    nacon_sat (AGraphs_ATG DSIG Sd zc TG) Mp L G m X x I Cf xif
End
