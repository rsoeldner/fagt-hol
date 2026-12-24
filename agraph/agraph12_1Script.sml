Theory agraph12_1

Ancestors agraph12_1u1 hlr7_2 catA_1

(* Def 12.1 p238 l10 | deps: Assum 12.1-u1, Def 8.7, Def 3.39, Def 7.2 | proof: book *)
Definition fagt_12_1_def:
  agraph_con_sat DSIG Sd zc TG Mp G c <=>
    con_sat (AGraphs_ATG DSIG Sd zc TG) Mp G c
End
