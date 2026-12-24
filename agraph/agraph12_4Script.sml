Theory agraph12_4

Ancestors agraph12_1u1 hlr7_6 hlr5_2 agraph11_5

(* Def 12.4 p240 l17 | deps: Assum 12.1-u1, Def 8.7, Def 9.1, Def 9.2, Def 3.50, Def 7.6 | proof: book *)
Definition fagt_12_4_def:
  agraph_acon_sat DSIG Sd zc TG Mp L G m acc <=>
    acon_sat (AGraphs_ATG DSIG Sd zc TG) Mp L G m acc
End

(* Def 12.4 p240 l50 | deps: Def 12.4, Def 5.2 | proof: book *)
Definition fagt_12_4_trans_def:
  agraph_ac_trans_sat DSIG Sd zc TG Mp (L,K,R,l,r) (AL,AR) (G,D,H) (m,k,n,f,g) <=>
    is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)
      (L,K,R,l,r) (G,D,H) (m,k,n,f,g) /\
    agraph_acon_sat DSIG Sd zc TG Mp L G m AL /\
    agraph_acon_sat DSIG Sd zc TG Mp R H n AR
End
