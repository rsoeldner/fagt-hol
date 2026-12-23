Theory agraph12_23

Ancestors agraph12_14u1 agraph12_15 agraph12_5 agraph9_19u1 catA_1b catA_1 pred_set

(* Def 12.23 p254 l44 | deps: Assum 12.14-u1, Def 12.15, Def 9.4, Def 8.10, Def A.17, Def 12.5 | proof: book *)
Definition fagt_12_23_def:
  agraph_tracking DSIG Sd TG Mp L R G H r m ms d <=>
    r IN (AGraphs_ATG DSIG Sd TG).hom L R /\
    m IN (AGraphs_ATG DSIG Sd TG).hom L G /\
    r IN agraphs_atg_M DSIG Sd TG /\ m IN Mp /\
    is_pushout (AGraphs_ATG DSIG Sd TG) (L,R,G,H) (r,m) (d,ms) /\
    d IN agraphs_atg_M DSIG Sd TG /\ ms IN Mp
End

(* Def 12.23 p255 l14 | deps: Def 12.23, Def A.17 | proof: book *)
Definition fagt_12_23_ess_def:
  agraph_essential_match DSIG Sd TG L G0 H1 d1 m0 m1 <=>
    d1 IN (AGraphs_ATG DSIG Sd TG).hom G0 H1 /\
    d1 IN agraphs_atg_M DSIG Sd TG /\
    m0 IN (AGraphs_ATG DSIG Sd TG).hom L G0 /\
    m1 IN (AGraphs_ATG DSIG Sd TG).hom L H1 /\
    (AGraphs_ATG DSIG Sd TG).comp L G0 H1 d1 m0 = m1
End
