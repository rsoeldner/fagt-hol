Theory agraph12_3u1

Ancestors agraph12_1 agraph12_1u1 hlr7_2 catA_1

(* Def 12.3-u1 p239 l46 | deps: Assum 12.1-u1, Def 12.1, Def 7.2 | proof: book *)
Definition fagt_12_3_u1_def:
  agraph_neg_sat DSIG Sd zc TG Mp G P Cc a <=>
    G IN (AGraphs_ATG DSIG Sd zc TG).obj /\ P IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\ a IN (AGraphs_ATG DSIG Sd zc TG).hom P Cc /\
    (!p. p IN (AGraphs_ATG DSIG Sd zc TG).hom P G /\ p IN Mp ==>
         ~?q. q IN (AGraphs_ATG DSIG Sd zc TG).hom Cc G /\ q IN Mp /\
              (AGraphs_ATG DSIG Sd zc TG).comp P Cc G q a = p)
End
