Theory agraph12_14u1

Ancestors agraph12_5 agraph12_1u1 hlr6_6u1 agraph11_5

(* Assum 12.14-u1 p250 l7 | deps: Thm 11.11, Def 8.10, Ex 9.22, Def 9.4, Def 12.5 | proof: book *)
Definition fagt_12_14_u1_def:
  agraph_nondel_assum DSIG Sd zc TG Mp <=>
    is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) /\
    agraphs_atg_M DSIG Sd zc TG SUBSET Mp /\
    (!A B Cc f g.
       A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ B IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       f IN (AGraphs_ATG DSIG Sd zc TG).hom A B /\
       g IN (AGraphs_ATG DSIG Sd zc TG).hom B Cc /\ f IN Mp /\ g IN Mp ==>
       (AGraphs_ATG DSIG Sd zc TG).comp A B Cc g f IN Mp) /\
    po_closed_along_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
End
