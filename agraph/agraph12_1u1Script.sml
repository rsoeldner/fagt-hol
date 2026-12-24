Theory agraph12_1u1

Ancestors agraph11_5 hlr6_29u1 hlr4_4 pred_set

(* Assum 12.1-u1 p237 l34 | deps: Assum 6.29-u1, Thm 11.11, Def 8.10, Def 11.5 | proof: book *)
Definition fagt_12_1_u1_def:
  agraph_gen_assum DSIG Sd zc TG Mp <=>
    is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp
End
