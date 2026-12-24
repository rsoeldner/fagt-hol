Theory agraph9_16

Ancestors hlr5_16 hlr5_2 agraph11_5 agraph9_1 agraph8_8 catA_1

(* Def 9.16 p192 l52 | deps: Def 9.1, 9.17-u1, Def A.26, Lem 11.15, Def 5.14 | proof: book *)
Definition fagt_9_16_def:
  is_parallel_attr_production SIG Sd zc TG p1 p2 pp c1 c2 c3 <=>
    is_parallel_production (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      p1 p2 pp c1 c2 c3
End

(* Def 9.16 p192 l57 | deps: Def 9.16, Def 5.16 | proof: book *)
Definition fagt_9_16_trans_def:
  is_parallel_attr_direct_trans SIG Sd zc TG p1 p2 pp c1 c2 c3 G D H d <=>
    is_parallel_direct_trans (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      p1 p2 pp c1 c2 c3 G D H d
End
