Theory agraph12_23c1

Ancestors agraph8_7 agraph12_23 agraph11_11 agraph4_11c8 catA_1

(* Claim 12.23-c1 p255 l15 | deps: Def 12.23 | proof: own *)
Theorem fagt_12_23_c1:
  !DSIG Sd zc TG L G0 H1 d1 m1 m0 m0'.
    is_attr_type_graph DSIG Sd zc TG /\
    L IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    G0 IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    H1 IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    d1 IN (AGraphs_ATG DSIG Sd zc TG).hom G0 H1 /\
    d1 IN agraphs_atg_M DSIG Sd zc TG /\
    m1 IN (AGraphs_ATG DSIG Sd zc TG).hom L H1 /\
    m0 IN (AGraphs_ATG DSIG Sd zc TG).hom L G0 /\
    m0' IN (AGraphs_ATG DSIG Sd zc TG).hom L G0 /\
    (AGraphs_ATG DSIG Sd zc TG).comp L G0 H1 d1 m0 = m1 /\
    (AGraphs_ATG DSIG Sd zc TG).comp L G0 H1 d1 m0' = m1 ==>
    m0 = m0'
Proof
  rpt strip_tac >>
  `INJ zc DSIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  `mono (AGraphs_ATG DSIG Sd zc TG) G0 H1 d1` by
    (`d1 IN atg_M DSIG Sd zc TG` by gvs[fagt_11_11_aux_33] >>
     metis_tac[fagt_4_11_c8]) >>
  gvs[fagt_A_12_def] >> metis_tac[]
QED
