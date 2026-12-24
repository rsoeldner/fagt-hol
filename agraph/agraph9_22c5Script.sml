Theory agraph9_22c5

Ancestors agraph11_16 agraph9_19u1 agraph12_2c3 hlr5_27

(* Claim 9.22-c5 p199 l12 | deps: Def 5.27, Lem 11.16, Ex 9.22, Def 8.10 | proof: book *)
Theorem fagt_9_22_c5:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph).
     INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
     closed_under_po_pb_along_M (AGraphs_ATG DSIG Sd zc TG)
       (agraphs_atg_M DSIG Sd zc TG) (agM2 DSIG Sd zc TG) /\
     has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG)
       (agraphs_atg_M DSIG Sd zc TG) (agM2 DSIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >> metis_tac[fagt_11_16]
QED
