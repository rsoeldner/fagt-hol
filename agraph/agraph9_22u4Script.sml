Theory agraph9_22u4

Ancestors agraph11_16 agraph9_19u1 agraph9_21c3 hlr5_27

(* Assum 9.22-u4 p199 l4 | deps: Assum 9.19-u1, Def 5.27, Lem 11.16, Constr 9.22-u1, Constr 9.22-u2, Def 8.10, Thm 11.3 | proof: book *)
Definition fagt_9_22_u4_def:
  fagt_9_22_u4 C M Mp <=>
    closed_under_po_pb_along_M C M Mp /\ has_M_Mprime_po_pb_decomp C M Mp
End

(* aux for 9.22-u4: M'_1 (injective) and M'_2 (injective on the non-data part) meet the requirement in AGraphs_ATG *)
Theorem fagt_9_22_u4_aux_holds:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) Mp.
     INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
     (Mp = agM0 DSIG Sd zc TG \/ Mp = agM2 DSIG Sd zc TG) ==>
     fagt_9_22_u4 (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[fagt_9_22_u4_def] >>
  metis_tac[fagt_11_16]
QED
