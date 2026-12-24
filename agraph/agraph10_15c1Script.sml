Theory agraph10_15c1

Ancestors agraph10_14 agraph9_22u3 agraph9_21c3 agraph9_20 hlr5_27 pred_set

(* aux for 10.15-c1: M'_1 (inj_amor) is closed under the pieces of the decomposition property, first the type of the statement *)
Theorem fagt_10_15_c1_aux_stmt:
  !SIG Sd TG.
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd TG) (agraphs_atg_M SIG Sd TG) (agM0 SIG Sd TG) /\
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd TG) (agraphs_atg_M SIG Sd TG) (agM3p SIG Sd TG) ==>
    T
Proof
  simp[]
QED
