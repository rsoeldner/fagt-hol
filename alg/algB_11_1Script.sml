Theory algB_11_1

Ancestors algB_1 pred_set list

(* Def 11.1 p222 l23 | deps: Def B.9 | proof: book *)
Definition fagt_11_1_def:
  is_graph_sig (GSIG : ('s, 'o) alg_sig) <=>
    wf_sig GSIG /\
    (!w s op. op IN GSIG.ops (w, s) ==> LENGTH w = 1)
End

(* Def 11.1 p222 l28 | deps: Def B.9 | proof: book *)
Definition fagt_11_1_attr_def:
  is_attr_graph_sig GSIG DSIG SD' <=>
    is_graph_sig GSIG /\ wf_sig DSIG /\
    SD' SUBSET DSIG.sorts /\
    SD' = DSIG.sorts INTER GSIG.sorts /\
    DISJOINT (sig_ops DSIG) (sig_ops GSIG)
End

(* Def 11.1 p222 l32 | deps: Def B.9 | proof: book *)
Definition fagt_11_1_ws_def:
  is_well_structured GSIG DSIG <=>
    !s s' op. op IN GSIG.ops ([s], s') ==> s NOTIN DSIG.sorts
End
