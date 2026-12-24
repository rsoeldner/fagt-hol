Theory agraph11_3u1

Ancestors agraph11_3c0 agraph8_7 agraph8_4 agraph8_1 algB_11_1 algB_11 algB_1 pred_set list

(* the graph part GSIG and data part DSIG, as pair (GSIG, DSIG); src_e/tar_e are INR (Src.. e)/INR (Tar.. e) *)
(* Constr 11.3-u1 p223 l19 | deps: Thm 11.3, Def 11.1, Def 8.1, Def 8.7, Def B.11 | proof: book *)
Definition fagt_11_3_u1_def:
  fagt_11_3_u1 (DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph) =
    ((agsig_G TG : ('o + 's agsig_op, 's) alg_sig), dsig_lift DSIG)
End

(* Constr 11.3-u1 p223 l36 | deps: Thm 11.3, Def 11.1, Def 8.1, Def 8.7, Def B.11 | proof: book *)
Theorem fagt_11_3_u1_thm:
  !(DSIG : ('o, 's) alg_sig) Sd (TG : ('s, 's, 's, 's, 's) egraph).
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) ==>
    is_attr_graph_sig (FST (fagt_11_3_u1 DSIG TG)) (SND (fagt_11_3_u1 DSIG TG)) /\
    is_well_structured (FST (fagt_11_3_u1 DSIG TG)) (SND (fagt_11_3_u1 DSIG TG))
Proof
  rpt gen_tac >> strip_tac >> simp[fagt_11_3_u1_def] >>
  drule_all fagt_11_3_c0 >> simp[]
QED
