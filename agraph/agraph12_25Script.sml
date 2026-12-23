Theory agraph12_25

Ancestors agraph12_24 agraph12_21 agraph12_15 pred_set

(* aux for 12.25: a nondeletion production has the type conditions on L and R *)
Theorem fagt_12_25_aux_1:
  !DSIG Sd TG Mp pl NACp cl p.
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl p ==>
    !t. f1215_creates TG p t ==> cl t > pl p
Proof
  simp[pairTheory.FORALL_PROD, f1215_nondel_conds_def]
QED

(* aux for 12.25: in a nondeletion production every typed item of L has cl <= pl p, and K = L with l = id *)
Theorem fagt_12_25_aux_L:
  !DSIG Sd TG Mp pl NACp cl Alg GL tL GK tK GR tR l r.
    f1215_nondel_conds DSIG Sd TG Mp pl NACp cl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) ==>
    (GK,tK) = (GL,tL) /\ l = (AGraphs DSIG Sd).id (GL,Alg) /\
    !x. f1215_item_in TG (GL,tL) x ==>
        cl (f1215_type tL x) <= pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r)
Proof
  simp_tac std_ss [f1215_nondel_conds_def] >> rpt strip_tac >> fs[]
QED
