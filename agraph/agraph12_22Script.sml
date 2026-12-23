Theory agraph12_22

Ancestors agraph12_21 agraph12_16u1 agraph12_15 pred_set relation pair

(* aux for 12.22: by deletion conditions 1 and 3 a deletion production deletes a type t with dl t <= pl p *)
Theorem fagt_12_22_aux_1:
  !TG pl k0 cl dl p.
    f1215_del_conds TG pl k0 cl dl p ==>
    ?t. f1215_deletes TG p t /\ dl t <= pl p
Proof
  rw[f1215_del_conds_def] >> metis_tac[]
QED

(* aux for 12.22: a measure per layer that drops at every step of that layer rules out infinite layered sequences *)
Theorem fagt_12_22_aux_measure:
  !DSIG Sd TG Mp P pl NACp k0 G0 mu.
    (!k G H. k <= k0 /\ f1215_step DSIG Sd TG Mp P pl NACp k G H ==> mu k H < mu k G) ==>
    ~?seq lay. f1221_inf_seq DSIG Sd TG Mp P pl NACp k0 G0 seq lay
Proof
  rpt strip_tac >> fs[f1221_inf_seq_def] >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `WF ($< LEX $<)` by simp[pairTheory.WF_LEX, prim_recTheory.WF_LESS] >>
  fs[relationTheory.WF_DEF] >>
  first_x_assum (qspec_then `\x. ?i. x = (k0 - lay i, mu (lay i) (seq i))` mp_tac) >>
  simp[PULL_EXISTS] >>
  gen_tac >> Cases_on `?i. min = (k0 - lay i, mu (lay i) (seq i))` >> gvs[] >>
  disj2_tac >> qexists_tac `SUC i` >> simp[pairTheory.LEX_DEF] >>
  `lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\ lay i <= k0 /\
   f1215_step DSIG Sd TG Mp P pl NACp (lay i) (seq i) (seq (SUC i))` by metis_tac[] >>
  Cases_on `lay i = lay (SUC i)`
  >- (qpat_x_assum `!k G H. _` (qspecl_then [`lay i`, `seq i`, `seq (SUC i)`] mp_tac) >>
      simp[]) >>
  disj1_tac >> decide_tac
QED
