Theory agraph12_16c1

Ancestors agraph12_15 pred_set

(* Claim 12.16-c1 p251 l31 | deps: Def 12.15 | proof: book *)
Theorem fagt_12_16_c1:
  !DSIG Sd zc TG P G0 Mp pl k0 NACp cl dl del k.
    is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\ del k ==>
    ~?t p p'. p IN P /\ p' IN P /\ pl p = k /\ pl p' = k /\
              f1215_creates TG p t /\ f1215_deletes TG p' t
Proof
  rpt gen_tac >> strip_tac >> CCONTR_TAC >> gvs[fagt_12_15_def] >>
  `f1215_del_conds TG pl k0 cl dl p /\ f1215_del_conds TG pl k0 cl dl p'` by
    (qpat_x_assum `!p. p IN P ==> _`
       (fn th => assume_tac (Q.SPEC `p` th) >> assume_tac (Q.SPEC `p'` th)) >>
     gvs[]) >>
  `t IN f1215_TYPE TG` by (PairCases_on `p` >> gvs[f1215_creates_def]) >>
  gvs[f1215_del_conds_def] >> res_tac >> decide_tac
QED
