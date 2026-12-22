Theory agraph11_3c0

Ancestors agraph8_7 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_7 algB_1 pred_set list

(* aux for 11.3-c0: e is an edge type of TG with source type s *)
Definition esrc_def:
  esrc (TG : ('s, 's, 's, 's, 's) egraph) e s <=>
    (e IN TG.EG /\ s = TG.sourceG e) \/
    (e IN TG.ENA /\ s = TG.sourceNA e) \/
    (e IN TG.EEA /\ s = TG.sourceEA e)
End

(* aux for 11.3-c0: e is an edge type of TG with target type s *)
Definition etar_def:
  etar (TG : ('s, 's, 's, 's, 's) egraph) e s <=>
    (e IN TG.EG /\ s = TG.targetG e) \/
    (e IN TG.ENA /\ s = TG.targetNA e) \/
    (e IN TG.EEA /\ s = TG.targetEA e)
End

(* aux for 11.3-c0: the graph part of AGSIG(ATG) *)
Definition agsig_G_def:
  agsig_G (src : 's -> 'o) (tar : 's -> 'o) (TG : ('s, 's, 's, 's, 's) egraph) =
    <| sorts := TG.VG UNION TG.VD UNION TG.EG UNION TG.ENA UNION TG.EEA ;
       ops := (\(w, s). {op | ?e. w = [e] /\
                                  ((op = src e /\ esrc TG e s) \/
                                   (op = tar e /\ etar TG e s))}) |>
End

(* aux for 11.3-c0 *)
Theorem fagt_11_3_c0_aux_ops:
  !src tar TG op w s.
    op IN (agsig_G src tar TG).ops (w, s) <=>
    ?e. w = [e] /\ ((op = src e /\ esrc TG e s) \/ (op = tar e /\ etar TG e s))
Proof
  simp[agsig_G_def]
QED

(* aux for 11.3-c0 *)
Theorem fagt_11_3_c0_aux_fun:
  !TG e s s'.
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    (esrc TG e s /\ esrc TG e s' ==> s = s') /\
    (etar TG e s /\ etar TG e s' ==> s = s')
Proof
  rw[esrc_def, etar_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* Claim 11.3-c0 p223 l3 | deps: Def 8.1, Def 8.7, Def 11.1, Def 11.2, Def B.11 | proof: book *)
Theorem fagt_11_3_c0:
  !(DSIG : ('o, 's) alg_sig) Sd (TG : ('s, 's, 's, 's, 's) egraph)
   (src : 's -> 'o) (tar : 's -> 'o).
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd TG /\
    (!x y. src x = src y ==> x = y) /\ (!x y. tar x = tar y ==> x = y) /\
    (!x y. src x <> tar y) /\
    (!x. src x NOTIN sig_ops DSIG /\ tar x NOTIN sig_ops DSIG) /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) ==>
    is_attr_graph_sig (agsig_G src tar TG) DSIG /\
    is_well_structured (agsig_G src tar TG) DSIG /\
    DSIG.sorts INTER (agsig_G src tar TG).sorts = TG.VD /\
    (!w s op. op IN (agsig_G src tar TG).ops (w, s) ==>
       ?e. w = [e] /\ (e IN TG.EG \/ e IN TG.ENA \/ e IN TG.EEA))
Proof
  rpt gen_tac >> strip_tac >>
  `wf_egraph TG /\ Sd SUBSET DSIG.sorts /\ TG.VD = Sd` by
    (fs[fagt_8_7_atg_def, fagt_8_4_def] >>
     simp[EXTENSION, IN_BIGUNION, fagt_B_11_def, PULL_EXISTS] >>
     fs[SUBSET_DEF] >> metis_tac[IN_SING]) >>
  `!w s op. op IN (agsig_G src tar TG).ops (w, s) ==>
     ?e. w = [e] /\ (e IN TG.EG \/ e IN TG.ENA \/ e IN TG.EEA)` by
    (simp[fagt_11_3_c0_aux_ops] >> rw[esrc_def, etar_def] >> simp[]) >>
  simp[] >> rpt conj_tac
  >- (simp[fagt_11_1_attr_def, fagt_11_1_def, fagt_B_1_def] >> rpt conj_tac
      >- (rpt gen_tac >> CONV_TAC CONTRAPOS_CONV >>
          simp[GSYM MEMBER_NOT_EMPTY, fagt_11_3_c0_aux_ops, PULL_EXISTS] >>
          rpt gen_tac >> simp[agsig_G_def] >>
          rw[esrc_def, etar_def] >> fs[fagt_8_1_def])
      >- (rpt gen_tac >> strip_tac >>
          simp[DISJOINT_DEF, EXTENSION, fagt_11_3_c0_aux_ops] >>
          gen_tac >> CCONTR_TAC >> fs[] >> rw[] >> fs[] >>
          metis_tac[fagt_11_3_c0_aux_fun])
      >- (rpt strip_tac >> res_tac >> simp[])
      >> simp[DISJOINT_DEF, EXTENSION, fagt_B_1_ops_def, PULL_EXISTS] >>
         rpt strip_tac >> CCONTR_TAC >> fs[] >>
         `?e. x = src e \/ x = tar e` by
           (Cases_on `x''` >> fs[fagt_11_3_c0_aux_ops] >> metis_tac[]) >>
         fs[fagt_B_1_ops_def, PULL_EXISTS] >> metis_tac[])
  >- (simp[fagt_11_1_ws_def, fagt_11_3_c0_aux_ops] >> rpt strip_tac >>
      fs[esrc_def, etar_def, DISJOINT_DEF, EXTENSION] >> metis_tac[])
  >- (simp[agsig_G_def, EXTENSION] >> gen_tac >>
      fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF] >>
      eq_tac >> rpt strip_tac >> fs[] >> metis_tac[])
  >> metis_tac[]
QED
