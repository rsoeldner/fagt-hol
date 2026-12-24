Theory agraph11_3c0

Ancestors algB_11on agraph8_7 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_7 algB_1 pred_set list

(* aux for 11.3-c0: the fresh symbols src_e, tar_e, one per edge kind *)
Datatype:
  agsig_op = SrcG 's | TarG 's | SrcNA 's | TarNA 's | SrcEA 's | TarEA 's
End

(* aux for 11.3-c0: DSIG with its operation symbols tagged INL *)
Definition dsig_lift_def:
  dsig_lift (DSIG : ('o, 's) alg_sig) =
    <| sorts := DSIG.sorts ;
       ops := (\ws. IMAGE INL (DSIG.ops ws)) |> : ('o + 's agsig_op, 's) alg_sig
End

(* aux for 11.3-c0: the graph part of AGSIG(ATG) *)
Definition agsig_G_def:
  agsig_G (TG : ('s, 's, 's, 's, 's) egraph) =
    <| sorts := TG.VG UNION TG.VD UNION TG.EG UNION TG.ENA UNION TG.EEA ;
       ops := (\(w, s). {op : 'o + 's agsig_op | ?e. w = [e] /\
         ((e IN TG.EG /\ op = INR (SrcG e) /\ s = TG.sourceG e) \/
          (e IN TG.EG /\ op = INR (TarG e) /\ s = TG.targetG e) \/
          (e IN TG.ENA /\ op = INR (SrcNA e) /\ s = TG.sourceNA e) \/
          (e IN TG.ENA /\ op = INR (TarNA e) /\ s = TG.targetNA e) \/
          (e IN TG.EEA /\ op = INR (SrcEA e) /\ s = TG.sourceEA e) \/
          (e IN TG.EEA /\ op = INR (TarEA e) /\ s = TG.targetEA e))}) |>
End

(* aux for 11.3-c0 *)
Theorem fagt_11_3_c0_aux_ops:
  !TG op w s.
    op IN (agsig_G TG : ('o + 's agsig_op, 's) alg_sig).ops (w, s) <=>
    ?e. w = [e] /\
      ((e IN TG.EG /\ op = INR (SrcG e) /\ s = TG.sourceG e) \/
       (e IN TG.EG /\ op = INR (TarG e) /\ s = TG.targetG e) \/
       (e IN TG.ENA /\ op = INR (SrcNA e) /\ s = TG.sourceNA e) \/
       (e IN TG.ENA /\ op = INR (TarNA e) /\ s = TG.targetNA e) \/
       (e IN TG.EEA /\ op = INR (SrcEA e) /\ s = TG.sourceEA e) \/
       (e IN TG.EEA /\ op = INR (TarEA e) /\ s = TG.targetEA e))
Proof
  simp[agsig_G_def]
QED

(* Claim 11.3-c0 p223 l3 | deps: Def 8.1, Def 8.7, Def 11.1, Def 11.2, Def B.11 | proof: book *)
Theorem fagt_11_3_c0:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph).
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) ==>
    is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG) /\
    is_well_structured (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG) /\
    (dsig_lift DSIG).sorts INTER (agsig_G TG : ('o + 's agsig_op, 's) alg_sig).sorts = TG.VD /\
    (!w s op. op IN (agsig_G TG : ('o + 's agsig_op, 's) alg_sig).ops (w, s) ==>
       ?e. w = [e] /\ (e IN TG.EG \/ e IN TG.ENA \/ e IN TG.EEA))
Proof
  rpt gen_tac >> strip_tac >>
  `wf_egraph TG /\ Sd SUBSET DSIG.sorts /\ TG.VD = Sd` by
    (fs[fagt_8_7_atg_def, fagt_8_4_def] >>
     `!s. s IN Sd ==> (final_alg_on zc DSIG).carrier s = {s}` by
       (rpt strip_tac >> `s IN DSIG.sorts` by fs[SUBSET_DEF] >> simp[final_alg_on_carrier]) >>
     fs[SUBSET_DEF] >>
     simp[EXTENSION, IN_BIGUNION, PULL_EXISTS] >> metis_tac[IN_SING]) >>
  `!w s op. op IN (agsig_G TG : ('o + 's agsig_op, 's) alg_sig).ops (w, s) ==>
     ?e. w = [e] /\ (e IN TG.EG \/ e IN TG.ENA \/ e IN TG.EEA)` by
    (simp[fagt_11_3_c0_aux_ops] >> rw[] >> simp[]) >>
  simp[] >> rpt conj_tac
  >- (simp[fagt_11_1_attr_def, fagt_11_1_def, fagt_B_1_def] >> rpt conj_tac
      >- (rpt gen_tac >> CONV_TAC CONTRAPOS_CONV >>
          simp[GSYM MEMBER_NOT_EMPTY, fagt_11_3_c0_aux_ops, PULL_EXISTS] >>
          simp[agsig_G_def] >> rw[] >> fs[fagt_8_1_def, SUBSET_DEF])
      >- (rpt gen_tac >> strip_tac >>
          simp[DISJOINT_DEF, EXTENSION, fagt_11_3_c0_aux_ops] >>
          gen_tac >> CCONTR_TAC >> fs[] >> rw[] >> fs[])
      >- (rpt strip_tac >> res_tac >> simp[])
      >- (fs[fagt_B_1_def] >> rpt strip_tac >> fs[dsig_lift_def])
      >- (fs[fagt_B_1_def] >>
          rpt strip_tac >> simp[dsig_lift_def, DISJOINT_DEF, EXTENSION] >>
          gen_tac >> CCONTR_TAC >> fs[] >> rw[] >> fs[] >>
          `DISJOINT (DSIG.ops (w,s)) (DSIG.ops (w',s'))` by metis_tac[] >>
          fs[DISJOINT_DEF, EXTENSION] >> metis_tac[])
      >> simp[DISJOINT_DEF, EXTENSION, fagt_B_1_ops_def, PULL_EXISTS,
              dsig_lift_def] >>
         rpt strip_tac >> CCONTR_TAC >> gvs[] >>
         Cases_on `x'` >> gvs[fagt_11_3_c0_aux_ops])
  >- (simp[fagt_11_1_ws_def, fagt_11_3_c0_aux_ops, dsig_lift_def] >>
      rpt strip_tac >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[])
  >- (simp[agsig_G_def, dsig_lift_def, EXTENSION] >> gen_tac >>
      fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF] >>
      eq_tac >> rpt strip_tac >> fs[] >> metis_tac[])
  >> metis_tac[]
QED
