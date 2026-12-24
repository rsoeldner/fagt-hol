Theory hlr6_2c1

Ancestors graph3_34 graph3_34a hlr4_18 graph3_20 agraph11_17 agraph11_11 hlr6_1 graph2_2 graph2_1 catA_1 pred_set

(* aux for 6.2-c1: the tagged injective morphisms are the tagged monomorphisms of Graphs *)
Theorem fagt_6_2_c1_aux_1:
  (trg_M : ((('v,'e) graph # ('v,'v,'e,'e) gmor # ('v,'e) graph) set)) =
  tag_mono Graphs
Proof
  simp[EXTENSION, trg_M_def, tag_mono_def] >> rpt gen_tac >> eq_tac >>
  rpt strip_tac >> gvs[] >>
  TRY (`wf_graph A /\ wf_graph B` by fs[fagt_A_12_def, Graphs_def]) >>
  metis_tac[fagt_2_15_aux_16]
QED

(* aux for 6.2-c1: the boundary square is an initial pushout in the tagged category *)
Theorem fagt_6_2_c1_aux_2:
  !(A : ('v,'e) graph) A' f.
     INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
     wf_graph A /\ wf_graph A' /\ gmor_inj A A' f ==>
     is_initial_pushout (tag_cat Graphs) trg_M A A' (A,(f,A'))
       (gbd A A' f) (gctx A A' f)
       (gbd A A' f,(gmor_id (gbd A A' f),A))
       (gbd A A' f,(gbu A A' f,gctx A A' f))
       (gctx A A' f,(gmor_id (gctx A A' f),A'))
Proof
  rpt strip_tac >> rewrite_tac[fagt_6_2_c1_aux_1] >>
  irule fagt_3_34_aux_11 >> metis_tac[fagt_2_15_aux_16]
QED

(* aux for 6.2-c1: the graph A = ({1,2,3},{1->2}) of the instance, edge 1 *)
Definition e62_A_def:
  e62_A = <| V := {1n; 2; 3}; E := {1n};
             s := (\e. if e = 2 then 3n else 1); t := (\e. if e = 2 then 4n else 2) |>
End

(* aux for 6.2-c1: the graph A' = ({1,2,3,4},{1->2, 3->4}) of the instance, edges 1, 2 *)
Definition e62_A'_def:
  e62_A' = <| V := {1n; 2; 3; 4}; E := {1n; 2};
              s := (\e. if e = 2 then 3n else 1); t := (\e. if e = 2 then 4n else 2) |>
End

(* Claim 6.2-c1 p126 l21 | deps: Def 6.1, Def 2.1, Def 2.4 | proof: elsewhere *)
Theorem fagt_6_2_c1:
  (!(A : ('v,'e) graph) A' f.
     wf_graph A /\ wf_graph A' /\ gmor_inj A A' f ==>
     (gbd A A' f).V =
       {a | a IN A.V /\
            ?e. e IN A'.E /\ (!x. x IN A.E ==> f.fE x <> e) /\
                (A'.s e = f.fV a \/ A'.t e = f.fV a)} /\
     (gbd A A' f).E = {} /\
     (gctx A A' f).V =
       {x | x IN A'.V /\ (!a. a IN A.V ==> f.fV a <> x)} UNION
       IMAGE f.fV (gbd A A' f).V /\
     (gctx A A' f).E = {x | x IN A'.E /\ !a. a IN A.E ==> f.fE a <> x} /\
     (gctx A A' f).s = A'.s /\ (gctx A A' f).t = A'.t /\
     (!a. a IN (gbd A A' f).V ==> (gbu A A' f).fV a = f.fV a) /\
     (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
      is_initial_pushout (tag_cat Graphs) trg_M A A' (A,(f,A'))
       (gbd A A' f) (gctx A A' f)
       (gbd A A' f,(gmor_id (gbd A A' f),A))
       (gbd A A' f,(gbu A A' f,gctx A A' f))
       (gctx A A' f,(gmor_id (gctx A A' f),A')))) /\
  (gbd e62_A e62_A' (gmor_id e62_A)).V = {3} /\
  (gbd e62_A e62_A' (gmor_id e62_A)).E = {} /\
  (gctx e62_A e62_A' (gmor_id e62_A)).V = {3; 4} /\
  (gctx e62_A e62_A' (gmor_id e62_A)).E = {2} /\
  is_initial_pushout (tag_cat Graphs) trg_M e62_A e62_A' (e62_A,(gmor_id e62_A,e62_A'))
    (gbd e62_A e62_A' (gmor_id e62_A)) (gctx e62_A e62_A' (gmor_id e62_A))
    (gbd e62_A e62_A' (gmor_id e62_A),
     (gmor_id (gbd e62_A e62_A' (gmor_id e62_A)),e62_A))
    (gbd e62_A e62_A' (gmor_id e62_A),
     (gbu e62_A e62_A' (gmor_id e62_A),gctx e62_A e62_A' (gmor_id e62_A)))
    (gctx e62_A e62_A' (gmor_id e62_A),
     (gmor_id (gctx e62_A e62_A' (gmor_id e62_A)),e62_A'))
Proof
  `wf_graph e62_A /\ wf_graph e62_A' /\ gmor_inj e62_A e62_A' (gmor_id e62_A)` by
    (rpt (pop_assum kall_tac) >>
     simp[fagt_2_1_def, fagt_2_4_inj_def, fagt_2_4_def, gmor_id_def, restrict_def,
          e62_A_def, e62_A'_def] >> rw[] >> gvs[]) >>
  rpt conj_tac
  >- (rpt strip_tac >> TRY (irule fagt_6_2_c1_aux_2 >> asm_rewrite_tac[] >> NO_TAC) >>
      TRY (simp[gbd_def, gctx_def] >> NO_TAC) >>
      `!a. a IN A.V ==> f.fV a IN A'.V` by fs[fagt_2_4_inj_def, fagt_2_4_def] >>
      TRY (fs[gbu_def, restrict_def] >> NO_TAC) >>
      simp[gbd_def, gctx_def, EXTENSION] >>
      rw[] >> eq_tac >> rw[] >> metis_tac[])
  >- (simp[gbd_def, EXTENSION, e62_A_def, e62_A'_def, gmor_id_def, restrict_def] >>
      gen_tac >> eq_tac >> rw[] >> gvs[] >> qexists_tac `2` >> simp[])
  >- simp[gbd_def]
  >- (simp[gctx_def, gbd_def, EXTENSION, e62_A_def, e62_A'_def, gmor_id_def,
           restrict_def] >>
      gen_tac >> eq_tac >> rw[] >> gvs[] >>
      disj2_tac >> qexists_tac `3` >> simp[] >> qexists_tac `2` >> simp[])
  >- (simp[gctx_def, EXTENSION, e62_A_def, e62_A'_def, gmor_id_def, restrict_def] >>
      gen_tac >> eq_tac >> rw[] >> gvs[])
  >> irule fagt_6_2_c1_aux_2 >> asm_rewrite_tac[INFINITE_NUM_UNIV]
QED
