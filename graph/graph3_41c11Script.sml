Theory graph3_41c11

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1

(* aux for 3.41-c11: single node of type t *)
Definition node_graph_def:
  node_graph = <| V := {0n}; E := ({} : num set); s := (\e. ARB); t := (\e. ARB) |>
End

Definition node_type_def:
  node_type t = <| fV := (\v. if v = 0 then t else ARB); fE := (\e:num. ARB) |>
End

(* aux for 3.41-c11 *)
Theorem fagt_3_41_c11_aux_1:
  !TG t (G : (num,num) graph) tG. wf_graph TG /\ t IN TG.V /\ wf_graph G /\ is_typed_graph TG G tG ==>
    (tcon_sat TG G tG (tcon_pc node_graph (node_type t)) <=>
     ?v. v IN G.V /\ tG.fV v = t)
Proof
  rpt strip_tac >>
  `wf_graph node_graph` by rw[fagt_2_1_def, node_graph_def] >>
  `is_typed_graph TG node_graph (node_type t)` by
    (rw[fagt_2_6_def, fagt_2_4_def, node_graph_def, node_type_def] >> rw[]) >>
  `tcon_sat TG G tG (tcon_pc node_graph (node_type t)) <=>
   ?q. is_typed_gmor TG node_graph (node_type t) G tG q /\ gmor_inj node_graph G q`
    by metis_tac[CONJUNCT2 fagt_3_40_c1] >>
  pop_assum SUBST1_TAC >> eq_tac
  >- (rw[fagt_2_4_inj_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
         node_graph_def, node_type_def] >>
      qexists_tac `q.fV 0` >> fs[])
  >- (rw[] >>
      qexists_tac `<| fV := (\x. if x = 0 then v else ARB); fE := (\e. ARB) |>` >>
      fs[fagt_2_4_inj_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
         fagt_2_1_def, node_graph_def, node_type_def] >> rw[] >> fs[])
QED

(* Claim 3.41-c11 p66 l1 | deps: Def 3.39, Claim 3.40-c1 | proof: own *)
Theorem fagt_3_41_c11:
  !TG k (G : (num,num) graph) tG.
    wf_graph TG /\ (!t. t IN TG.V ==> ?i. k i = t) /\
    wf_graph G /\ is_typed_graph TG G tG ==>
    (tcon_sat TG G tG
       (tcon_conj (\i. if k i IN TG.V then tcon_pc node_graph (node_type (k i))
                       else tcon_true)) <=>
     !t. t IN TG.V ==> ?v. v IN G.V /\ tG.fV v = t)
Proof
  rpt strip_tac >> simp[tcon_sat_def] >> eq_tac >> rpt strip_tac
  >- (`?i. k i = t` by metis_tac[] >>
      first_x_assum (qspec_then `i` mp_tac) >>
      simp[fagt_3_41_c11_aux_1] >> metis_tac[])
  >- (rw[tcon_sat_def, fagt_3_41_c11_aux_1] >> first_x_assum irule >> simp[])
QED
