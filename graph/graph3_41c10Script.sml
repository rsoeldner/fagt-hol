Theory graph3_41c10

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1

(* aux for 3.41-c10: one node of type t with one loop of type e *)
Definition tloop_graph_def:
  tloop_graph = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End

Definition tloop_type_def:
  tloop_type t e = <| fV := (\v. if v = 0 then t else ARB);
                      fE := (\x. if x = 0 then e else ARB) |>
End

(* Claim 3.41-c10 p66 l1 | deps: Def 3.39, Claim 3.40-c1 | proof: own *)
Theorem fagt_3_41_c10:
  !TG t e G tG.
    wf_graph TG /\ t IN TG.V /\ e IN TG.E /\ TG.s e = t /\ TG.t e = t /\
    wf_graph G /\ is_typed_graph TG G tG ==>
    (tcon_sat TG G tG (tcon_pc tloop_graph (tloop_type t e)) <=>
     ?x. x IN G.E /\ G.s x = G.t x /\ tG.fV (G.s x) = t /\ tG.fE x = e)
Proof
  rpt strip_tac >>
  `wf_graph tloop_graph` by rw[fagt_2_1_def, tloop_graph_def] >>
  `is_typed_graph TG tloop_graph (tloop_type t e)` by
    (rw[fagt_2_6_def, fagt_2_4_def, tloop_graph_def, tloop_type_def] >> rw[]) >>
  `tcon_sat TG G tG (tcon_pc tloop_graph (tloop_type t e)) <=>
   ?q. is_typed_gmor TG tloop_graph (tloop_type t e) G tG q /\ gmor_inj tloop_graph G q`
    by metis_tac[CONJUNCT2 fagt_3_40_c1] >>
  pop_assum SUBST1_TAC >>
  eq_tac
  >- (rw[fagt_2_4_inj_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
         tloop_graph_def, tloop_type_def] >>
      qexists_tac `q.fE 0` >> fs[] >> metis_tac[])
  >- (rw[] >>
      qexists_tac `<| fV := (\v. if v = 0 then G.s x else ARB);
                      fE := (\y. if y = 0 then x else ARB) |>` >>
      fs[fagt_2_4_inj_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def,
         fagt_2_1_def, tloop_graph_def, tloop_type_def] >> rw[] >> fs[])
QED
