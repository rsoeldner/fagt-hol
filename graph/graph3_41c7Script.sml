Theory graph3_41c7

Ancestors graph2_1 graph2_2 graph3_4 graph3_40c1

(* aux for 3.41-c7: directed cycle with k nodes and k edges *)
Definition cycle_graph_def:
  cycle_graph k = <| V := {i | i < k}; E := {i | i < k};
                     s := (\i. i); t := (\i. (i + 1) MOD k) |>
End

(* aux for 3.41-c7: closed directed walk of length n >= 1 *)
Definition closed_walk_def:
  closed_walk (G : (num,num) graph) n <=>
    0 < n /\ ?vs es. (!i. i < n ==> es i IN G.E /\ G.s (es i) = vs i /\
                                    G.t (es i) = vs (SUC i)) /\ vs n = vs 0
End

(* aux for 3.41-c7 *)
Theorem fagt_3_41_c7_aux_wf:
  0 < k ==> wf_graph (cycle_graph k)
Proof
  rw[fagt_2_1_def, cycle_graph_def] >> simp[arithmeticTheory.MOD_LESS]
QED

(* aux for 3.41-c7: an embedded cycle gives a closed walk *)
Theorem fagt_3_41_c7_aux_walk:
  0 < k /\ gmor_inj (cycle_graph k) G q ==> closed_walk G k
Proof
  strip_tac >>
  `is_gmor (cycle_graph k) G q` by fs[fagt_2_4_inj_def] >>
  simp[closed_walk_def] >>
  qexistsl_tac [`\i. q.fV (i MOD k)`, `q.fE`] >> simp[] >>
  (rpt strip_tac >> `i MOD k = i` by simp[arithmeticTheory.LESS_MOD] >>
      `i IN (cycle_graph k).E` by simp[cycle_graph_def] >>
      fs[fagt_2_4_def] >>
      `q.fV ((cycle_graph k).s i) = G.s (q.fE i)` by metis_tac[] >>
      `q.fV ((cycle_graph k).t i) = G.t (q.fE i)` by metis_tac[] >>
      fs[cycle_graph_def] >>
      `SUC i MOD k = (i + 1) MOD k` by simp[arithmeticTheory.ADD1] >>
      `(i + 1) MOD k < k` by simp[arithmeticTheory.MOD_LESS] >>
      `q.fV ((i + 1) MOD k) = G.s (q.fE ((i + 1) MOD k))` by metis_tac[] >>
      simp[])
QED

(* aux for 3.41-c7: a shortest closed walk is a simple cycle *)
Theorem fagt_3_41_c7_aux_embed:
  wf_graph G /\ closed_walk G n /\ (!m. 0 < m /\ m < n ==> ~closed_walk G m) ==>
  ?q. gmor_inj (cycle_graph n) G q
Proof
  strip_tac >>
  qpat_x_assum `closed_walk G n` (strip_assume_tac o REWRITE_RULE [closed_walk_def]) >>
  rename1 `vs n = vs 0` >>
  `!a b. a < b /\ b < n ==> vs a <> vs b` by
    (rpt strip_tac >>
     `closed_walk G (b - a)` by
       (`0 < b - a` by simp[] >>
        `?vs' es'. (!i. i < b - a ==> es' i IN G.E /\ G.s (es' i) = vs' i /\
                                      G.t (es' i) = vs' (SUC i)) /\ vs' (b - a) = vs' 0` by
          (qexistsl_tac [`\m. vs (a + m)`, `\m. es (a + m)`] >> simp[] >>
           rpt strip_tac >> `a + i < n` by simp[] >>
           first_x_assum (qspec_then `a + i` mp_tac) >> simp[arithmeticTheory.ADD1] >>
           `a + (b - a) = b` by simp[] >> simp[]) >>
        metis_tac[closed_walk_def]) >>
     qpat_x_assum `!m. 0 < m /\ m < n ==> _` (qspec_then `b - a` mp_tac) >> simp[]) >>
  qexists_tac `<| fV := (\v. if v < n then vs v else ARB);
                  fE := (\e. if e < n then es e else ARB) |>` >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, cycle_graph_def] >>
  `!v1 v2. v1 < n /\ v2 < n /\ vs v1 = vs v2 ==> v1 = v2` by
    (rpt strip_tac >> CCONTR_TAC >>
     `v1 < v2 \/ v2 < v1` by simp[] >> metis_tac[]) >>
  rpt conj_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
      fs[fagt_2_1_def] >> metis_tac[])
  >- (rpt strip_tac >>
      Cases_on `SUC e = n`
      >- (`e + 1 = n` by simp[] >>
          `(e + 1) MOD n = 0` by (`0 < n` by simp[] >> metis_tac[arithmeticTheory.DIVMOD_ID]) >>
          simp[])
      >- (`e + 1 < n` by simp[] >> `(e + 1) MOD n = e + 1` by simp[arithmeticTheory.LESS_MOD] >>
          simp[arithmeticTheory.ADD1]))
  >- (rpt strip_tac >> fs[] >> metis_tac[])
  >- (rpt strip_tac >> fs[] >>
      `vs e1 = vs e2` by metis_tac[] >> metis_tac[])
QED

(* Claim 3.41-c7 p66 l1 | deps: Def 3.39, Claim 3.40-c1 | proof: own *)
Theorem fagt_3_41_c7:
  !G : (num,num) graph. wf_graph G ==>
    (gcon_sat G (gcon_conj (\i. gcon_neg (gcon_pc (cycle_graph (SUC i))))) <=>
     ~?n. closed_walk G n)
Proof
  rpt strip_tac >>
  `!k. wf_graph (cycle_graph (SUC k))` by simp[fagt_3_41_c7_aux_wf] >>
  simp[fagt_3_39_def] >>
  `!k. gcon_sat G (gcon_pc (cycle_graph (SUC k))) <=> ?q. gmor_inj (cycle_graph (SUC k)) G q` by
    metis_tac[fagt_3_40_c1] >>
  simp[] >> eq_tac
  >- (rpt strip_tac >>
      `?m. (0 < m /\ closed_walk G m) /\ !j. j < m ==> ~(0 < j /\ closed_walk G j)` by
        (irule (REWRITE_RULE [] (SPEC ``\m. 0 < m /\ closed_walk G m`` arithmeticTheory.WOP |> BETA_RULE)) >>
         metis_tac[closed_walk_def]) >>
      `?q. gmor_inj (cycle_graph m) G q` by
        (irule fagt_3_41_c7_aux_embed >> simp[] >> metis_tac[]) >>
      `m = SUC (m - 1)` by simp[] >>
      first_x_assum (qspec_then `m - 1` mp_tac) >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[fagt_3_41_c7_aux_walk, prim_recTheory.LESS_0])
QED
