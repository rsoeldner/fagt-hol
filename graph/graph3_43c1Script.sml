Theory graph3_43c1

Ancestors graph2_1 graph2_2 graph3_4 graph3_4b

(* aux for 3.43-c1 *)
Theorem fagt_3_43_c1_aux:
  !P C G (a : ('v,'v,'e,'e) gmor) q.
    wf_graph P /\ wf_graph C /\ wf_graph G /\ gmor_inj P C a /\ gmor_inj C G q ==>
    gmor_inj P G (gmor_comp P q a)
Proof
  rpt strip_tac >>
  `is_gmor P G (gmor_comp P q a)` by
    (rw[gmor_comp_def] >> irule fagt_2_5 >> conj_tac >- simp[] >> conj_tac >- simp[] >> qexists_tac `C` >>
     fs[fagt_2_4_inj_def] >> metis_tac[]) >>
  `!v. v IN P.V ==> a.fV v IN C.V` by fs[fagt_2_4_inj_def, fagt_2_4_def] >>
  `!e. e IN P.E ==> a.fE e IN C.E` by fs[fagt_2_4_inj_def, fagt_2_4_def] >>
  fs[fagt_2_4_inj_def] >>
  simp[fagt_2_4_inj_def, gmor_comp_def, restrict_def] >>
  rpt conj_tac >> rpt strip_tac >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_simp_tac bool_ss [] >>
  strip_tac >>
  TRY (`a.fV v1 = a.fV v2` by (first_x_assum (qspecl_then [`a.fV v1`,`a.fV v2`] irule) >> simp[]) >> metis_tac[]) >>
  TRY (`a.fE e1 = a.fE e2` by (first_x_assum (qspecl_then [`a.fE e1`,`a.fE e2`] irule) >> simp[]) >> metis_tac[])
QED

(* aux for 3.43-c1 *)
Theorem fagt_3_43_c1_aux2:
  !P C G (a : ('v,'v,'e,'e) gmor) q.
    is_gmor P C a /\ gmor_inj P G (gmor_comp P q a) ==> gmor_inj P C a
Proof
  rpt strip_tac >>
  `!v. v IN P.V ==> a.fV v IN C.V` by fs[fagt_2_4_def] >>
  fs[fagt_2_4_inj_def, gmor_comp_def, restrict_def]
QED

(* Claim 3.43-c1 p67 l7 | deps: Def 3.39, Def 3.40-u1, Def 3.42-u1, Fact 7.5 | proof: own *)
Theorem fagt_3_43_c1:
  !P C a.
    wf_graph P /\ wf_graph C /\ is_gmor P C a ==>
    (gmor_inj P C a ==>
       !G. wf_graph G ==>
         (fagt_3_42_u1 G P C a <=> gcon_sat G (gcon_neg (gcon_pc C)))) /\
    (~gmor_inj P C a ==>
       !G. wf_graph G ==>
         (fagt_3_42_u1 G P C a <=> gcon_sat G gcon_true))
Proof
  rpt strip_tac
  >- (`gcon_sat G (gcon_pc C) <=> wf_graph G /\ ?q. gmor_inj C G q` by
        metis_tac[fagt_3_40_u1_sat] >>
      simp[fagt_3_42_u1_def, fagt_3_39_def] >>
      eq_tac >> rpt strip_tac >> simp[]
      >- (CCONTR_TAC >> fs[] >>
          `gmor_inj P G (gmor_comp P q a)` by metis_tac[fagt_3_43_c1_aux] >>
          metis_tac[])
      >- (rpt strip_tac >> metis_tac[]))
  >- (simp[fagt_3_42_u1_def, fagt_3_39_def] >> rpt strip_tac >>
      metis_tac[fagt_3_43_c1_aux2])
QED
