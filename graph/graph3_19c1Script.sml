Theory graph3_19c1

Ancestors graph3_17c1 graph3_6c3 graph3_8c1 graph3_2 graph2_2 graph2_1

(* Claim 3.19-c1 p50 l33 | deps: Fact 3.18, Ex 3.17, Claim 3.17-c1 | proof: own *)
Theorem fagt_3_19_c1:
  ?i j.
    is_gmor sf_L sfp_D i /\ i.fV 0 = 1 /\ gmor_comp sf_L sfp_f i = sf_m /\
    is_gmor sf_L sf_D j /\ j.fV 0 = 0 /\ gmor_comp sf_L sf_f j = sfp_m
Proof
  qexistsl_tac [`sf_m`, `sfp_m`] >>
  rpt conj_tac
  >- (rw[fagt_2_4_def, sf_L_def, sfp_D_def, sf_m_def, sf_S_def] >> rw[])
  >- simp[sf_m_def]
  >- (simp[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def,
           sf_L_def, sfp_f_def, sf_m_def] >> rw[] >> fs[])
  >- (rw[fagt_2_4_def, sf_L_def, sf_D_def, sfp_m_def, sf_S_def] >> rw[])
  >- simp[sfp_m_def]
  >- (simp[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def,
           sf_L_def, sf_f_def, sfp_m_def] >> rw[] >> fs[])
QED
