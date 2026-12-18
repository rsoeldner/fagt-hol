Theory graph3_40c1

Ancestors graph2_1 graph2_2 graph3_4

(* Claim 3.40-c1 p65 l33 | deps: Def 3.39 | proof: own *)
Theorem fagt_3_40_c1:
  (!G C. wf_graph G /\ wf_graph C ==>
     (gcon_sat G (gcon_pc C) <=> ?q. gmor_inj C G q)) /\
  (!TG G tG C tC. wf_graph G /\ is_typed_graph TG G tG /\
                  wf_graph C /\ is_typed_graph TG C tC ==>
     (tcon_sat TG G tG (tcon_pc C tC) <=>
      ?q. is_typed_gmor TG C tC G tG q /\ gmor_inj C G q))
Proof
  conj_tac
  >- (rpt strip_tac >> drule (CONJUNCT1 fagt_3_40_u1_sat |> SPEC_ALL) >> simp[])
  >- (rpt strip_tac >> metis_tac[fagt_3_40_u1_sat])
QED
