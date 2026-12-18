Theory graph3_4c

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 relation

(* Claim 3.41-c8 p66 l38 | deps: Def 3.39, 3.41-c2 | proof: book *)
Theorem fagt_3_41_c8:
  wf_graph g42_P /\ wf_graph g42_C /\ is_gmor g42_P g42_C g42_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (((?v1 v2. v1 IN G.V /\ v2 IN G.V /\ v1 <> v2) ==>
       (?p. gmor_inj g42_P G p /\
            ~(?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p)) /\
       ~gcon_sat G (gcon_atom g42_P g42_C g42_a)) /\
     (gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
       !v1 v2. v1 IN G.V /\ v2 IN G.V ==> v1 = v2))
Proof
  strip_assume_tac fagt_3_41_c2_aux_1 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >>
  `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
     (!p. gmor_inj g42_P G p ==> ?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p)` by
    fs[fagt_3_39_def] >>
  `((!p. gmor_inj g42_P G p ==> ?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p) <=>
     !x y. x IN G.V /\ y IN G.V ==> x = y)` by
    (mp_tac fagt_3_41_c2_aux_2 >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (fn th => REWRITE_TAC [th])) >>
  `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
     !x y. x IN G.V /\ y IN G.V ==> x = y` by metis_tac[]
  >- (qabbrev_tac `p = (<| fV := (\n : num. if n = 0n then v1 else if n = 1n then v2 else ARB);
                          fE := (\e : num. ARB) |> : (num,num,num,num) gmor)` >>
      `gmor_inj g42_P G p` by
        (rw[fagt_2_4_inj_def, fagt_2_4_def, g42_P_def, Abbr `p`] >> fs[]) >>
      `!q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p ==> F` by
        (rpt strip_tac >>
         fs[gmor_comp_def, restrict_def, g42_P_def, g42_a_def,
            gmor_component_equality, FUN_EQ_THM, Abbr `p`] >>
         qpat_assum `∀x. _ = _`
           (fn th => qspec_then `0n`
              (fn thv => assume_tac (SIMP_RULE (srw_ss()) [] thv)) th) >>
         qpat_assum `∀x. _ = _`
           (fn th => qspec_then `1n`
              (fn thv => assume_tac (SIMP_RULE (srw_ss()) [] thv)) th) >>
         metis_tac[]) >>
      qexists_tac `p` >> conj_tac
      >- first_assum ACCEPT_TAC
      >- metis_tac[])
  >- (qpat_assum `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
         !x y. x IN G.V /\ y IN G.V ==> x = y`
        (fn th =>
           qpat_assum `gcon_sat G (gcon_atom g42_P g42_C g42_a)`
             (fn thg => assume_tac (EQ_MP th thg))) >>
      metis_tac[])
QED
