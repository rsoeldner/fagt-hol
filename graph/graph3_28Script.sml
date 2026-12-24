Theory graph3_28

Ancestors graph3_27u1 graph3_20 agraph11_11 hlr6_14 hlr6_12 hlr6_7 hlr4_6t graph2_2 catA_1 pred_set

(* aux for 3.28: Thm 6.14 on the tagged category of an adhesive category *)
Theorem fagt_3_28_aux_1:
  !(C : ('o,'m) cat) ts G0 D Gn d0 dn G0' k0.
    is_category C /\ is_adhesive_category C /\
    is_consistent (tag_cat C) (tag_mono C) ts G0 D Gn d0 dn G0' k0 ==>
    ?Gn' kn. is_extension_diagram (tag_cat C) (tag_mono C) (MAP FST ts) G0 G0' k0 Gn Gn' kn
Proof
  rpt strip_tac >> irule fagt_6_14 >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_2] >> metis_tac[]
QED

(* Thm 3.28 p56 l49 | deps: Def 3.27-u1, Def 3.2, Thm 4.6, Def 6.1, Def 6.7, Def 6.9, Def 6.12, Thm 6.14 | proof: elsewhere *)
Theorem fagt_3_28:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  (!ts (G0 : ('e,'v) graph) D Gn d0 dn G0' (k0 : ('e,'v) graph # ('e,'e,'v,'v) gmor # ('e,'v) graph).
     g_consistent ts G0 D Gn d0 dn G0' k0 ==>
     ?Gn' kn. g_extension_diagram (MAP FST ts) G0 G0' k0 Gn Gn' kn) /\
  (!(TG : ('e,'v) graph) ts (G0 : ('e,'v) graph # ('e,'e,'v,'v) gmor) D Gn d0 dn G0' k0.
     wf_graph TG /\ tg_consistent TG ts G0 D Gn d0 dn G0' k0 ==>
     ?Gn' kn. tg_extension_diagram TG (MAP FST ts) G0 G0' k0 Gn Gn' kn)
Proof
  strip_tac >> conj_tac >> rpt strip_tac >>
  fs[fagt_3_27_u1_def, fagt_3_27_u1_consistent_def,
     fagt_3_27_u1_typed_def, fagt_3_27_u1_tconsistent_def]
  >- (`is_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) /\
       is_adhesive_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)`
        by simp[fagt_2_12_c2, fagt_4_6] >>
      drule_all fagt_3_28_aux_1 >> simp[]) >>
  `is_category (GraphsTG TG : (('e,'e,'v,'v) gmor,
                               ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) /\
   is_adhesive_category (GraphsTG TG : (('e,'e,'v,'v) gmor,
                               ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)`
    by simp[fagt_2_12_c3, fagt_4_6] >>
  drule_all fagt_3_28_aux_1 >> simp[]
QED
