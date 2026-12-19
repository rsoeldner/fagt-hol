Theory hlr5_28c2

Ancestors graph2_2 graph2_1 pred_set

(* Claim 5.28-c2 p123 l24 | deps: Def 5.25, Def 2.1, Def 2.4, Def 2.6 | proof: own *)
Theorem fagt_5_28_c2:
  !A1 A2 (C : ('v, 'e) graph) f1 f2.
    wf_graph A1 /\ wf_graph A2 /\ wf_graph C /\
    is_gmor A1 C f1 /\ is_gmor A2 C f2 ==>
    ?(K : ('v, 'e) graph) e1 e2 m.
      wf_graph K /\ is_gmor A1 K e1 /\ is_gmor A2 K e2 /\
      (!v. v IN K.V ==> (?a. a IN A1.V /\ e1.fV a = v) \/
                        (?a. a IN A2.V /\ e2.fV a = v)) /\
      (!x. x IN K.E ==> (?a. a IN A1.E /\ e1.fE a = x) \/
                        (?a. a IN A2.E /\ e2.fE a = x)) /\
      gmor_inj K C m /\
      gmor_comp A1 m e1 = f1 /\ gmor_comp A2 m e2 = f2
Proof
  rpt strip_tac >>
  qabbrev_tac `KG = <| V := IMAGE f1.fV A1.V UNION IMAGE f2.fV A2.V;
                      E := IMAGE f1.fE A1.E UNION IMAGE f2.fE A2.E;
                      s := C.s; t := C.t |>` >>
  qexistsl_tac [`KG`, `f1`, `f2`, `gmor_id KG`] >>
  fs[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def, gmor_id_def, gmor_comp_def,
     restrict_def, Abbr`KG`] >>
  rw[] >> rw[gmor_component_equality, FUN_EQ_THM] >> rw[] >>
  metis_tac[]
QED

(* Claim 5.28-c2 p123 l24 | deps: Def 5.25, Def 2.1, Def 2.4, Def 2.6 | proof: own *)
Theorem fagt_5_28_c2_typed:
  !TG A1 t1 A2 t2 (C : ('v, 'e) graph) tc f1 f2.
    wf_graph A1 /\ wf_graph A2 /\ wf_graph C /\
    is_typed_gmor TG A1 t1 C tc f1 /\ is_typed_gmor TG A2 t2 C tc f2 ==>
    ?(K : ('v, 'e) graph) tk e1 e2 m.
      wf_graph K /\
      is_typed_gmor TG A1 t1 K tk e1 /\ is_typed_gmor TG A2 t2 K tk e2 /\
      (!v. v IN K.V ==> (?a. a IN A1.V /\ e1.fV a = v) \/
                        (?a. a IN A2.V /\ e2.fV a = v)) /\
      (!x. x IN K.E ==> (?a. a IN A1.E /\ e1.fE a = x) \/
                        (?a. a IN A2.E /\ e2.fE a = x)) /\
      is_typed_gmor TG K tk C tc m /\ gmor_inj K C m /\
      gmor_comp A1 m e1 = f1 /\ gmor_comp A2 m e2 = f2
Proof
  rpt strip_tac >>
  qabbrev_tac `KG = <| V := IMAGE f1.fV A1.V UNION IMAGE f2.fV A2.V;
                       E := IMAGE f1.fE A1.E UNION IMAGE f2.fE A2.E;
                       s := C.s; t := C.t |>` >>
  qexistsl_tac [`KG`, `<| fV := restrict KG.V tc.fV; fE := restrict KG.E tc.fE |>`,
                `f1`, `f2`, `gmor_id KG`] >>
  fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def,
     gmor_id_def, gmor_comp_def, restrict_def, Abbr`KG`] >>
  rw[] >> rw[gmor_component_equality, FUN_EQ_THM] >> rw[] >>
  metis_tac[]
QED
