Theory hlr7_14c2

Ancestors hlr7_13 hlr7_1c1 hlr7_11 hlr7_2 hlr6_29u1 hlr4_16 graph3_20 agraph11_11 graph2_2 graph2_1 catA_1 pred_set

(* aux for 7.14-c2: P, a single node *)
Definition c714_P_def:
  c714_P = <| V := {0n}; E := ({} : num set); s := (\e. ARB : num); t := (\e. ARB : num) |>
End

(* aux for 7.14-c2: C, a single node with a loop *)
Definition c714_C_def:
  c714_C = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End

(* aux for 7.14-c2: R, nodes 1 and 2 with an edge from 1 to 2 *)
Definition c714_R_def:
  c714_R = <| V := {1n; 2n}; E := {0n}; s := (\e. 1n); t := (\e. 2n) |>
End

(* aux for 7.14-c2: the inclusion a : P -> C *)
Definition c714_a_def:
  c714_a = <| fV := restrict {0n} (\v. v); fE := (\e. ARB : num) |>
End

(* aux for 7.14-c2: the example graphs are graphs and a is injective *)
Theorem c714_aux_1:
  wf_graph c714_P /\ wf_graph c714_C /\ wf_graph c714_R /\
  is_gmor c714_P c714_C c714_a /\ gmor_inj c714_P c714_C c714_a
Proof
  rw[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def, c714_P_def, c714_C_def,
     c714_R_def, c714_a_def, restrict_def]
QED

(* aux for 7.14-c2: a weak epi-M' factorisation from an E-M' factorisation, tagged *)
Theorem c714_aux_2:
  !(C : ('o,'m) cat) Mp.
    has_em_factorization (tag_cat C) {h | ?A B. epi (tag_cat C) A B h} Mp ==>
    has_weak_epi_mprime_factorization (tag_cat C) Mp
Proof
  rpt gen_tac >> rewrite_tac[fagt_A_15_def] >> strip_tac >>
  qpat_x_assum `!A B f D D' e m e' m'. _` kall_tac >>
  rw[fagt_6_29_u1_epi_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  fs[is_em_fact_def] >>
  qexistsl_tac [`D`,`e`,`m`] >> simp[] >>
  `e IN (tag_cat C).hom A' B'` by fs[fagt_A_12_epi_def] >>
  qpat_x_assum `e IN (tag_cat C).hom A D` mp_tac >>
  qpat_x_assum `e IN (tag_cat C).hom A' B'` mp_tac >>
  simp[fagt_11_11_aux_1] >> rpt strip_tac >> gvs[]
QED

(* aux for 7.14-c2: injective P -> H extend along a exactly when every node has a loop *)
Theorem c714_aux_3:
  !H : (num,num) graph.
    wf_graph H ==>
    ((!p. gmor_inj c714_P H p ==>
          ?q. gmor_inj c714_C H q /\ gmor_comp c714_P q c714_a = p) <=>
     !v. v IN H.V ==> ?e. e IN H.E /\ H.s e = v /\ H.t e = v)
Proof
  rpt strip_tac >> eq_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `<| fV := restrict {0n} (\x. v); fE := (\e. ARB) |>` mp_tac) >>
      impl_tac >- rw[fagt_2_4_inj_def, fagt_2_4_def, c714_P_def, restrict_def] >>
      strip_tac >>
      `q.fV 0 = v` by
        (qpat_x_assum `gmor_comp _ _ _ = _` (mp_tac o Q.AP_TERM `\g. g.fV 0`) >>
         simp[gmor_comp_def, restrict_def, c714_P_def, c714_a_def]) >>
      qexists_tac `q.fE 0` >>
      fs[fagt_2_4_inj_def, fagt_2_4_def, c714_C_def] >> metis_tac[])
  >> `p.fV 0 IN H.V` by fs[fagt_2_4_inj_def, fagt_2_4_def, c714_P_def] >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `<| fV := restrict {0n} (\x. p.fV 0); fE := restrict {0n} (\x. e) |>` >>
  conj_tac
  >- rw[fagt_2_4_inj_def, fagt_2_4_def, c714_C_def, restrict_def] >>
  simp[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def,
       c714_P_def, c714_a_def] >>
  fs[fagt_2_4_inj_def, fagt_2_4_def, c714_P_def] >> rw[] >> fs[]
QED

(* aux for 7.14-c2: monomorphisms of Graphs are the injective morphisms *)
Theorem c714_aux_4:
  !(G1 : (num,num) graph) G2 f.
    wf_graph G1 /\ wf_graph G2 ==> (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)
Proof
  rpt strip_tac >>
  mp_tac (INST_TYPE [``:'v`` |-> ``:num``, ``:'e`` |-> ``:num``] fagt_4_16) >>
  simp[]
QED


(* Claim 7.14-c2 p159 l33 | deps: Thm 7.13, Def 7.2, Def 7.11, Ex 7.14 | proof: book *)
Theorem fagt_7_14_c2:
  !(H : (num,num) graph) n.
    wf_graph H /\ is_gmor c714_R H n ==>
    (acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H))
       (acc_of_con (tag_cat Graphs) (tag_mono (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)) (tag_mono Graphs) c714_R
          (con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, 'i) constraint)) <=>
     con_sat (tag_cat Graphs) (tag_mono Graphs) H
       (con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, 'i) constraint)) /\
    (con_sat (tag_cat Graphs) (tag_mono Graphs) H
       (con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, 'i) constraint) <=>
     !v. v IN H.V ==> ?e. e IN H.E /\ H.s e = v /\ H.t e = v)
Proof
  rpt gen_tac >> strip_tac >>
  strip_assume_tac c714_aux_1 >>
  `is_adhesive_category (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)` by
    (mp_tac (INST_TYPE [``:'v`` |-> ``:num``, ``:'e`` |-> ``:num``] fagt_4_16) >> simp[]) >>
  `c71_props (tag_cat (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat))
             (tag_mono Graphs)` by
    (mp_tac (INST_TYPE [``:'v`` |-> ``:num``, ``:'e`` |-> ``:num``] fagt_7_1_c1) >> simp[]) >>
  fs[c71_props_def] >>
  `is_adhesive_hlr_category (tag_cat (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat))
     (tag_mono Graphs)` by simp[fagt_3_20_aux_2, fagt_2_12_c2] >>
  `has_weak_epi_mprime_factorization
     (tag_cat (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)) (tag_mono Graphs)` by
    metis_tac[c714_aux_2] >>
  `is_category (tag_cat (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat))` by
    simp[fagt_11_11_aux_3, fagt_2_12_c2] >>
  `mono Graphs c714_P c714_C c714_a` by simp[c714_aux_4] >>
  conj_tac
  >- (qspecl_then [`tag_cat (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)`,`tag_mono (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)`,`tag_mono (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)`,
                    `con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, 'i) constraint`,`c714_R`]
        mp_tac fagt_7_13 >>
      impl_tac >- (simp[con_in_M_def, fagt_11_11_aux_1, tag_mono_def] >> fs[Graphs_def]) >>
      strip_tac >>
      `H IN Graphs.obj /\ n IN Graphs.hom c714_R H` by simp[Graphs_def] >>
      first_x_assum (qspecl_then [`H`,`(c714_R,(n,H))`] mp_tac) >>
      simp[fagt_11_11_aux_1] >> disch_then ACCEPT_TAC)
  >> `(!G : (num,num) graph. G IN Graphs.obj <=> wf_graph G) /\
      (!(A : (num,num) graph) B f. f IN Graphs.hom A B <=> is_gmor A B f) /\
      (!(A : (num,num) graph) B Cc g f. Graphs.comp A B Cc g f = gmor_comp A g f)` by
       simp[Graphs_def] >>
  simp[fagt_7_2_def, fagt_11_11_aux_1, tag_mono_def, PULL_EXISTS] >>
  `!(G1 : (num,num) graph) G2 f. wf_graph G1 /\ wf_graph G2 ==>
             (is_gmor G1 G2 f /\ mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)` by
    (rpt strip_tac >> simp[c714_aux_4] >> metis_tac[fagt_2_4_inj_def]) >>
  simp[] >> qspec_then `H` mp_tac c714_aux_3 >> simp[] >>
  disch_then (SUBST1_TAC o SYM) >> metis_tac[fagt_2_4_inj_def]
QED
