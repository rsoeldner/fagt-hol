Theory hlr5_17c2

Ancestors hlr5_16 hlr5_14 hlr5_2 hlr5_1 graph3_4 graph2_2 graph2_1 catA_1 pred_set

(* aux for 5.17-c2: M = injective graph morphisms *)
Definition c517_M_def:
  c517_M = {f | ?A B. gmor_inj (A : (num,num) graph) (B : (num,num) graph) f}
End

(* aux for 5.17-c2: inclusion morphism, ARB outside the source *)
Definition c517_incl_def:
  c517_incl (A : ('v,'e) graph) =
    <| fV := (\v. if v IN A.V then v else ARB);
       fE := (\e. if e IN A.E then e else ARB) |>
End

(* aux for 5.17-c2: addVertex has R1 = {z}, z = 2; addEdge has L2 = {x,y}, x = 0, y = 1 *)
Definition c517_R1_def:
  c517_R1 = <| V := {2n}; E := {}; s := (\e. ARB); t := (\e. ARB) |> : (num,num) graph
End

Definition c517_L2_def:
  c517_L2 = <| V := {0n;1}; E := {}; s := (\e. ARB); t := (\e. ARB) |> : (num,num) graph
End

Definition c517_R2_def:
  c517_R2 = <| V := {0n;1}; E := {0n}; s := (\e. 0n); t := (\e. 1n) |> : (num,num) graph
End

Definition c517_R_def:
  c517_R = <| V := {0n;1;2}; E := {0n}; s := (\e. 0n); t := (\e. 1n) |> : (num,num) graph
End

(* aux for 5.17-c2: a disjoint union of graphs is a coproduct in Graphs *)
Theorem fagt_5_17_c2_aux_1:
  !(A : ('v,'e) graph) B D.
    wf_graph A /\ wf_graph B /\ wf_graph D /\
    DISJOINT A.V B.V /\ DISJOINT A.E B.E /\
    D.V = A.V UNION B.V /\ D.E = A.E UNION B.E /\
    (!e. e IN A.E ==> D.s e = A.s e /\ D.t e = A.t e) /\
    (!e. e IN B.E ==> D.s e = B.s e /\ D.t e = B.t e) ==>
    is_coproduct Graphs (A,B,D) (c517_incl A, c517_incl B)
Proof
  rpt strip_tac >> simp[fagt_A_26_def, Graphs_def] >> rpt conj_tac >>
  TRY (simp[fagt_2_4_def, c517_incl_def] >> fs[fagt_2_1_def] >> rw[] >> fs[] >> NO_TAC) >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac >>
  TRY (qexists_tac `<| fV := (\v. if v IN A.V then f.fV v else if v IN B.V then g.fV v else ARB);
                    fE := (\e. if e IN A.E then f.fE e else if e IN B.E then g.fE e else ARB) |>` >>
    simp[fagt_2_4_def, gmor_comp_def, c517_incl_def, restrict_def, gmor_component_equality, FUN_EQ_THM]) >>
  TRY (fs[fagt_2_4_def, fagt_2_1_def, pred_setTheory.IN_DISJOINT] >> rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >> res_tac >> fs[] >> metis_tac[] >> NO_TAC) >>
  rpt strip_tac >> simp[gmor_component_equality, FUN_EQ_THM] >>
  fs[fagt_2_4_def, gmor_comp_def, c517_incl_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  conj_tac >> rpt strip_tac
  >- (Cases_on `x IN A.V`
      >- (qpat_assum `!x. (if x IN A.V then h.fV x else ARB) = _` (qspec_then `x` mp_tac) >>
          qpat_assum `!x. (if x IN A.V then h'.fV x else ARB) = _` (qspec_then `x` mp_tac) >> rpt strip_tac >> fs[] >> TRY (metis_tac[]))
      >- (Cases_on `x IN B.V`
          >- (qpat_assum `!x. (if x IN B.V then h.fV x else ARB) = _` (qspec_then `x` mp_tac) >>
              qpat_assum `!x. (if x IN B.V then h'.fV x else ARB) = _` (qspec_then `x` mp_tac) >> rpt strip_tac >> fs[] >> TRY (metis_tac[]))
          >- (`h.fV x = ARB` by (qpat_assum `!v. v NOTIN D.V ==> h.fV v = _` irule >> simp[IN_DEF]) >>
              `h'.fV x = ARB` by (qpat_assum `!v. v NOTIN D.V ==> h'.fV v = _` irule >> simp[IN_DEF]) >> simp[])))
  >- (Cases_on `x IN A.E`
      >- (qpat_assum `!x. (if x IN A.E then h.fE x else ARB) = _` (qspec_then `x` mp_tac) >>
          qpat_assum `!x. (if x IN A.E then h'.fE x else ARB) = _` (qspec_then `x` mp_tac) >> rpt strip_tac >> fs[] >> TRY (metis_tac[]))
      >- (Cases_on `x IN B.E`
          >- (qpat_assum `!x. (if x IN B.E then h.fE x else ARB) = _` (qspec_then `x` mp_tac) >>
              qpat_assum `!x. (if x IN B.E then h'.fE x else ARB) = _` (qspec_then `x` mp_tac) >> rpt strip_tac >> fs[] >> TRY (metis_tac[]))
          >- (`h.fE x = ARB` by (qpat_assum `!v. v NOTIN D.E ==> h.fE v = _` irule >> simp[IN_DEF]) >>
              `h'.fE x = ARB` by (qpat_assum `!v. v NOTIN D.E ==> h'.fE v = _` irule >> simp[IN_DEF]) >> simp[])))
QED

(* Claim 5.17-c2 p115 l20 | deps: Def 5.16, Ex 5.15, Ex 5.5 | proof: own *)
Theorem fagt_5_17_c2:
  is_parallel_production Graphs c517_M
    (gempty, gempty, c517_R1, gempty_mor, gempty_mor)
    (c517_L2, c517_L2, c517_R2, gmor_id c517_L2, c517_incl c517_L2)
    (c517_L2, c517_L2, c517_R, gmor_id c517_L2, c517_incl c517_L2)
    (c517_incl gempty, c517_incl c517_L2) (c517_incl gempty, c517_incl c517_L2)
    (c517_incl c517_R1, c517_incl c517_R2)
Proof
  `is_coproduct Graphs (gempty,c517_L2,c517_L2) (c517_incl gempty,c517_incl c517_L2)` by
    (irule fagt_5_17_c2_aux_1 >>
     simp[gempty_def, c517_L2_def, fagt_2_1_def]) >>
  `is_coproduct Graphs (c517_R1,c517_R2,c517_R) (c517_incl c517_R1,c517_incl c517_R2)` by
    (irule fagt_5_17_c2_aux_1 >>
     simp[c517_R1_def, c517_R2_def, c517_R_def, fagt_2_1_def, pred_setTheory.IN_DISJOINT] >>
     rpt conj_tac >> rw[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  simp[fagt_5_16_def, fagt_5_1_def] >>
  simp[Graphs_def, c517_M_def] >> rpt conj_tac >>
  TRY (simp[gempty_def, c517_R1_def, c517_L2_def, c517_R2_def, c517_R_def, fagt_2_1_def,
            fagt_2_4_def, gempty_mor_def, gmor_id_def, c517_incl_def, restrict_def, fagt_2_4_inj_def] >>
       rw[] >> fs[] >> NO_TAC) >>
  TRY (rpt (first_x_assum kall_tac) >>
       (FIRST (map (fn (a,b) => qexistsl_tac [a,b] >>
          simp[gempty_def, c517_R1_def, c517_L2_def, c517_R2_def, c517_R_def, fagt_2_1_def,
               fagt_2_4_def, gempty_mor_def, gmor_id_def, c517_incl_def, restrict_def, fagt_2_4_inj_def] >> NO_TAC)
          [(`gempty`,`c517_L2`),(`c517_L2`,`c517_L2`),(`c517_L2`,`c517_R2`),(`gempty`,`gempty`)]
        ))) >>
  rw[gmor_comp_def, gempty_def, gempty_mor_def, gmor_id_def, c517_incl_def, c517_R1_def, c517_L2_def,
     c517_R2_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >> rw[]
QED
