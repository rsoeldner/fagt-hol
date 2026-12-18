Theory graph3_4b

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 relation

(* aux for 3.41-c4 *)
Definition g44_P_def:
  g44_P = <| V := {0n}; E := ({} : num set); s := (\e. ARB : num); t := (\e. ARB : num) |>
End
Definition g44_C_def:
  g44_C = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End
Definition g44_a_def:
  g44_a = <| fV := (\v. if v = 0n then 0n else ARB); fE := (\e. ARB : num) |>
End
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_1:
  wf_graph g44_P /\ wf_graph g44_C /\ is_gmor g44_P g44_C g44_a
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g44_P_def, g44_C_def, g44_a_def]
QED
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_2:
  g44_C.V = {0n} /\ g44_C.E = {0n} /\ g44_C.s 0 = 0 /\ g44_C.t 0 = 0 /\
  g44_P.V = {0n} /\ g44_P.E = {}
Proof
  EVAL_TAC
QED
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_3:
  wf_graph (G : (num,num) graph) /\ x IN G.V /\ e IN G.E /\ G.s e = x /\ G.t e = x ==>
  gmor_inj g44_C G <| fV := (\v. if v = 0n then x else ARB);
                      fE := (\e'. if e' = 0n then e else ARB) |>
Proof
  strip_tac >>
  strip_assume_tac fagt_3_41_c4_aux_2 >>
  rw[fagt_2_4_inj_def, fagt_2_4_def] >> rw[] >> fs[]
QED
(* Claim 3.41-c4 p66 l24 | deps: Def 3.39 | proof: book *)
Theorem fagt_3_41_c4:
  wf_graph g44_P /\ wf_graph g44_C /\ is_gmor g44_P g44_C g44_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (gcon_sat G (gcon_atom g44_P g44_C g44_a) <=>
     !v. v IN G.V ==> ?e. e IN G.E /\ G.s e = v /\ G.t e = v)
Proof
  strip_assume_tac fagt_3_41_c4_aux_1 >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >> simp[fagt_3_39_def] >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      first_x_assum (qspec_then
        `<| fV := (\x. if x = 0n then v else ARB); fE := (\e. ARB) |>` mp_tac) >>
      impl_tac
      >- (rw[fagt_2_4_inj_def, fagt_2_4_def, g44_P_def] >> rw[])
      >- (strip_tac >>
          qpat_x_assum `gmor_comp _ _ _ = _` mp_tac >>
          simp[gmor_comp_def, restrict_def, g44_P_def, g44_a_def,
               gmor_component_equality, FUN_EQ_THM] >>
          disch_then (qspec_then `0` mp_tac) >> simp[] >> strip_tac >>
          qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def]) >>
          qexists_tac `q.fE 0` >>
          `0n IN g44_C.E` by EVAL_TAC >>
          `g44_C.s 0 = 0 /\ g44_C.t 0 = 0` by EVAL_TAC >>
          `!e. e IN g44_C.E ==> q.fE e IN G.E` by metis_tac[] >>
          `!e. e IN g44_C.E ==> q.fV (g44_C.s e) = G.s (q.fE e)` by metis_tac[] >>
          `!e. e IN g44_C.E ==> q.fV (g44_C.t e) = G.t (q.fE e)` by metis_tac[] >>
          first_assum (qspec_then `0` mp_tac) >>
          first_assum (qspec_then `0` mp_tac) >>
          first_assum (qspec_then `0` mp_tac) >>
          asm_rewrite_tac[] >> metis_tac[]))
  >- (strip_tac >> rpt strip_tac >>
      qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def]) >>
      `0n IN g44_P.V` by EVAL_TAC >>
      `p.fV 0 IN G.V` by metis_tac[] >>
      `?e'. e' IN G.E /\ G.s e' = p.fV 0 /\ G.t e' = p.fV 0` by metis_tac[] >>
      pop_assum strip_assume_tac >>
      `g44_C.V = {0n} /\ g44_C.E = {0n} /\ g44_C.s 0 = 0 /\ g44_C.t 0 = 0` by EVAL_TAC >>
      `g44_P.V = {0n} /\ g44_P.E = {}` by EVAL_TAC >>
      qexists_tac `<| fV := (\x. if x = 0n then p.fV 0 else ARB); fE := (\e. if e = 0n then e' else ARB) |>` >>
      conj_tac
      >- (irule fagt_3_41_c4_aux_3 >> rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (REWRITE_TAC[gmor_comp_def, gmor_component_equality] >>
          conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
          REWRITE_TAC[restrict_def] >> BETA_TAC
          >- (Cases_on `n IN g44_P.V`
              >- (`n = 0n` by metis_tac[pred_setTheory.IN_SING] >>
                  pop_assum SUBST_ALL_TAC >>
                  rpt (pop_assum kall_tac) >> simp[g44_a_def, fagt_3_41_c4_aux_2])
              >- (`p.fV n = ARB` by metis_tac[] >> pop_assum (fn h => pop_assum (fn h2 => rpt (pop_assum kall_tac) >> simp[h, h2]))))
          >- (`n NOTIN g44_P.E` by metis_tac[pred_setTheory.NOT_IN_EMPTY] >>
              `p.fE n = ARB` by metis_tac[] >> pop_assum (fn h => pop_assum (fn h2 => rpt (pop_assum kall_tac) >> simp[h, h2])))))
QED

(* Claim 3.41-c6 p66 l34 | deps: Def 3.39, 3.41-c4 | proof: book *)
Theorem fagt_3_41_c6:
  wf_graph g44_P /\ wf_graph g44_C /\ is_gmor g44_P g44_C g44_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (gcon_sat G (gcon_neg (gcon_atom g44_P g44_C g44_a)) <=>
     ?v. v IN G.V /\ ~(?e. e IN G.E /\ G.s e = v /\ G.t e = v))
Proof
  strip_assume_tac fagt_3_41_c4 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >>
  `gcon_sat G (gcon_atom g44_P g44_C g44_a) <=>
   !v. v IN G.V ==> ?e. e IN G.E /\ G.s e = v /\ G.t e = v` by
    (qpat_assum `∀G. _` (fn th => qspec_then `G` mp_tac th) >> simp[]) >>
  simp[fagt_3_39_def] >> metis_tac[]
QED

(* Def 3.42-u1 p66 l51 | deps: Def 3.39 | proof: book *)
Definition fagt_3_42_u1_def:
  fagt_3_42_u1 (G : ('v,'e) graph) (P : ('v,'e) graph) (C : ('v,'e) graph)
          (a : ('v,'v,'e,'e) gmor) <=>
    wf_graph G /\ wf_graph P /\ wf_graph C /\ is_gmor P C a /\
    (!p. gmor_inj P G p ==>
         ~(?q. gmor_inj C G q /\ gmor_comp P q a = p))
End

(* Def 3.47 p68 l24 | deps: Def 3.45 | proof: book *)
Definition fagt_3_47_nac_def:
  fagt_3_47_nac (L : ('v,'e) graph) (G : ('v,'e) graph)
                 (m : ('v,'v,'e,'e) gmor) (X : ('v,'e) graph)
                 (x : ('v,'v,'e,'e) gmor) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     ~(?p. gmor_inj X G p /\ gmor_comp L p x = m)
End

(* Def 3.47 p68 l31 | deps: Def 3.45 | proof: book *)
Definition fagt_3_47_def:
  fagt_3_47 (L : ('v,'e) graph) (G : ('v,'e) graph)
                    (m : ('v,'v,'e,'e) gmor) (X : ('v,'e) graph)
                    (x : ('v,'v,'e,'e) gmor) (I : 'i set)
                    (Cf : 'i -> ('v,'e) graph)
                    (xif : 'i -> ('v,'v,'e,'e) gmor) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
     (!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
          ~(?i q. i IN I /\ gmor_inj (Cf i) G q /\
                  gmor_comp X q (xif i) = p))
End

(* aux for 3.49-c5 *)
Definition g349_D2_def:
  g349_D2 = <| V := {1n;2}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349_E12_def:
  g349_E12 = <| V := {1n;2}; E := {1n}; s := (\e. 1n); t := (\e. 2n) |>
End
Definition g349_B12_def:
  g349_B12 = <| V := {1n;2}; E := {1n;2};
                s := (\e. if e = 1 then 1n else 2);
                t := (\e. if e = 1 then 2n else 1) |>
End
Definition g349_x_def:
  g349_x = <| fV := restrict {1n;2} (\v. v); fE := restrict {} (\e:num. e) |>
End
Definition g349_x1_def:
  g349_x1 = <| fV := restrict {1n;2} (\v. v); fE := restrict {1n} (\e:num. e) |>
End
Theorem fagt_3_49_c5_aux_0:
  g349_D2.V = {1n;2} /\ g349_D2.E = {} /\
  g349_E12.V = {1n;2} /\ g349_E12.E = {1n} /\
  g349_B12.V = {1n;2} /\ g349_B12.E = {1n;2}
Proof
  EVAL_TAC
QED
(* aux for 3.49-c5 *)
Theorem fagt_3_49_c5_aux_1:
  wf_graph g349_D2 /\ wf_graph g349_E12 /\ wf_graph g349_B12 /\
  is_gmor g349_D2 g349_E12 g349_x /\ is_gmor g349_E12 g349_B12 g349_x1
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g349_D2_def, g349_E12_def, g349_B12_def,
     g349_x_def, g349_x1_def, restrict_def] >> rw[] >> fs[]
QED
(* aux for 3.49-c5 *)
Theorem fagt_3_49_c5_aux_2:
  gmor_comp g349_D2 p g349_x = m ==>
  p.fV 1 = m.fV 1 /\ p.fV 2 = m.fV 2
Proof
  rw[] >> simp[gmor_comp_def, restrict_def, g349_D2_def, g349_x_def]
QED
(* Claim 3.49-c5 p69 l28 | deps: Def 3.45 | proof: own *)
Theorem fagt_3_49_c5:
  !G m. wf_graph (G : (num,num) graph) /\ gmor_inj g349_D2 G m ==>
    (acon_sat g349_D2 G m
       (acon_atom {0n} g349_E12 g349_x (\i. g349_B12) (\i. g349_x1)) <=>
     ((?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = m.fV 2) ==>
      (?e. e IN G.E /\ G.s e = m.fV 2 /\ G.t e = m.fV 1)))
Proof
  rpt strip_tac >>
  `m.fV 1 <> m.fV 2` by
    (strip_tac >>
     `!v1 v2. v1 IN g349_D2.V /\ v2 IN g349_D2.V /\ m.fV v1 = m.fV v2 ==> v1 = v2`
       by metis_tac[fagt_2_4_inj_def] >>
     `1n IN g349_D2.V /\ 2n IN g349_D2.V` by
       simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
     first_x_assum (qspecl_then [`1`,`2`] mp_tac) >>
     asm_simp_tac std_ss []) >>
  `is_gmor g349_D2 G m` by fs[fagt_2_4_inj_def] >>
  assume_tac fagt_3_49_c5_aux_1 >>
  simp[fagt_3_45_def] >> eq_tac
  >- (strip_tac >> strip_tac >>
      first_x_assum (qspec_then `<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else m.fV 2);
                                   fE := restrict {1n} (\x. e) |>` mp_tac) >>
      impl_tac
      >- (conj_tac
          >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
              simp_tac std_ss [fagt_3_49_c5_aux_0, g349_E12_def, restrict_def,
                               pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
                               pred_setTheory.NOT_IN_EMPTY] >>
              fs[fagt_2_4_def, fagt_3_49_c5_aux_0] >>
              rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >>
              metis_tac[fagt_2_4_def, fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT])
          >- (simp[gmor_comp_def, g349_D2_def, g349_x_def, restrict_def, gmor_component_equality,
                   FUN_EQ_THM] >> rw[] >>
                  qpat_x_assum `is_gmor g349_D2 G m` (mp_tac o REWRITE_RULE [fagt_2_4_def, fagt_3_49_c5_aux_0]) >>
                  rw[] >> metis_tac[]))
      >- (strip_tac >>
          qexists_tac `q.fE 2` >>
          `q.fV 1 = m.fV 1 /\ q.fV 2 = m.fV 2` by
            (qpat_x_assum `gmor_comp _ _ _ = _` (fn th =>
               mp_tac (AP_TERM ``\r:(num,num,num,num) gmor. (r.fV 1n, r.fV 2n)`` th)) >>
             simp[gmor_comp_def, restrict_def, g349_E12_def, g349_x1_def,
                  fagt_3_49_c5_aux_0]) >>
          `is_gmor g349_B12 G q` by metis_tac[fagt_2_4_inj_def] >>
          `2n IN g349_B12.E` by simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
          `q.fE 2 IN G.E` by metis_tac[fagt_2_4_def] >>
          `q.fV (g349_B12.s 2) = G.s (q.fE 2)` by metis_tac[fagt_2_4_def] >>
          `q.fV (g349_B12.t 2) = G.t (q.fE 2)` by metis_tac[fagt_2_4_def] >>
          `g349_B12.s 2 = 2n /\ g349_B12.t 2 = 1n` by EVAL_TAC >>
          fs[]))
  >- (strip_tac >> rpt strip_tac >>
      `p.fV 1 = m.fV 1 /\ p.fV 2 = m.fV 2` by metis_tac[fagt_3_49_c5_aux_2] >>
      `is_gmor g349_E12 G p` by metis_tac[fagt_2_4_inj_def] >>
      `1n IN g349_E12.E` by simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
      `p.fE 1 IN G.E /\ p.fV (g349_E12.s 1) = G.s (p.fE 1) /\
       p.fV (g349_E12.t 1) = G.t (p.fE 1)` by metis_tac[fagt_2_4_def] >>
      `g349_E12.s 1 = 1n /\ g349_E12.t 1 = 2n` by EVAL_TAC >>
      `?e'. e' IN G.E /\ G.s e' = m.fV 2 /\ G.t e' = m.fV 1` by
        (first_x_assum irule >> qexists_tac `p.fE 1` >> fs[]) >>
      `p.fE 1 <> e'` by (strip_tac >> fs[]) >>
      qpat_x_assum `gmor_inj g349_E12 G p` (fn th =>
        strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c5_aux_0] th)) >>
      `m.fV 1 IN G.V /\ m.fV 2 IN G.V` by
        (qpat_x_assum `!v. v IN {1n;2} ==> p.fV v IN G.V` (fn th =>
           mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `2` th)) >>
         simp_tac std_ss [pred_setTheory.IN_INSERT] >> metis_tac[]) >>
      `G.s (p.fE 1) = m.fV 1 /\ G.t (p.fE 1) = m.fV 2` by
        (metis_tac[])  >>
      `p.fV 1 <> p.fV 2` by metis_tac[] >>
      qexists_tac `<| fV := restrict {1n;2} p.fV;
                      fE := restrict {1n;2} (\x. if x = 1 then p.fE 1 else e') |>` >>
      conj_tac
      >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
          simp_tac std_ss [fagt_3_49_c5_aux_0, restrict_def, g349_B12_def,
                           pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
          rpt conj_tac >> rpt strip_tac >> simp_tac (srw_ss()) [] >> rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> TRY (asm_simp_tac std_ss [] >> NO_TAC) >> TRY (qpat_x_assum `~(_ \/ _)` mp_tac >> asm_simp_tac std_ss [] >> NO_TAC) >>
          TRY (qpat_x_assum `!v. v NOTIN _ ==> p.fV v = ARB` (qspec_then `v` mp_tac) >>
               simp_tac std_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
               asm_simp_tac std_ss [] >> NO_TAC) >>
          TRY (rpt BasicProvers.VAR_EQ_TAC >> pop_assum mp_tac >>
               simp_tac (srw_ss()) [] >>
               qpat_x_assum `p.fV 1 <> p.fV 2` mp_tac >>
               metis_tac[] >> NO_TAC) >> metis_tac[])
      >- (REWRITE_TAC[gmor_comp_def, g349_x1_def, g349_E12_def, gmor_component_equality] >>
          conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
          simp_tac (srw_ss()) [restrict_def]
          >- (Cases_on `n = 1 \/ n = 2` >> simp_tac std_ss [] >>
              qpat_x_assum `!v. v NOTIN _ ==> p.fV v = ARB` (qspec_then `n` mp_tac) >>
              simp_tac std_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
              strip_tac >> Cases_on `n = 1 \/ n = 2` >> pop_assum (fn c => qpat_x_assum `_ ==> _` mp_tac >> assume_tac c) >>
              simp_tac std_ss [] >> metis_tac[])
          >- (Cases_on `n = 1` >> simp_tac std_ss []
              >- (pop_assum SUBST_ALL_TAC >> simp_tac std_ss [])
              >- (qpat_x_assum `!e. e NOTIN _ ==> p.fE e = ARB` (qspec_then `n` mp_tac) >>
                  simp_tac std_ss [pred_setTheory.IN_SING] >> strip_tac >>
                  asm_simp_tac bool_ss [] >> simp_tac std_ss []))))
QED

(* aux for 3.49-c6 *)
Definition g349c6_D1_def:
  g349c6_D1 = <| V := {1n}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349c6_D2_def:
  g349c6_D2 = <| V := {1n;2}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349c6_E12_def:
  g349c6_E12 = <| V := {1n;2}; E := {1n}; s := (\e. 1n); t := (\e. 2n) |>
End
Definition g349c6_E21_def:
  g349c6_E21 = <| V := {1n;2}; E := {1n}; s := (\e. 2n); t := (\e. 1n) |>
End
Definition g349c6_x_def:
  g349c6_x = <| fV := restrict {1n} (\v. v); fE := restrict {} (\e:num. e) |>
End
Definition g349c6_xi_def:
  g349c6_xi = <| fV := restrict {1n;2} (\v. v); fE := restrict {} (\e:num. e) |>
End
Theorem fagt_3_49_c6_aux_0:
  g349c6_D1.V = {1n} /\ g349c6_D1.E = {} /\
  g349c6_D2.V = {1n;2} /\ g349c6_D2.E = {} /\
  g349c6_E12.V = {1n;2} /\ g349c6_E12.E = {1n} /\
  g349c6_E12.s 1 = 1 /\ g349c6_E12.t 1 = 2 /\
  g349c6_E21.V = {1n;2} /\ g349c6_E21.E = {1n} /\
  g349c6_E21.s 1 = 2 /\ g349c6_E21.t 1 = 1
Proof
  EVAL_TAC
QED
Theorem fagt_3_49_c6_aux_1:
  wf_graph g349c6_D1 /\ wf_graph g349c6_D2 /\ wf_graph g349c6_E12 /\
  wf_graph g349c6_E21 /\ is_gmor g349c6_D1 g349c6_D2 g349c6_x /\
  is_gmor g349c6_D2 g349c6_E12 g349c6_xi /\
  is_gmor g349c6_D2 g349c6_E21 g349c6_xi
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g349c6_D1_def, g349c6_D2_def, g349c6_E12_def,
     g349c6_E21_def, g349c6_x_def, g349c6_xi_def, restrict_def] >> rw[]
QED
(* aux for 3.49-c6: a pair of distinct nodes gives an injective p *)
Theorem fagt_3_49_c6_aux_2:
  a IN (G : (num,num) graph).V /\ w IN G.V /\ a <> w ==>
  gmor_inj g349c6_D2 G
    <| fV := restrict {1n;2} (\v. if v = 1 then a else w);
       fE := restrict {} (\e:num. e) |>
Proof
  strip_tac >>
  REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] >>
  simp_tac (srw_ss()) [restrict_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[]
QED
(* aux for 3.49-c6 *)
Theorem fagt_3_49_c6_aux_3:
  is_gmor g349c6_D1 G m ==>
  gmor_comp g349c6_D1
    <| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w);
       fE := restrict {} (\e:num. e) |> g349c6_x = m
Proof
  strip_tac >>
  `!v. v NOTIN {1n} ==> m.fV v = ARB` by
    metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0] >>
  `!e. m.fE e = ARB` by metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0, pred_setTheory.NOT_IN_EMPTY] >>
  REWRITE_TAC[gmor_comp_def, g349c6_x_def, gmor_component_equality, fagt_3_49_c6_aux_0] >>
  conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  simp_tac (srw_ss()) [restrict_def] >>
  Cases_on `n = 1`
  >> asm_simp_tac std_ss [pred_setTheory.IN_SING]
QED
(* aux for 3.49-c6: read an edge off a witness q *)
Theorem fagt_3_49_c6_aux_4:
  is_gmor g349c6_E12 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p ==>
  ?e. e IN G.E /\ G.s e = p.fV 1 /\ G.t e = p.fV 2
Proof
  strip_tac >>
  `p.fV 1 = q.fV 1 /\ p.fV 2 = q.fV 2` by
    (pop_assum (SUBST_ALL_TAC o SYM) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D2_def, g349c6_xi_def]) >>
  qexists_tac `q.fE 1` >>
  `1n IN g349c6_E12.E` by simp_tac (srw_ss()) [fagt_3_49_c6_aux_0] >>
  `q.fE 1 IN G.E /\ q.fV (g349c6_E12.s 1) = G.s (q.fE 1) /\
   q.fV (g349c6_E12.t 1) = G.t (q.fE 1)` by metis_tac[fagt_2_4_def] >>
  fs[fagt_3_49_c6_aux_0]
QED
Theorem fagt_3_49_c6_aux_5:
  is_gmor g349c6_E21 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p ==>
  ?e. e IN G.E /\ G.s e = p.fV 2 /\ G.t e = p.fV 1
Proof
  strip_tac >>
  `p.fV 1 = q.fV 1 /\ p.fV 2 = q.fV 2` by
    (pop_assum (SUBST_ALL_TAC o SYM) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D2_def, g349c6_xi_def]) >>
  qexists_tac `q.fE 1` >>
  `1n IN g349c6_E21.E` by simp_tac (srw_ss()) [fagt_3_49_c6_aux_0] >>
  `q.fE 1 IN G.E /\ q.fV (g349c6_E21.s 1) = G.s (q.fE 1) /\
   q.fV (g349c6_E21.t 1) = G.t (q.fE 1)` by metis_tac[fagt_2_4_def] >>
  fs[fagt_3_49_c6_aux_0]
QED
(* aux for 3.49-c6: extend p along the inclusion over one edge *)
Theorem fagt_3_49_c6_aux_6:
  gmor_inj g349c6_D2 (G : (num,num) graph) p /\ E.V = {1n;2} /\ E.E = {1n} /\
  e IN G.E /\ G.s e = p.fV (E.s 1) /\ G.t e = p.fV (E.t 1) /\
  E.s 1 IN {1n;2} /\ E.t 1 IN {1n;2} ==>
  ?q. gmor_inj E G q /\ gmor_comp g349c6_D2 q g349c6_xi = p
Proof
  strip_tac >>
  qpat_x_assum `gmor_inj _ _ _` (fn th =>
    strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
  qexists_tac `<| fV := p.fV; fE := restrict {1n} (\x. e) |>` >>
  conj_tac
  >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
      ASM_REWRITE_TAC[] >> simp_tac std_ss [restrict_def, pred_setTheory.IN_SING] >>
      rpt conj_tac >> rpt strip_tac >> simp_tac (srw_ss()) [] >>
      TRY (first_x_assum irule >> simp_tac (srw_ss()) [] >> NO_TAC) >>
      TRY (res_tac >> NO_TAC) >> TRY (first_assum (ACCEPT_TAC o SYM) >> NO_TAC) >>
      TRY (qpat_x_assum `e' <> 1` (fn th => REWRITE_TAC [th]) >> NO_TAC) >>
      TRY (pop_assum (assume_tac o SIMP_RULE (srw_ss()) []) >>
           qpat_x_assum `!v1 v2. v1 IN _ /\ v2 IN _ /\ _ ==> _` (qspecl_then [`v1`,`v2`] mp_tac) >>
           asm_simp_tac bool_ss [] >> NO_TAC) >> FAIL_TAC "b")
  >- (REWRITE_TAC[gmor_comp_def, g349c6_xi_def, gmor_component_equality] >>
      conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
      simp_tac (srw_ss()) [restrict_def, g349c6_D2_def]
      >- (Cases_on `n = 1 \/ n = 2` >> simp_tac std_ss [] >>
          metis_tac[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY])
      >- (metis_tac[pred_setTheory.NOT_IN_EMPTY]))
QED
(* Claim 3.49-c6 p69 l32 | deps: Def 3.45 | proof: own *)
Theorem fagt_3_49_c6:
  !G m. wf_graph (G : (num,num) graph) /\ is_gmor g349c6_D1 G m ==>
    (acon_sat g349c6_D1 G m
       (acon_atom {1n;2n} g349c6_D2 g349c6_x
          (\i. if i = 1 then g349c6_E12 else g349c6_E21) (\i. g349c6_xi)) <=>
     (!w. w IN G.V /\ w <> m.fV 1 ==>
          (?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = w) \/
          (?e. e IN G.E /\ G.s e = w /\ G.t e = m.fV 1)))
Proof
  rpt strip_tac >> assume_tac fagt_3_49_c6_aux_1 >>
  `m.fV 1 IN G.V` by metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0, pred_setTheory.IN_SING] >>
  simp_tac std_ss [fagt_3_45_def] >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      first_x_assum (qspec_then `<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w);
                                    fE := restrict {} (\e:num. e) |>` mp_tac) >>
      impl_tac
      >- (conj_tac >- metis_tac[fagt_3_49_c6_aux_2] >- metis_tac[fagt_3_49_c6_aux_3])
      >- (strip_tac >>
          Cases_on `i = 1`
          >- (qpat_x_assum `i = 1` SUBST_ALL_TAC >> disj1_tac >>
              `is_gmor g349c6_E12 G q` by
                (qpat_x_assum `gmor_inj (if _ then _ else _) G q` mp_tac >> simp_tac std_ss [fagt_2_4_inj_def] >> metis_tac[]) >>
              `?e. e IN G.E /\ G.s e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 1 /\ G.t e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 2` by metis_tac[fagt_3_49_c6_aux_4] >>
              pop_assum strip_assume_tac >> qexists_tac `e` >>
              pop_assum mp_tac >> pop_assum mp_tac >> simp_tac (srw_ss()) [restrict_def] >> rpt strip_tac >> first_assum ACCEPT_TAC)
          >- (disj2_tac >>
              `is_gmor g349c6_E21 G q` by
                (qpat_x_assum `gmor_inj (if _ then _ else _) G q` mp_tac >> asm_simp_tac std_ss [fagt_2_4_inj_def] >> metis_tac[]) >>
              `?e. e IN G.E /\ G.s e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 2 /\ G.t e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 1` by metis_tac[fagt_3_49_c6_aux_5] >>
              pop_assum strip_assume_tac >> qexists_tac `e` >>
              pop_assum mp_tac >> pop_assum mp_tac >> simp_tac (srw_ss()) [restrict_def] >> rpt strip_tac >> first_assum ACCEPT_TAC)))
  >- (strip_tac >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      TRY (metis_tac[] >> NO_TAC) >> rpt strip_tac >>
      `p.fV 1 = m.fV 1` by
        (qpat_x_assum `gmor_comp _ _ _ = m` (SUBST_ALL_TAC o SYM) >>
         simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D1_def, g349c6_x_def]) >>
      `p.fV 2 IN G.V /\ p.fV 1 IN G.V` by
        (qpat_x_assum `gmor_inj g349c6_D2 G p` (fn th =>
           strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
         metis_tac[pred_setTheory.IN_INSERT]) >>
      `p.fV 2 <> m.fV 1` by
        (qpat_x_assum `gmor_inj g349c6_D2 G p` (fn th =>
           strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
         strip_tac >>
         `2n = 1n` suffices_by simp_tac std_ss [] >>
         qpat_x_assum `!v1 v2. v1 IN {1n;2} /\ v2 IN {1n;2} /\ _ ==> _` (qspecl_then [`2`,`1`] mp_tac) >>
         asm_simp_tac std_ss [pred_setTheory.IN_INSERT]) >>
      first_x_assum (qspec_then `p.fV 2` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac
      >- (qexistsl_tac [`1`,`@q. gmor_inj g349c6_E12 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p`] >>
          simp_tac std_ss [pred_setTheory.IN_INSERT] >>
          SELECT_ELIM_TAC >> conj_tac
          >- (irule fagt_3_49_c6_aux_6 >> rpt conj_tac >>
              TRY (qexists_tac `e` >> asm_simp_tac std_ss [fagt_3_49_c6_aux_0] >> NO_TAC) >>
              asm_simp_tac std_ss [fagt_3_49_c6_aux_0, pred_setTheory.IN_INSERT])
          >- (rpt strip_tac >> asm_simp_tac std_ss []))
      >- (qexistsl_tac [`2`,`@q. gmor_inj g349c6_E21 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p`] >>
          simp_tac std_ss [pred_setTheory.IN_INSERT] >>
          SELECT_ELIM_TAC >> conj_tac
          >- (irule fagt_3_49_c6_aux_6 >> rpt conj_tac >>
              TRY (qexists_tac `e` >> asm_simp_tac std_ss [fagt_3_49_c6_aux_0] >> NO_TAC) >>
              asm_simp_tac std_ss [fagt_3_49_c6_aux_0, pred_setTheory.IN_INSERT])
          >- (rpt strip_tac >> asm_simp_tac std_ss [])))
QED
