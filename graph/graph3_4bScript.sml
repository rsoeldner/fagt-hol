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

(* Def 3.48-u1 p69 l8 | deps: Def 3.45, Def 3.47 | proof: book *)
Definition fagt_3_48_u1_def:
  fagt_3_48_u1 (L : ('v,'e) graph) (G : ('v,'e) graph)
               (m : ('v,'v,'e,'e) gmor) (X : ('v,'e) graph)
               (x : ('v,'v,'e,'e) gmor) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     ?p. gmor_inj X G p /\ gmor_comp L p x = m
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
(* aux for 3.49-c1 *)
Theorem fagt_3_49_c1_aux_1:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) e0.
    gmor_inj g349_D2 G m /\ e0 IN G.E /\
    G.s e0 = m.fV 1 /\ G.t e0 = m.fV 2 ==>
    gmor_inj g349_E12 G
      <| fV := m.fV; fE := restrict {1n} (\x. e0) |>
Proof
  rpt strip_tac >>
  qpat_x_assum `gmor_inj g349_D2 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def, fagt_2_4_def]) >>
  strip_assume_tac fagt_3_49_c5_aux_0 >>
  `g349_E12.s 1n = 1n /\ g349_E12.t 1n = 2n` by EVAL_TAC >>
  PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
  SIMP_TAC (srw_ss()) [restrict_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> metis_tac[])
  >- (rpt strip_tac >>
      `e = 1n` by metis_tac[pred_setTheory.IN_SING] >>
      qpat_x_assum `e = 1n` SUBST_ALL_TAC >>
      SIMP_TAC (srw_ss()) [restrict_def, pred_setTheory.IN_SING] >>
      metis_tac[])
  >- (rpt strip_tac >> metis_tac[])
  >- (rpt strip_tac >>
      `e <> 1n` by metis_tac[pred_setTheory.IN_SING] >>
      qpat_x_assum `e <> 1n` (fn th =>
        SIMP_TAC (srw_ss()) [restrict_def, pred_setTheory.IN_SING, th]))
  >- (rpt strip_tac >>
      `e = 1n` by metis_tac[pred_setTheory.IN_SING] >>
      qpat_x_assum `e = 1n` SUBST_ALL_TAC >>
      qpat_x_assum `g349_E12.s 1n = 1n` (fn th =>
        SIMP_TAC (srw_ss()) [th]) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `e = 1n` by metis_tac[pred_setTheory.IN_SING] >>
      qpat_x_assum `e = 1n` SUBST_ALL_TAC >>
      qpat_x_assum `g349_E12.t 1n = 2n` (fn th =>
        SIMP_TAC (srw_ss()) [th]) >>
      metis_tac[])
  >- (rpt strip_tac >> metis_tac[pred_setTheory.IN_SING])
  >- (rpt strip_tac >>
      `e1 = 1n /\ e2 = 1n` by metis_tac[pred_setTheory.IN_SING] >>
      metis_tac[])
QED

(* aux for 3.49-c1 *)
Theorem fagt_3_49_c1_aux_2:
  !(m : (num,num,num,num) gmor) e.
    (!v. v NOTIN g349_D2.V ==> m.fV v = ARB) /\
    (!e. e NOTIN g349_D2.E ==> m.fE e = ARB) ==>
    gmor_comp g349_D2
      <| fV := m.fV; fE := restrict {1n} (\x. e) |> g349_x = m
Proof
  rpt strip_tac >>
  REWRITE_TAC[gmor_comp_def, gmor_component_equality] >>
  conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  ASM_SIMP_TAC (srw_ss()) [restrict_def, g349_x_def, g349_D2_def,
     pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
     pred_setTheory.NOT_IN_EMPTY] >>
  Cases_on `n = 1n \/ n = 2n`
  >- simp[]
  >- fs[g349_D2_def, pred_setTheory.IN_INSERT,
        pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY]
QED

(* Claim 3.49-c1 p69 l16 | deps: Def 3.45, Def 3.47, Rem 3.48 | proof: book *)
Theorem fagt_3_49_c1:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ gmor_inj g349_D2 G m ==>
    (fagt_3_48_u1 g349_D2 G m g349_E12 g349_x <=>
     ?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = m.fV 2)
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c5_aux_0 >>
  strip_assume_tac fagt_3_49_c5_aux_1 >>
  qpat_x_assum `gmor_inj g349_D2 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def, fagt_2_4_def]) >>
  `is_gmor g349_D2 G m` by
    (REWRITE_TAC[fagt_2_4_def] >> rpt conj_tac >>
     rpt (first_assum ACCEPT_TAC)) >>
  `gmor_inj g349_D2 G m` by
    (REWRITE_TAC[fagt_2_4_inj_def] >> rpt conj_tac >>
     rpt (first_assum ACCEPT_TAC)) >>
  `(!v. v IN g349_D2.V ==> m.fV v IN G.V) /\
   (!v. v NOTIN g349_D2.V ==> m.fV v = ARB) /\
   (!e. e NOTIN g349_D2.E ==> m.fE e = ARB) /\
   (!v1 v2. v1 IN g349_D2.V /\ v2 IN g349_D2.V /\
            m.fV v1 = m.fV v2 ==> v1 = v2)` by metis_tac[] >>
  `fagt_3_48_u1 g349_D2 G m g349_E12 g349_x <=>
     ?p. gmor_inj g349_E12 G p /\ gmor_comp g349_D2 p g349_x = m` by
    (fs[fagt_3_48_u1_def]) >>
  qpat_x_assum `fagt_3_48_u1 g349_D2 G m g349_E12 g349_x <=> _`
    (fn th => REWRITE_TAC[th]) >>
  eq_tac
  >- (strip_tac >>
      `p.fV 1 = m.fV 1 /\ p.fV 2 = m.fV 2` by metis_tac[fagt_3_49_c5_aux_2] >>
      `is_gmor g349_E12 G p` by metis_tac[fagt_2_4_inj_def] >>
      `1n IN g349_E12.E` by metis_tac[pred_setTheory.IN_SING] >>
      `p.fE 1 IN G.E` by metis_tac[fagt_2_4_def] >>
      `p.fV (g349_E12.s 1) = G.s (p.fE 1) /\
       p.fV (g349_E12.t 1) = G.t (p.fE 1)` by metis_tac[fagt_2_4_def] >>
      `g349_E12.s 1 = 1n /\ g349_E12.t 1 = 2n` by EVAL_TAC >>
      `G.s (p.fE 1) = m.fV 1` by metis_tac[] >>
      `G.t (p.fE 1) = m.fV 2` by metis_tac[] >>
      qexists_tac `p.fE 1` >>
      rpt conj_tac >> rpt (first_assum ACCEPT_TAC))
  >- (strip_tac >>
      qexists_tac `<| fV := m.fV; fE := restrict {1n} (\x. e) |>` >>
      conj_tac
      >- metis_tac[fagt_3_49_c1_aux_1]
      >- metis_tac[fagt_3_49_c1_aux_2])
QED

(* Claim 3.49-c2 p69 l19 | deps: Def 3.45, Def 3.47 | proof: own *)
Theorem fagt_3_49_c2:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ gmor_inj g349_D2 G m ==>
    (fagt_3_47_nac g349_D2 G m g349_E12 g349_x <=>
     ~(?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = m.fV 2))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c5_aux_1 >>
  `is_gmor g349_D2 G m` by metis_tac[fagt_2_4_inj_def] >>
  `fagt_3_47_nac g349_D2 G m g349_E12 g349_x <=>
     ~fagt_3_48_u1 g349_D2 G m g349_E12 g349_x` by
    (rw[fagt_3_47_nac_def, fagt_3_48_u1_def] >> metis_tac[]) >>
  `fagt_3_48_u1 g349_D2 G m g349_E12 g349_x <=>
     ?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = m.fV 2` by
    (qspecl_then [`G`,`m`] mp_tac fagt_3_49_c1 >>
     impl_tac >- metis_tac[] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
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
          rpt conj_tac >> rpt strip_tac >> simp_tac (srw_ss()) [] >> rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> TRY (qpat_x_assum `~(_ \/ _)` mp_tac >> asm_simp_tac std_ss [] >> NO_TAC) >>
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

(* aux for 3.44-c1 *)
Definition g344_C_def:
  g344_C = <|
    V := {0n; 1n; 2n; 3n; 4n};
    E := {0n; 1n; 2n; 3n};
    s := \e. if e = 0 then 2 else if e = 1 then 2 else
              if e = 2 then 3 else if e = 3 then 3 else ARB;
    t := \e. if e = 0 then 0 else if e = 1 then 4 else
              if e = 2 then 1 else if e = 3 then 4 else ARB |>
End

Definition g344_tC_def:
  g344_tC = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 0 else
              if v = 2 then 1 else if v = 3 then 1 else
              if v = 4 then 2 else ARB;
    fE := \e. if e = 0 then 6 else if e = 1 then 7 else
              if e = 2 then 6 else if e = 3 then 7 else ARB |>
End

Definition g344_conn_def:
  g344_conn (G : (num,num) graph) (tG : (num,num,num,num) gmor)
            (r : num) (p : num) <=>
    ?t' e1 e2. t' IN G.V /\ tG.fV t' = 1 /\
               e1 IN G.E /\ G.s e1 = t' /\ G.t e1 = p /\
               e2 IN G.E /\ G.s e2 = t' /\ G.t e2 = r
End

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_0:
  g344_C.V = {0n;1n;2n;3n;4n} /\
  g344_C.E = {0n;1n;2n;3n} /\
  g344_C.s 0 = 2 /\ g344_C.s 1 = 2 /\ g344_C.s 2 = 3 /\ g344_C.s 3 = 3 /\
  g344_C.t 0 = 0 /\ g344_C.t 1 = 4 /\ g344_C.t 2 = 1 /\ g344_C.t 3 = 4 /\
  g344_tC.fV 0 = 0 /\ g344_tC.fV 1 = 0 /\ g344_tC.fV 2 = 1 /\
  g344_tC.fV 3 = 1 /\ g344_tC.fV 4 = 2 /\
  g344_tC.fE 0 = 6 /\ g344_tC.fE 1 = 7 /\
  g344_tC.fE 2 = 6 /\ g344_tC.fE 3 = 7
Proof
  EVAL_TAC
QED

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_1:
  wf_graph g344_C /\ is_typed_graph sf_TG g344_C g344_tC
Proof
  rw[fagt_2_1_def, fagt_2_6_def, fagt_2_4_def, g344_C_def, g344_tC_def, sf_TG_def] >> rw[]
QED

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_2a:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor) e.
    is_typed_graph sf_TG G tG /\ e IN G.E /\
    tG.fV (G.s e) = 1 /\ tG.fV (G.t e) = 0 ==> tG.fE e = 6
Proof
  rpt strip_tac >> fs[fagt_2_6_def, fagt_2_4_def] >> metis_tac[fagt_3_41_c1_aux_6a0]
QED

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_2b:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor) e.
    is_typed_graph sf_TG G tG /\ e IN G.E /\
    tG.fV (G.s e) = 1 /\ tG.fV (G.t e) = 2 ==> tG.fE e = 7
Proof
  rpt strip_tac >> fs[fagt_2_6_def, fagt_2_4_def] >> metis_tac[fagt_3_41_c1_aux_6b0]
QED

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_3:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (q : (num,num,num,num) gmor).
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    is_typed_gmor sf_TG g344_C g344_tC G tG q /\
    gmor_inj g344_C G q ==>
    ?r' t1 t2 p1 p2 e1 e2 e3 e4.
      r' IN G.V /\ tG.fV r' = 2 /\
      t1 IN G.V /\ tG.fV t1 = 1 /\
      t2 IN G.V /\ tG.fV t2 = 1 /\ t1 <> t2 /\
      p1 IN G.V /\ tG.fV p1 = 0 /\
      p2 IN G.V /\ tG.fV p2 = 0 /\ p1 <> p2 /\
      e1 IN G.E /\ G.s e1 = t1 /\ G.t e1 = p1 /\
      e2 IN G.E /\ G.s e2 = t1 /\ G.t e2 = r' /\
      e3 IN G.E /\ G.s e3 = t2 /\ G.t e3 = p2 /\
      e4 IN G.E /\ G.s e4 = t2 /\ G.t e4 = r'
Proof
  rpt strip_tac >>
  `is_gmor g344_C G q` by fs[fagt_2_6_mor_def] >>
  `(!v. v IN g344_C.V ==> q.fV v IN G.V) /\
   (!e. e IN g344_C.E ==> q.fE e IN G.E) /\
   (!e. e IN g344_C.E ==> q.fV (g344_C.s e) = G.s (q.fE e)) /\
   (!e. e IN g344_C.E ==> q.fV (g344_C.t e) = G.t (q.fE e))` by fs[fagt_2_4_def] >>
  `(!v. v IN g344_C.V ==> tG.fV (q.fV v) = g344_tC.fV v) /\
   (!e. e IN g344_C.E ==> tG.fE (q.fE e) = g344_tC.fE e)` by fs[fagt_2_6_mor_def] >>
  `(!v1 v2. v1 IN g344_C.V /\ v2 IN g344_C.V /\ q.fV v1 = q.fV v2 ==> v1 = v2) /\
   (!a b. a IN g344_C.E /\ b IN g344_C.E /\ q.fE a = q.fE b ==> a = b)` by fs[fagt_2_4_inj_def] >>
  qexistsl_tac [`q.fV 4`,`q.fV 2`,`q.fV 3`,`q.fV 0`,`q.fV 1`,
                `q.fE 0`,`q.fE 1`,`q.fE 2`,`q.fE 3`] >>
  rpt conj_tac >>
  TRY (metis_tac[fagt_3_44_c1_aux_0, pred_setTheory.IN_INSERT,
                 pred_setTheory.IN_SING]) >>
  rpt strip_tac >>
  TRY (qpat_x_assum `q.fV 2 = q.fV 3` (fn h =>
    qpat_x_assum `∀v1 v2. v1 ∈ g344_C.V ∧ v2 ∈ g344_C.V ∧ q.fV v1 = q.fV v2 ⇒ v1 = v2`
      (fn th =>
        `2n = 3n` by
          (mp_tac (Q.SPECL [`2n`,`3n`] th) >>
           SIMP_TAC bool_ss [h, fagt_3_44_c1_aux_0,
             pred_setTheory.IN_INSERT, pred_setTheory.IN_SING]) >>
        `2n <> 3n` by EVAL_TAC >>
        metis_tac[]))) >>
  TRY (qpat_x_assum `q.fV 0 = q.fV 1` (fn h =>
    qpat_x_assum `∀v1 v2. v1 ∈ g344_C.V ∧ v2 ∈ g344_C.V ∧ q.fV v1 = q.fV v2 ⇒ v1 = v2`
      (fn th =>
        `0n = 1n` by
          (mp_tac (Q.SPECL [`0n`,`1n`] th) >>
           SIMP_TAC bool_ss [h, fagt_3_44_c1_aux_0,
             pred_setTheory.IN_INSERT, pred_setTheory.IN_SING]) >>
        `0n <> 1n` by EVAL_TAC >>
        metis_tac[])))
QED

(* aux for 3.44-c1 *)
Theorem fagt_3_44_c1_aux_4:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   r' t1 t2 p1 p2 e1 e2 e3 e4.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ tG.fV r' = 2 /\
    t1 IN G.V /\ tG.fV t1 = 1 /\
    t2 IN G.V /\ tG.fV t2 = 1 /\ t1 <> t2 /\
    p1 IN G.V /\ tG.fV p1 = 0 /\
    p2 IN G.V /\ tG.fV p2 = 0 /\ p1 <> p2 /\
    e1 IN G.E /\ G.s e1 = t1 /\ G.t e1 = p1 /\
    e2 IN G.E /\ G.s e2 = t1 /\ G.t e2 = r' /\
    e3 IN G.E /\ G.s e3 = t2 /\ G.t e3 = p2 /\
    e4 IN G.E /\ G.s e4 = t2 /\ G.t e4 = r' ==>
    ?q. is_typed_gmor sf_TG g344_C g344_tC G tG q /\
        gmor_inj g344_C G q
Proof
  rpt strip_tac >>
  `tG.fE e1 = 6` by metis_tac[fagt_3_44_c1_aux_2a] >>
  `tG.fE e2 = 7` by metis_tac[fagt_3_44_c1_aux_2b] >>
  `tG.fE e3 = 6` by metis_tac[fagt_3_44_c1_aux_2a] >>
  `tG.fE e4 = 7` by metis_tac[fagt_3_44_c1_aux_2b] >>
  qexists_tac `<| fV := (\v. if v = 0 then p1 else if v = 1 then p2 else
                             if v = 2 then t1 else if v = 3 then t2 else
                             if v = 4 then r' else ARB) ;
                  fE := (\e. if e = 0 then e1 else if e = 1 then e2 else
                             if e = 2 then e3 else if e = 3 then e4 else ARB) |>` >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def] >>
      rpt conj_tac >>
      assume_tac fagt_3_44_c1_aux_1 >>
      FULL_SIMP_TAC std_ss [fagt_2_6_def, fagt_2_4_def] >>
      rw[fagt_3_44_c1_aux_0, fagt_3_41_c1_sf_table, g344_tC_def,
         g344_C_def, sf_TG_def, fagt_2_1_def, pred_setTheory.IN_INSERT,
         pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY])
  >- (PURE_REWRITE_TAC[fagt_2_4_inj_def] >>
      rpt conj_tac
      >- (PURE_REWRITE_TAC[fagt_2_4_def] >> rpt conj_tac >>
          assume_tac fagt_3_44_c1_aux_1 >>
          FULL_SIMP_TAC std_ss [fagt_2_6_def, fagt_2_4_def] >>
          rw[fagt_3_44_c1_aux_0, fagt_3_41_c1_sf_table, g344_tC_def,
             g344_C_def, sf_TG_def, fagt_2_1_def, pred_setTheory.IN_INSERT,
             pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY])
      >- (rpt strip_tac >>
          `v1 = 0 \/ v1 = 1 \/ v1 = 2 \/ v1 = 3 \/ v1 = 4` by
            (qpat_x_assum `v1 IN g344_C.V` mp_tac >>
             SIMP_TAC std_ss [fagt_3_44_c1_aux_0, pred_setTheory.IN_INSERT,
                              pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY]) >>
          `v2 = 0 \/ v2 = 1 \/ v2 = 2 \/ v2 = 3 \/ v2 = 4` by
            (qpat_x_assum `v2 IN g344_C.V` mp_tac >>
             SIMP_TAC std_ss [fagt_3_44_c1_aux_0, pred_setTheory.IN_INSERT,
                              pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY]) >>
          rw[] >> fs[])
      >- (rpt strip_tac >>
          `e1' = 0 \/ e1' = 1 \/ e1' = 2 \/ e1' = 3` by
            (qpat_x_assum `e1' IN g344_C.E` mp_tac >>
             SIMP_TAC std_ss [fagt_3_44_c1_aux_0, pred_setTheory.IN_INSERT,
                              pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY]) >>
          `e2' = 0 \/ e2' = 1 \/ e2' = 2 \/ e2' = 3` by
            (qpat_x_assum `e2' IN g344_C.E` mp_tac >>
             SIMP_TAC std_ss [fagt_3_44_c1_aux_0, pred_setTheory.IN_INSERT,
                              pred_setTheory.IN_SING, pred_setTheory.NOT_IN_EMPTY]) >>
          rw[] >> fs[]))
QED

(* Claim 3.44-c1 p67 l13 | deps: Def 3.42-u1, Ex 3.6, Ex 3.41 | proof: book *)
Theorem fagt_3_44_c1:
  wf_graph sf_TG /\ wf_graph g344_C /\
  is_typed_graph sf_TG g344_C g344_tC /\
  (!(G : (num,num) graph) (tG : (num,num,num,num) gmor).
     wf_graph G /\ is_typed_graph sf_TG G tG ==>
     (tcon_sat sf_TG G tG (tcon_neg (tcon_pc g344_C g344_tC)) <=>
        ~(?r' t1 t2 p1 p2 e1 e2 e3 e4.
           r' IN G.V /\ tG.fV r' = 2 /\
           t1 IN G.V /\ tG.fV t1 = 1 /\
           t2 IN G.V /\ tG.fV t2 = 1 /\ t1 <> t2 /\
           p1 IN G.V /\ tG.fV p1 = 0 /\
           p2 IN G.V /\ tG.fV p2 = 0 /\ p1 <> p2 /\
           e1 IN G.E /\ G.s e1 = t1 /\ G.t e1 = p1 /\
           e2 IN G.E /\ G.s e2 = t1 /\ G.t e2 = r' /\
           e3 IN G.E /\ G.s e3 = t2 /\ G.t e3 = p2 /\
           e4 IN G.E /\ G.s e4 = t2 /\ G.t e4 = r')) /\
     ((!r'. r' IN G.V /\ tG.fV r' = 2 ==>
          !p1 p2. p1 IN G.V /\ tG.fV p1 = 0 /\
                   p2 IN G.V /\ tG.fV p2 = 0 /\
                   g344_conn G tG r' p1 /\ g344_conn G tG r' p2 ==>
                   p1 = p2) ==>
        tcon_sat sf_TG G tG (tcon_neg (tcon_pc g344_C g344_tC))))
Proof
  strip_assume_tac fagt_3_44_c1_aux_1 >>
  `wf_graph sf_TG` by
    (rw[fagt_2_1_def, sf_TG_def, pred_setTheory.IN_INSERT,
        pred_setTheory.NOT_IN_EMPTY]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> DISCH_TAC >>
      `wf_graph G` by metis_tac[] >>
      `is_typed_graph sf_TG G tG` by metis_tac[] >>
      `tcon_sat sf_TG G tG (tcon_pc g344_C g344_tC) <=>
         (wf_graph G /\ is_typed_graph sf_TG G tG /\
          ?q. is_typed_gmor sf_TG g344_C g344_tC G tG q /\
              gmor_inj g344_C G q)` by
        (qspecl_then [`sf_TG`,`G`,`tG`,`g344_C`,`g344_tC`]
           mp_tac (CONJUNCT2 fagt_3_40_u1_sat) >>
         impl_tac >- metis_tac[fagt_3_44_c1_aux_1] >>
         strip_tac >> first_assum ACCEPT_TAC) >>
      conj_tac
      >- (REWRITE_TAC[tcon_sat_def] >>
          qpat_x_assum `tcon_sat sf_TG G tG (tcon_pc g344_C g344_tC) <=> _`
            (fn th => REWRITE_TAC[th]) >>
          metis_tac[fagt_3_44_c1_aux_3, fagt_3_44_c1_aux_4])
      >- (DISCH_TAC >>
          `!r' t1 t2 p1 p2 e1 e2 e3 e4.
              r' IN G.V /\ tG.fV r' = 2 /\
              t1 IN G.V /\ tG.fV t1 = 1 /\
              t2 IN G.V /\ tG.fV t2 = 1 /\ t1 <> t2 /\
              p1 IN G.V /\ tG.fV p1 = 0 /\
              p2 IN G.V /\ tG.fV p2 = 0 /\ p1 <> p2 /\
              e1 IN G.E /\ G.s e1 = t1 /\ G.t e1 = p1 /\
              e2 IN G.E /\ G.s e2 = t1 /\ G.t e2 = r' /\
              e3 IN G.E /\ G.s e3 = t2 /\ G.t e3 = p2 /\
              e4 IN G.E /\ G.s e4 = t2 /\ G.t e4 = r' ==> F` by
            (rpt strip_tac >>
             `g344_conn G tG r' p1` by metis_tac[g344_conn_def] >>
             `g344_conn G tG r' p2` by metis_tac[g344_conn_def] >>
             `p1 = p2` by metis_tac[] >>
             fs[]) >>
          `~(?r' t1 t2 p1 p2 e1 e2 e3 e4.
              r' IN G.V /\ tG.fV r' = 2 /\
              t1 IN G.V /\ tG.fV t1 = 1 /\
              t2 IN G.V /\ tG.fV t2 = 1 /\ t1 <> t2 /\
              p1 IN G.V /\ tG.fV p1 = 0 /\
              p2 IN G.V /\ tG.fV p2 = 0 /\ p1 <> p2 /\
              e1 IN G.E /\ G.s e1 = t1 /\ G.t e1 = p1 /\
              e2 IN G.E /\ G.s e2 = t1 /\ G.t e2 = r' /\
              e3 IN G.E /\ G.s e3 = t2 /\ G.t e3 = p2 /\
              e4 IN G.E /\ G.s e4 = t2 /\ G.t e4 = r')` by metis_tac[] >>
          `~tcon_sat sf_TG G tG (tcon_pc g344_C g344_tC)` by
            metis_tac[fagt_3_44_c1_aux_3] >>
          REWRITE_TAC[tcon_sat_def] >> metis_tac[]))
QED

(* Claim 3.48-c1 p68 l43 | deps: Def 3.45, Def 3.47 | proof: book *)
Theorem fagt_3_48_c1:
  (!(L : ('v,'e) graph) (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
    (X : ('v,'e) graph) (x : ('v,'v,'e,'e) gmor).
     fagt_3_47_nac L G m X x <=>
     acon_sat L G m
       (acon_atom ({} : num set) X x (\i. ARB) (\i. ARB))) /\
  (!(TG : ('vt,'et) graph) (L : ('v,'e) graph)
    (tL : ('v,'vt,'e,'et) gmor)
    (G : ('v,'e) graph) (tG : ('v,'vt,'e,'et) gmor)
    (X : ('v,'e) graph) (tX : ('v,'vt,'e,'et) gmor)
    (x : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor).
     wf_graph L /\ wf_graph G /\ wf_graph X /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_graph TG X tX /\
     is_typed_gmor TG L tL G tG m /\
     is_typed_gmor TG L tL X tX x ==>
     ((!p. is_typed_gmor TG X tX G tG p /\ gmor_inj X G p /\
           gmor_comp L p x = m ==> F) <=>
      tacon_sat TG L tL G tG m
        (tacon_atom ({} : num set) X tX x (\i. ARB) (\i. ARB) (\i. ARB)))) /\
  (!(L : ('v,'e) graph) (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
    (X : ('v,'e) graph) (x : ('v,'v,'e,'e) gmor)
    (I : 'i set) (Cf : 'i -> ('v,'e) graph)
    (xif : 'i -> ('v,'v,'e,'e) gmor).
     fagt_3_47 L G m X x I Cf xif <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
     (!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
          !i. i IN I ==>
              ~(?q. gmor_inj (Cf i) G q /\ gmor_comp X q (xif i) = p)))
Proof
  rpt conj_tac
  >- (rw[fagt_3_47_nac_def, fagt_3_45_def] >> metis_tac[])
  >- (rpt strip_tac >> rw[tacon_sat_def] >> metis_tac[])
  >- (rw[fagt_3_47_def] >> metis_tac[])
QED

(* aux for 3.49-c3 *)
Definition g349_D1_def:
  g349_D1 = <| V := {1n}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349_Xto_def:
  g349_Xto = <| V := {1n; 2n}; E := {1n};
                 s := (\e. 1n); t := (\e. 2n) |>
End
Definition g349_Xfrom_def:
  g349_Xfrom = <| V := {1n; 2n}; E := {1n};
                   s := (\e. 2n); t := (\e. 1n) |>
End
Definition g349_xto_def:
  g349_xto = <| fV := restrict {1n} (\v. v);
                fE := restrict {} (\e:num. e) |>
End
Definition g349_xfrom_def:
  g349_xfrom = <| fV := restrict {1n} (\v. v);
                 fE := restrict {} (\e:num. e) |>
End
(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_0:
  g349_D1.V = {1n} /\ g349_D1.E = {} /\
  g349_Xto.V = {1n;2n} /\ g349_Xto.E = {1n} /\
  g349_Xto.s 1n = 1n /\ g349_Xto.t 1n = 2n /\
  g349_Xfrom.V = {1n;2n} /\ g349_Xfrom.E = {1n} /\
  g349_Xfrom.s 1n = 2n /\ g349_Xfrom.t 1n = 1n
Proof
  EVAL_TAC
QED
(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_1:
  wf_graph g349_D1 /\ wf_graph g349_Xto /\ wf_graph g349_Xfrom /\
  is_gmor g349_D1 g349_Xto g349_xto /\
  is_gmor g349_D1 g349_Xfrom g349_xfrom
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g349_D1_def, g349_Xto_def,
     g349_Xfrom_def, g349_xto_def, g349_xfrom_def, restrict_def] >> rw[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_2:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor)
   (p : (num,num,num,num) gmor).
    gmor_inj g349_Xto G p /\
    gmor_comp g349_D1 p g349_xto = m ==>
    ?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
          ((G.s e = m.fV 1 /\ G.t e = w) \/
           (G.s e = w /\ G.t e = m.fV 1))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  qpat_x_assum `gmor_inj g349_Xto G p`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def, fagt_2_4_def]) >>
  qpat_x_assum `gmor_comp g349_D1 p g349_xto = m` (fn th =>
    mp_tac (AP_TERM ``\r:(num,num,num,num) gmor. r.fV 1n`` th)) >>
  REWRITE_TAC[gmor_comp_def, restrict_def, g349_D1_def, g349_xto_def] >>
  SIMP_TAC (srw_ss()) [] >>
  strip_tac >>
  `p.fV 2 <> p.fV 1` by
    (strip_tac >>
     `2n IN g349_Xto.V /\ 1n IN g349_Xto.V` by EVAL_TAC >>
     `2n <> 1n` by EVAL_TAC >>
     metis_tac[]) >>
  qexistsl_tac [`p.fE 1`, `p.fV 2`] >>
  `1n IN g349_Xto.E` by metis_tac[pred_setTheory.IN_SING] >>
  `p.fE 1 IN G.E` by metis_tac[] >>
  `2n IN g349_Xto.V` by EVAL_TAC >>
  `p.fV 2 IN G.V` by metis_tac[] >>
  `p.fV (g349_Xto.s 1) = G.s (p.fE 1)` by metis_tac[] >>
  `p.fV (g349_Xto.t 1) = G.t (p.fE 1)` by metis_tac[] >>
  `G.s (p.fE 1) = m.fV 1` by metis_tac[] >>
  `G.t (p.fE 1) = p.fV 2` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_3:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor)
   (p : (num,num,num,num) gmor).
    gmor_inj g349_Xfrom G p /\
    gmor_comp g349_D1 p g349_xfrom = m ==>
    ?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
          ((G.s e = m.fV 1 /\ G.t e = w) \/
           (G.s e = w /\ G.t e = m.fV 1))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  qpat_x_assum `gmor_inj g349_Xfrom G p`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def, fagt_2_4_def]) >>
  qpat_x_assum `gmor_comp g349_D1 p g349_xfrom = m` (fn th =>
    mp_tac (AP_TERM ``\r:(num,num,num,num) gmor. r.fV 1n`` th)) >>
  REWRITE_TAC[gmor_comp_def, restrict_def, g349_D1_def, g349_xfrom_def] >>
  SIMP_TAC (srw_ss()) [] >>
  strip_tac >>
  `p.fV 2 <> p.fV 1` by
    (strip_tac >>
     `2n IN g349_Xfrom.V /\ 1n IN g349_Xfrom.V` by EVAL_TAC >>
     `2n <> 1n` by EVAL_TAC >>
     metis_tac[]) >>
  qexistsl_tac [`p.fE 1`, `p.fV 2`] >>
  `1n IN g349_Xfrom.E` by metis_tac[pred_setTheory.IN_SING] >>
  `p.fE 1 IN G.E` by metis_tac[] >>
  `2n IN g349_Xfrom.V` by EVAL_TAC >>
  `p.fV 2 IN G.V` by metis_tac[] >>
  `p.fV (g349_Xfrom.s 1) = G.s (p.fE 1)` by metis_tac[] >>
  `p.fV (g349_Xfrom.t 1) = G.t (p.fE 1)` by metis_tac[] >>
  `G.s (p.fE 1) = p.fV 2` by metis_tac[] >>
  `G.t (p.fE 1) = m.fV 1` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_4:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) e w.
    wf_graph G /\ is_gmor g349_D1 G m /\
    e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
    G.s e = m.fV 1 /\ G.t e = w ==>
    gmor_inj g349_Xto G
      <| fV := restrict {1n;2n} (\v. if v = 1n then m.fV 1 else w);
         fE := restrict {1n} (\x. e) |>
Proof
  rpt strip_tac >>
  qpat_x_assum `is_gmor g349_D1 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_def]) >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
  SIMP_TAC (srw_ss()) [restrict_def] >>
  rpt conj_tac >> fs[] >> rw[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_5:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) e w.
    wf_graph G /\ is_gmor g349_D1 G m /\
    e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
    G.s e = w /\ G.t e = m.fV 1 ==>
    gmor_inj g349_Xfrom G
      <| fV := restrict {1n;2n} (\v. if v = 1n then m.fV 1 else w);
         fE := restrict {1n} (\x. e) |>
Proof
  rpt strip_tac >>
  qpat_x_assum `is_gmor g349_D1 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_def]) >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
  SIMP_TAC (srw_ss()) [restrict_def] >>
  rpt conj_tac >> fs[] >> rw[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_6:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) e w.
    is_gmor g349_D1 G m ==>
    gmor_comp g349_D1
      <| fV := restrict {1n;2n} (\v. if v = 1n then m.fV 1 else w);
         fE := restrict {1n} (\x. e) |> g349_xto = m
Proof
  rpt strip_tac >>
  qpat_x_assum `is_gmor g349_D1 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_def]) >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  REWRITE_TAC[gmor_comp_def, gmor_component_equality] >>
  conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  ASM_SIMP_TAC (srw_ss()) [restrict_def, g349_xto_def, g349_D1_def,
    pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
    pred_setTheory.NOT_IN_EMPTY] >>
  rw[]
QED

(* aux for 3.49-c3 *)
Theorem fagt_3_49_c3_aux_7:
  g349_xto = g349_xfrom
Proof
  rw[g349_xto_def, g349_xfrom_def]
QED

(* Claim 3.49-c3 p69 l22 | deps: Def 3.45, Def 3.47, Rem 3.48 | proof: book *)
Theorem fagt_3_49_c3:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ is_gmor g349_D1 G m ==>
    ((fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto \/
      fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom) <=>
     ?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
           ((G.s e = m.fV 1 /\ G.t e = w) \/
            (G.s e = w /\ G.t e = m.fV 1)))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  strip_assume_tac fagt_3_49_c3_aux_1 >>
  `fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto <=>
     ?p. gmor_inj g349_Xto G p /\
         gmor_comp g349_D1 p g349_xto = m` by
    (fs[fagt_3_48_u1_def]) >>
  `fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom <=>
     ?p. gmor_inj g349_Xfrom G p /\
         gmor_comp g349_D1 p g349_xfrom = m` by
    (fs[fagt_3_48_u1_def]) >>
  qpat_x_assum `fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto <=> _`
    (fn th => REWRITE_TAC[th]) >>
  qpat_x_assum `fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom <=> _`
    (fn th => REWRITE_TAC[th]) >>
  eq_tac
  >- metis_tac[fagt_3_49_c3_aux_2, fagt_3_49_c3_aux_3]
  >- (rpt strip_tac
      >- (disj1_tac >>
          qexists_tac `<| fV := restrict {1n;2n} (\v. if v = 1n then m.fV 1 else w);
                         fE := restrict {1n} (\x. e) |>` >>
          conj_tac
          >- metis_tac[fagt_3_49_c3_aux_4]
          >- metis_tac[fagt_3_49_c3_aux_6])
      >- (disj2_tac >>
          qexists_tac `<| fV := restrict {1n;2n} (\v. if v = 1n then m.fV 1 else w);
                         fE := restrict {1n} (\x. e) |>` >>
          conj_tac
          >- metis_tac[fagt_3_49_c3_aux_5]
          >- metis_tac[fagt_3_49_c3_aux_6, fagt_3_49_c3_aux_7]))
QED
