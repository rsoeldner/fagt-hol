Theory graph3_4d

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 graph3_4b relation

(* Claim 3.49-c4 p69 l25 | deps: Def 3.45, Def 3.47 | proof: own *)
Theorem fagt_3_49_c4:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ is_gmor g349_D1 G m ==>
    ((fagt_3_47_nac g349_D1 G m g349_Xto g349_xto /\
      fagt_3_47_nac g349_D1 G m g349_Xfrom g349_xfrom) <=>
     ~(?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
           ((G.s e = m.fV 1 /\ G.t e = w) \/
            (G.s e = w /\ G.t e = m.fV 1))))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  strip_assume_tac fagt_3_49_c3_aux_1 >>
  `fagt_3_47_nac g349_D1 G m g349_Xto g349_xto <=>
     ~fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto` by
    (rw[fagt_3_47_nac_def, fagt_3_48_u1_def] >> metis_tac[]) >>
  `fagt_3_47_nac g349_D1 G m g349_Xfrom g349_xfrom <=>
     ~fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom` by
    (rw[fagt_3_47_nac_def, fagt_3_48_u1_def] >> metis_tac[]) >>
  `(fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto \/
    fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom) <=>
     ?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
           ((G.s e = m.fV 1 /\ G.t e = w) \/
            (G.s e = w /\ G.t e = m.fV 1))` by
    (qspecl_then [`G`,`m`] mp_tac fagt_3_49_c3 >>
     impl_tac >- metis_tac[] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

(* aux for 3.49-c7 *)
Definition g3497_P_def:
  g3497_P k = <| V := {i:num | i <= k};
                  E := {e:num | 1 <= e /\ e <= k};
                  s := (\e:num. e - 1);
                  t := (\e:num. e) |>
End

Definition g3497_x_def:
  g3497_x k = <| fV := (\v:num. if v = 1n then 0n else if v = 2n then k else ARB);
                  fE := restrict {} (\e:num. e) |>
End

Definition g3497_path_def:
  g3497_path (G : (num,num) graph) u v <=>
    ?k f ef. 1 <= k /\ f 0 = u /\ f k = v /\
      (!i. i <= k ==> f i IN G.V) /\
      (!i j. i <= k /\ j <= k /\ f i = f j ==> i = j) /\
      (!i. i < k ==> ef i IN G.E /\ G.s (ef i) = f i /\
                      G.t (ef i) = f (i + 1)) /\
      (!i j. i < k /\ j < k /\ ef i = ef j ==> i = j)
End

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_0:
  !k:num. 1 <= k ==> wf_graph (g3497_P k)
Proof
  rpt strip_tac >> rw[fagt_2_1_def, g3497_P_def] >> fs[]
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_1:
  !k:num. 1 <= k ==> is_gmor g349_D2 (g3497_P k) (g3497_x k)
Proof
  rpt strip_tac >>
  rw[fagt_2_4_def, g3497_P_def, g3497_x_def, g349_D2_def, restrict_def,
     pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
     pred_setTheory.NOT_IN_EMPTY] >> fs[]
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_2:
  !(G : (num,num) graph) k p u v.
    1 <= k /\ gmor_inj (g3497_P k) G p /\
    p.fV 0 = u /\ p.fV k = v ==>
    g3497_path G u v
Proof
  rpt strip_tac >>
  qpat_x_assum `gmor_inj (g3497_P k) G p`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_inj_def, fagt_2_4_def]) >>
  PURE_REWRITE_TAC[g3497_path_def] >>
  qexistsl_tac [`k`, `p.fV`, `\i. p.fE (i + 1)`] >>
  rpt conj_tac
  >- fs[]
  >- fs[]
  >- fs[]
  >- (rpt strip_tac >>
      `i IN (g3497_P k).V` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `i IN (g3497_P k).V` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      `j IN (g3497_P k).V` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `i + 1 IN (g3497_P k).E` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      `p.fE (i + 1) IN G.E` by metis_tac[] >>
      `p.fV ((g3497_P k).s (i + 1)) = G.s (p.fE (i + 1))` by metis_tac[] >>
      `p.fV ((g3497_P k).t (i + 1)) = G.t (p.fE (i + 1))` by metis_tac[] >>
      `(g3497_P k).s (i + 1) = i /\ (g3497_P k).t (i + 1) = i + 1` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `i + 1 IN (g3497_P k).E` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      `j + 1 IN (g3497_P k).E` by
        (SIMP_TAC (srw_ss()) [g3497_P_def] >> DECIDE_TAC) >>
      `i + 1 = j + 1` by metis_tac[] >>
      DECIDE_TAC)
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_3:
  !(G : (num,num) graph) u v.
    wf_graph G /\ g3497_path G u v ==>
    ?k p. 1 <= k /\ gmor_inj (g3497_P k) G p /\
          p.fV 0 = u /\ p.fV k = v
Proof
  rpt strip_tac >>
  qpat_x_assum `g3497_path G u v`
    (strip_assume_tac o REWRITE_RULE[g3497_path_def]) >>
  qexistsl_tac [`k`, `<| fV := restrict (g3497_P k).V f;
                       fE := restrict (g3497_P k).E (\e. ef (e - 1)) |> `] >>
  conj_tac
  >- fs[]
  >- (conj_tac
      >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
          SIMP_TAC (srw_ss()) [restrict_def, g3497_P_def] >>
          rpt conj_tac
          >- (rpt strip_tac >> metis_tac[])
          >- (rpt strip_tac >>
              `e - 1 < k` by DECIDE_TAC >>
              metis_tac[])
          >- (rpt strip_tac >> ASM_SIMP_TAC (srw_ss()) [])
          >- (rpt strip_tac >>
              `e - 1 < k` by DECIDE_TAC >>
              `e <= 1 + k` by DECIDE_TAC >>
              `ef (e - 1) ∈ G.E /\ G.s (ef (e - 1)) = f (e - 1) /\
               G.t (ef (e - 1)) = f (e - 1 + 1)` by metis_tac[] >>
              qpat_x_assum `e <= 1 + k` (fn th =>
                ASM_SIMP_TAC (srw_ss()) [th]))
          >- (rpt strip_tac >>
              `e - 1 < k` by DECIDE_TAC >>
              `ef (e - 1) ∈ G.E /\ G.s (ef (e - 1)) = f (e - 1) /\
               G.t (ef (e - 1)) = f (e - 1 + 1)` by metis_tac[] >>
              `e - 1 + 1 = e` by DECIDE_TAC >>
              metis_tac[])
          >- (rpt strip_tac >>
              qpat_assum `v1 <= k` (fn th1 =>
                qpat_assum `v2 <= k` (fn th2 =>
                  qpat_assum `(if v1 <= k then f v1 else ARB) =
                              (if v2 <= k then f v2 else ARB)`
                    (fn th =>
                      assume_tac (SIMP_RULE (srw_ss()) [th1, th2] th)))) >>
              metis_tac[])
          >- (rpt strip_tac >>
              qpat_assum `1 <= e1` (fn h1 =>
                qpat_assum `e1 <= k` (fn h2 =>
                  qpat_assum `1 <= e2` (fn h3 =>
                    qpat_assum `e2 <= k` (fn h4 =>
                      qpat_assum
                        `(if 1 <= e1 /\ e1 <= k then ef (e1 - 1) else ARB) =
                         (if 1 <= e2 /\ e2 <= k then ef (e2 - 1) else ARB)`
                        (fn th =>
                          assume_tac
                            (SIMP_RULE (srw_ss()) [h1, h2, h3, h4] th)))))) >>
              `e1 - 1 < k /\ e2 - 1 < k` by DECIDE_TAC >>
              `e1 - 1 = e2 - 1` by metis_tac[] >>
              DECIDE_TAC))
      >- (conj_tac
          >- (rw[restrict_def, g3497_P_def] >> metis_tac[])
          >- (rw[restrict_def, g3497_P_def] >> metis_tac[])))
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_4:
  !(p : (num,num,num,num) gmor) (m : (num,num,num,num) gmor) k.
    gmor_comp g349_D2 p (g3497_x k) = m ==>
    p.fV 0 = m.fV 1 /\ p.fV k = m.fV 2
Proof
  rpt strip_tac >>
  qpat_x_assum `gmor_comp g349_D2 p (g3497_x k) = m` (fn th =>
    mp_tac (AP_TERM ``\r:(num,num,num,num) gmor. (r.fV 1n, r.fV 2n)`` th)) >>
  REWRITE_TAC[gmor_comp_def, g349_D2_def, g3497_x_def, restrict_def,
              pred_setTheory.IN_INSERT, pred_setTheory.IN_SING] >>
  SIMP_TAC (srw_ss()) [] >>
  strip_tac >> fs[]
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_5:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) k p.
    is_gmor g349_D2 G m /\ gmor_inj (g3497_P k) G p /\ 1 <= k /\
    p.fV 0 = m.fV 1 /\ p.fV k = m.fV 2 ==>
    gmor_comp g349_D2 p (g3497_x k) = m
Proof
  rpt strip_tac >>
  qpat_x_assum `is_gmor g349_D2 G m`
    (strip_assume_tac o REWRITE_RULE[fagt_2_4_def]) >>
  REWRITE_TAC[gmor_comp_def, gmor_component_equality] >>
  conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  ASM_SIMP_TAC (srw_ss()) [restrict_def, g349_D2_def, g3497_x_def,
    pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
    pred_setTheory.NOT_IN_EMPTY] >>
  fs[g349_D2_def, pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
     pred_setTheory.NOT_IN_EMPTY] >>
  Cases_on `n = 1n`
  >- (qpat_x_assum `n = 1n` SUBST_ALL_TAC >>
      ASM_SIMP_TAC (srw_ss()) [])
  >- (Cases_on `n = 2n`
      >- (qpat_x_assum `n = 2n` SUBST_ALL_TAC >>
          ASM_SIMP_TAC (srw_ss()) [])
      >- (`n <> 1n /\ n <> 2n` by metis_tac[] >>
          `m.fV n = ARB` by metis_tac[] >>
          ASM_SIMP_TAC (srw_ss()) []))
QED

(* aux for 3.49-c7 *)
Theorem fagt_3_49_c7_aux_6:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor) k.
    wf_graph G /\ gmor_inj g349_D2 G m /\ 1 <= k ==>
    (fagt_3_47_nac g349_D2 G m (g3497_P k) (g3497_x k) <=>
     ~(?p. gmor_inj (g3497_P k) G p /\
           gmor_comp g349_D2 p (g3497_x k) = m))
Proof
  rpt strip_tac >>
  `is_gmor g349_D2 G m` by metis_tac[fagt_2_4_inj_def] >>
  `wf_graph g349_D2` by metis_tac[fagt_3_49_c5_aux_1] >>
  `wf_graph (g3497_P k) /\
   is_gmor g349_D2 (g3497_P k) (g3497_x k)` by
    metis_tac[fagt_3_49_c7_aux_0, fagt_3_49_c7_aux_1] >>
  rw[fagt_3_47_nac_def] >> metis_tac[]
QED

(* Claim 3.49-c7 p69 l37 | deps: Def 3.45, Def 3.47 | proof: book *)
Theorem fagt_3_49_c7:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ gmor_inj g349_D2 G m ==>
    ((!k. 1 <= k ==> fagt_3_47_nac g349_D2 G m (g3497_P k) (g3497_x k)) <=>
     ~g3497_path G (m.fV 1) (m.fV 2))
Proof
  rpt strip_tac >>
  `is_gmor g349_D2 G m` by metis_tac[fagt_2_4_inj_def] >>
  `!k. 1 <= k ==> (fagt_3_47_nac g349_D2 G m (g3497_P k) (g3497_x k) <=>
     ~(?p. gmor_inj (g3497_P k) G p /\
           gmor_comp g349_D2 p (g3497_x k) = m))` by
    metis_tac[fagt_3_49_c7_aux_6] >>
  `(!k. 1 <= k ==> fagt_3_47_nac g349_D2 G m (g3497_P k) (g3497_x k)) <=>
     ~(?k p. 1 <= k /\ gmor_inj (g3497_P k) G p /\
            gmor_comp g349_D2 p (g3497_x k) = m)` by
    metis_tac[] >>
  `(?k p. 1 <= k /\ gmor_inj (g3497_P k) G p /\
          gmor_comp g349_D2 p (g3497_x k) = m) <=>
     g3497_path G (m.fV 1) (m.fV 2)` by
    (eq_tac
     >- (rpt strip_tac >>
         `p.fV 0 = m.fV 1 /\ p.fV k = m.fV 2` by
           metis_tac[fagt_3_49_c7_aux_4] >>
         metis_tac[fagt_3_49_c7_aux_2])
     >- (strip_tac >>
         `?k p. 1 <= k /\ gmor_inj (g3497_P k) G p /\
                 p.fV 0 = m.fV 1 /\ p.fV k = m.fV 2` by
           metis_tac[fagt_3_49_c7_aux_3] >>
         qexistsl_tac [`k`, `p`] >>
         conj_tac >- fs[] >>
         conj_tac >- fs[] >>
         metis_tac[fagt_3_49_c7_aux_5])) >>
  metis_tac[]
QED
