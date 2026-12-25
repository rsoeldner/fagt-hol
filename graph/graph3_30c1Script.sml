Theory graph3_30c1

Ancestors graph3_29 hlr6_2c2 graph3_27u1 graph3_6c1 graph3_6u1 graph3_2 graph2_2 graph2_1 pred_set

(* aux for 3.30-c1: G'_0 = S plus a turn t' = 6, a resource r' = 7 and edges t' -> p_1 = 0 (10), t' -> r' (11) *)
Definition e330_G0'_def:
  e330_G0' = <|
    V := {0n; 1n; 2n; 3n; 6n; 7n} ;
    E := {0n; 1n; 2n; 3n; 4n; 5n; 10n; 11n} ;
    s := \e. if e = 10 \/ e = 11 then 6 else sf_S.s e ;
    t := \e. if e = 10 then 0 else if e = 11 then 7 else sf_S.t e |>
End

(* aux for 3.30-c1: the typing of G'_0 *)
Definition e330_tG0'_def:
  e330_tG0' = <|
    fV := \v. if v = 6 then 1n else if v = 7 then 2 else sf_tS.fV v ;
    fE := \e. if e = 10 then 6n else if e = 11 then 7 else sf_tS.fE e |>
    : (num,num,num,num) gmor
End

(* aux for 3.30-c1: the inclusion k_0 : S -> G'_0 *)
Definition e330_k0_def:
  e330_k0 = <| fV := restrict sf_S.V (\v : num. v); fE := restrict sf_S.E (\e : num. e) |>
    : (num,num,num,num) gmor
End

val e330_ds = [e330_G0'_def, e330_tG0'_def, e330_k0_def, sf_S_def, sf_tS_def,
  restrict_def, fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
  ME_TG_def];

(* aux for 3.30-c1: k_0 is a typed injective morphism *)
Theorem e330_k0_typed:
  wf_graph sf_S /\ wf_graph e330_G0' /\ is_typed_graph ME_TG e330_G0' e330_tG0' /\
  is_typed_gmor ME_TG sf_S sf_tS e330_G0' e330_tG0' e330_k0 /\
  gmor_inj sf_S e330_G0' e330_k0
Proof
  `wf_graph sf_S` by (simp[fagt_2_1_def, sf_S_def] >> rw[]) >>
  `wf_graph e330_G0'` by
    (simp[fagt_2_1_def, e330_G0'_def, sf_S_def] >> rw[]) >>
  `is_gmor sf_S e330_G0' e330_k0` by
    (simp[fagt_2_4_def, e330_G0'_def, sf_S_def, e330_k0_def, restrict_def] >> rw[]) >>
  `is_typed_graph ME_TG e330_G0' e330_tG0'` by
    (PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def, ME_TG_def, e330_G0'_def,
       e330_tG0'_def, sf_S_def, sf_tS_def] >>
     SIMP_TAC (srw_ss()) [IN_INSERT, NOT_IN_EMPTY] >> rpt strip_tac >> rw[]) >>
  asm_rewrite_tac[fagt_2_6_mor_def, fagt_2_4_inj_def] >> rpt conj_tac
  >- ACCEPT_TAC fagt_3_6_u1_aux_S_typed
  >> simp[sf_S_def, e330_k0_def, restrict_def, e330_tG0'_def] >> rw[]
QED

(* aux for 3.30-c1: S, G'_0 and k_0 elementwise *)
Theorem e330_facts:
  (!x. x IN sf_S.V <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3) /\
  (!x. x IN sf_S.E <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5) /\
  (!x. x IN e330_G0'.V <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 6 \/ x = 7) /\
  (!x. x IN e330_G0'.E <=>
       x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/ x = 10 \/ x = 11) /\
  (!x. x IN sf_S.V ==> e330_k0.fV x = x) /\ (!x. x IN sf_S.E ==> e330_k0.fE x = x) /\
  e330_G0'.s 10 = 6 /\ e330_G0'.t 10 = 0 /\ e330_G0'.s 11 = 6 /\ e330_G0'.t 11 = 7
Proof
  simp[sf_S_def, e330_G0'_def, e330_k0_def, restrict_def]
QED

(* aux for 3.30-c1: the boundary of k_0 is {p_1} and its context is {p_1, t', r'; t' -> p_1, t' -> r'} *)
Theorem e330_bd:
  (gbd2 sf_S e330_G0' e330_k0).V = {0} /\ (gbd2 sf_S e330_G0' e330_k0).E = {} /\
  (gctx2 sf_S e330_G0' e330_k0).V = {0; 6; 7} /\
  (gctx2 sf_S e330_G0' e330_k0).E = {10; 11}
Proof
  `!e. (!y. y IN sf_S.E ==> e330_k0.fE y <> e) <=> e NOTIN sf_S.E` by
    metis_tac[e330_facts] >>
  `!e. e IN e330_G0'.E /\ (!y. y IN sf_S.E ==> e330_k0.fE y <> e) <=> e = 10 \/ e = 11` by
    (asm_rewrite_tac[] >> PURE_REWRITE_TAC[cj 2 e330_facts, cj 4 e330_facts] >>
     gen_tac >> EQ_TAC >> rw[] >> simp[]) >>
  `gbd2E sf_S e330_k0 = {}` by
    (simp[gbd2E_def, EXTENSION] >> metis_tac[cj 6 e330_facts]) >>
  strip_assume_tac e330_facts >>
  `(gbd2 sf_S e330_G0' e330_k0).V = {0}` by
    (simp[gbd2_def, EXTENSION, NOT_IN_EMPTY] >> gen_tac >>
     reverse (Cases_on `x IN sf_S.V`)
     >- (asm_rewrite_tac[] >> qpat_x_assum `x NOTIN _` mp_tac >>
         PURE_REWRITE_TAC[cj 1 e330_facts] >> rw[]) >>
     asm_rewrite_tac[] >>
     `e330_k0.fV x = x` by metis_tac[] >>
     `!y. y IN sf_S.V ==> e330_k0.fV y = y` by metis_tac[] >>
     `(?y. y IN sf_S.V /\ y <> x /\ x = e330_k0.fV y) <=> F` by metis_tac[] >>
     asm_rewrite_tac[] >>
     `!e. e IN e330_G0'.E /\ (!y. y IN sf_S.E ==> e330_k0.fE y <> e) /\
          (e330_G0'.s e = x \/ e330_G0'.t e = x) <=>
          (e = 10 \/ e = 11) /\ (e330_G0'.s e = x \/ e330_G0'.t e = x)` by metis_tac[] >>
     asm_rewrite_tac[NOT_IN_EMPTY] >>
     simp[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM] >>
     qpat_x_assum `x IN sf_S.V` mp_tac >> asm_rewrite_tac[] >> rw[] >> simp[]) >>
  `(gbd2 sf_S e330_G0' e330_k0).E = {}` by simp[gbd2_def] >>
  `!x. (!a. a IN sf_S.V ==> e330_k0.fV a <> x) <=> x NOTIN sf_S.V` by metis_tac[] >>
  `!x. (!a. a IN sf_S.E ==> e330_k0.fE a <> x) <=> x NOTIN sf_S.E` by metis_tac[] >>
  `!x. (?a. a IN {0} /\ e330_k0.fV a = x) <=> x = 0` by
    (`e330_k0.fV 0 = 0` by metis_tac[] >> simp[IN_SING]) >>
  `!x. (?a. a IN {} /\ e330_k0.fE a = x) <=> F` by simp[NOT_IN_EMPTY] >>
  PURE_REWRITE_TAC[gctx2_def] >> simp_tac (srw_ss()) [EXTENSION] >>
  asm_rewrite_tac[] >>
  PURE_REWRITE_TAC[cj 1 e330_facts, cj 2 e330_facts, cj 3 e330_facts, cj 4 e330_facts] >>
  rpt (pop_assum kall_tac) >> rpt conj_tac >> simp_tac (srw_ss()) [] >>
  gen_tac >> EQ_TAC >> strip_tac >> gvs[]
QED
