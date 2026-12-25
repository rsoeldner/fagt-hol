Theory graph3_30c1

Ancestors graph3_29 graph3_1 hlr6_14 hlr6_1 hlr6_12 hlr6_9 hlr5_2 hlr5_1 graph2_3b graph2_2b graph3_6c7 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_20 catA_1 graph3_34d graph3_34a graph3_33t agraph11_17 agraph11_11 hlr6_2c2 graph3_27u1 graph3_6c1 graph3_6u1 graph3_2 graph2_2 graph2_1 pred_set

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

(* aux for 3.30-c1: the initial pushout of 3.29 over a typed morphism, with its boundary and context named *)
Theorem e330_ipo:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('vt,'et) graph) (A0 : ('v,'e) graph) A1 A'0 A'1 f.
    wf_graph TG /\ (A0,A1) IN (GraphsTG TG).obj /\ (A'0,A'1) IN (GraphsTG TG).obj /\
    f IN (GraphsTG TG).hom (A0,A1) (A'0,A'1) ==>
    is_initial_pushout (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) (A0,A1) (A'0,A'1)
      ((A0,A1),(f,(A'0,A'1)))
      (gbd2 A0 A'0 f, gmor_comp (gbd2 A0 A'0 f) A1 (gmor_id (gbd2 A0 A'0 f)))
      (gctx2 A0 A'0 f, gmor_comp (gctx2 A0 A'0 f) A'1 (gmor_id (gctx2 A0 A'0 f)))
      ((gbd2 A0 A'0 f, gmor_comp (gbd2 A0 A'0 f) A1 (gmor_id (gbd2 A0 A'0 f))),
       (gmor_id (gbd2 A0 A'0 f),(A0,A1)))
      ((gbd2 A0 A'0 f, gmor_comp (gbd2 A0 A'0 f) A1 (gmor_id (gbd2 A0 A'0 f))),
       (gbu2 A0 A'0 f,
        (gctx2 A0 A'0 f, gmor_comp (gctx2 A0 A'0 f) A'1 (gmor_id (gctx2 A0 A'0 f)))))
      ((gctx2 A0 A'0 f, gmor_comp (gctx2 A0 A'0 f) A'1 (gmor_id (gctx2 A0 A'0 f))),
       (gmor_id (gctx2 A0 A'0 f),(A'0,A'1)))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `wf_graph A0 /\ is_typed_graph TG A0 A1 /\ wf_graph A'0 /\ is_typed_graph TG A'0 A'1 /\
   is_typed_gmor TG A0 A1 A'0 A'1 f` by
    (ntac 3 (pop_assum mp_tac) >> simp[GraphsTG_def]) >>
  `is_gmor A0 A'0 f` by fs[fagt_2_6_mor_def] >>
  qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_6_2_c2_aux_1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `B = gbd2 A0 A'0 f` >> qabbrev_tac `Cc = gctx2 A0 A'0 f` >>
  qabbrev_tac `u = gbu2 A0 A'0 f` >>
  `is_gmor B A0 (gmor_id B) /\ is_gmor Cc A'0 (gmor_id Cc)` by
    (qpat_x_assum `gmor_inj B _ _` mp_tac >> qpat_x_assum `gmor_inj Cc _ _` mp_tac >>
     rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`TG`,`B`,`A0`,`A1`,`gmor_id B`] mp_tac fagt_3_34_aux_15 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`TG`,`Cc`,`A'0`,`A'1`,`gmor_id Cc`] mp_tac fagt_3_34_aux_15 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `tB = gmor_comp B A1 (gmor_id B)` >>
  qabbrev_tac `tC = gmor_comp Cc A'1 (gmor_id Cc)` >>
  `is_typed_graph TG B tB /\ is_typed_graph TG Cc tC` by
    (qpat_x_assum `is_typed_gmor TG B _ _ _ _` mp_tac >>
     qpat_x_assum `is_typed_gmor TG Cc _ _ _ _` mp_tac >>
     rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
  qspecl_then [`A0`,`A'0`,`f`] strip_assume_tac fagt_6_2_c2_aux_3 >>
  qspec_then `B` strip_assume_tac fagt_3_34_aux_4 >>
  qspec_then `Cc` strip_assume_tac fagt_3_34_aux_4 >>
  `(!a. a IN A0.V ==> A'1.fV (f.fV a) = A1.fV a) /\
   (!a. a IN A0.E ==> A'1.fE (f.fE a) = A1.fE a)` by
    (qpat_x_assum `is_typed_gmor TG A0 A1 A'0 A'1 f` mp_tac >>
     rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> res_tac) >>
  `(!a. a IN B.V ==> a IN A0.V /\ u.fV a IN Cc.V /\ u.fV a = f.fV a) /\
   (!e. e IN B.E ==> e IN A0.E /\ u.fE e IN Cc.E /\ u.fE e = f.fE e)` by
    (qpat_x_assum `is_gmor B A0 _` mp_tac >> qpat_x_assum `is_gmor B Cc u` mp_tac >>
     rewrite_tac[fagt_2_4_def] >> metis_tac[]) >>
  `is_typed_gmor TG B tB Cc tC u` by
    (asm_rewrite_tac[fagt_2_6_mor_def] >> metis_tac[]) >>
  `(!(X : ('v,'e) graph # ('v,'vt,'e,'et) gmor) Y h.
      h IN (GraphsTG TG).hom X Y <=> is_typed_gmor TG (FST X) (SND X) (FST Y) (SND Y) h) /\
   (!(X : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
      (Y : ('v,'e) graph # ('v,'vt,'e,'et) gmor)
      (Z : ('v,'e) graph # ('v,'vt,'e,'et) gmor) g h.
      (GraphsTG TG).comp X Y Z g h = gmor_comp (FST X) g h)` by
    simp[GraphsTG_def] >>
  irule fagt_11_17_aux_tag >> rpt conj_tac
  >- (rpt gen_tac >> PairCases_on `D` >> PairCases_on `E` >>
      simp_tac (srw_ss()) [tag_mono_def] >> strip_tac >>
      `wf_graph D0 /\ is_typed_graph TG D0 D1` by
        (qpat_x_assum `mono _ (D0,D1) _ m` mp_tac >> rpt (pop_assum kall_tac) >>
         simp[fagt_A_12_def, GraphsTG_def]) >>
      `is_typed_gmor TG D0 D1 A0 A1 m /\ gmor_inj D0 A0 m` by metis_tac[fagt_2_15_aux_19] >>
      `is_pushout Graphs (D0,A0,E0,A'0) (m,v) (n,f)` by
        (qspecl_then [`TG`,`(D0,D1)`,`(A0,A1)`,`(E0,E1)`,`(A'0,A'1)`,`m`,`v`,`n`,`f`]
           mp_tac fagt_3_33_aux_18 >> asm_rewrite_tac[] >> simp[]) >>
      `wf_graph E0 /\ is_typed_graph TG E0 E1 /\ is_typed_gmor TG D0 D1 E0 E1 v /\
       is_typed_gmor TG E0 E1 A'0 A'1 n` by
        (qpat_x_assum `is_pushout (GraphsTG TG) _ _ _` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[fagt_2_16_def, GraphsTG_def]) >>
      qspecl_then [`A0`,`A'0`,`f`,`D0`,`E0`,`m`,`v`,`n`] mp_tac fagt_6_2_c2_aux_5 >>
      impl_tac >- asm_rewrite_tac[] >>
      map_every (fn q => qpat_assum q (fn th =>
        rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]))
        [`Abbrev (B = _)`,`Abbrev (Cc = _)`,`Abbrev (u = _)`] >>
      strip_tac >>
      `is_gmor B D0 bs /\ is_gmor Cc E0 cs` by
        (qpat_x_assum `gmor_inj B D0 bs` mp_tac >> qpat_x_assum `gmor_inj Cc E0 cs` mp_tac >>
         rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
      drule fagt_3_34_aux_16 >>
      qpat_x_assum `gmor_comp B m bs = _` (fn th => assume_tac th >> mp_tac th) >>
      disch_then (strip_assume_tac o MATCH_MP fagt_3_34_aux_16) >> strip_tac >>
      `(!a. a IN D0.V ==> A1.fV (m.fV a) = D1.fV a) /\
       (!a. a IN D0.E ==> A1.fE (m.fE a) = D1.fE a) /\
       (!a. a IN E0.V ==> A'1.fV (n.fV a) = E1.fV a) /\
       (!a. a IN E0.E ==> A'1.fE (n.fE a) = E1.fE a)` by
        (qpat_x_assum `is_typed_gmor TG D0 D1 A0 A1 m` mp_tac >>
         qpat_x_assum `is_typed_gmor TG E0 E1 A'0 A'1 n` mp_tac >>
         rewrite_tac[fagt_2_6_mor_def] >> rpt strip_tac >> res_tac) >>
      `(!a. a IN B.V ==> bs.fV a IN D0.V) /\ (!a. a IN B.E ==> bs.fE a IN D0.E) /\
       (!a. a IN Cc.V ==> cs.fV a IN E0.V) /\ (!a. a IN Cc.E ==> cs.fE a IN E0.E)` by
        (qpat_x_assum `is_gmor B D0 bs` mp_tac >> qpat_x_assum `is_gmor Cc E0 cs` mp_tac >>
         rewrite_tac[fagt_2_4_def] >> rpt strip_tac >> res_tac) >>
      `is_typed_gmor TG B tB D0 D1 bs /\ is_typed_gmor TG Cc tC E0 E1 cs` by
        (asm_rewrite_tac[fagt_2_6_mor_def] >> metis_tac[]) >>
      qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[] >> rpt conj_tac
      >- metis_tac[fagt_2_15_aux_19]
      >- metis_tac[fagt_2_15_aux_19]
      >- (irule fagt_3_33_aux_22 >> asm_rewrite_tac[])
      >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
          fs[fagt_2_6_mor_def])
      >- (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
          fs[fagt_2_6_mor_def]))
  >- (simp_tac (srw_ss()) [tag_mono_def] >> metis_tac[fagt_2_15_aux_19])
  >- (irule fagt_3_33_aux_22 >> asm_rewrite_tac[] >>
      simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
      qspecl_then [`A0`,`A'0`,`f`] mp_tac fagt_6_2_c2_aux_4 >>
      simp_tac bool_ss [Abbr `B`, Abbr `Cc`, Abbr `u`] >> asm_rewrite_tac[])
QED

(* aux for 3.30-c1: an inclusion followed by an inclusion is the inclusion *)
Theorem e330_comp_id:
  !(X : ('v,'e) graph) Y.
    X.V SUBSET Y.V /\ X.E SUBSET Y.E ==> gmor_comp X (gmor_id Y) (gmor_id X) = gmor_id X
Proof
  rw[gmor_comp_def, gmor_id_def, restrict_def, FUN_EQ_THM, SUBSET_DEF] >>
  rw[] >> metis_tac[]
QED

(* aux for 3.30-c1: subgraphs compose *)
Theorem e330_sub_trans:
  !(X : ('v,'e) graph) Y Z. subgraph X Y /\ subgraph Y Z ==> subgraph X Z
Proof
  rw[subgraph_def, SUBSET_DEF]
QED

(* aux for 3.30-c1: a typed DPO step is a direct transformation of the tagged category over its monomorphisms *)
Theorem e330_step:
  !(TG : (num,num) graph) (L : (num,num) graph) tL Kc tK R tR l r G tG m D tD k f H tH n g.
    wf_graph TG /\ tdpo_step TG L tL Kc tK R tR l r G tG m D tD k f H tH n g ==>
    is_direct_trans (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      ((L,tL),(Kc,tK),(R,tR),((Kc,tK),(l,(L,tL))),((Kc,tK),(r,(R,tR))))
      ((G,tG),(D,tD),(H,tH))
      (((L,tL),(m,(G,tG))),((Kc,tK),(k,(D,tD))),((R,tR),(n,(H,tH))),
       ((D,tD),(f,(G,tG))),((D,tD),(g,(H,tH))))
Proof
  rpt gen_tac >> strip_tac >>
  `!(G1 : (num,num) graph) G2 type1 type2 f.
     wf_graph G1 /\ is_typed_graph TG G1 type1 /\ wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
     (mono (GraphsTG TG) (G1,type1) (G2,type2) f <=>
      is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f)` by
    metis_tac[MATCH_MP fagt_3_20_aux_6 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)] >>
  qpat_x_assum `tdpo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[tdpo_step_def, is_tprod_def] >> strip_tac >>
  `mono (GraphsTG TG) (Kc,tK) (L,tL) l /\ mono (GraphsTG TG) (Kc,tK) (R,tR) r` by
    metis_tac[] >>
  simp_tac (srw_ss()) [fagt_5_2_def, fagt_5_1_def, fagt_11_11_aux_6, fagt_11_11_aux_1,
    tag_mono_def] >> asm_rewrite_tac[] >>
  fs[fagt_2_16_def, GraphsTG_def]
QED

(* aux for 3.30-c1: one step whose span consists of inclusions is a derived span of inclusions *)
Theorem e330_base:
  !(TG : ('v,'e) graph) p (G : ('v,'e) graph) tG D tD H tH m k n.
    is_direct_trans (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) p ((G,tG),(D,tD),(H,tH))
      (m,k,n,((D,tD),(gmor_id D,(G,tG))),((D,tD),(gmor_id D,(H,tH)))) ==>
    derived_span (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      [(p,((G,tG),(D,tD),(H,tH)),(m,k,n,((D,tD),(gmor_id D,(G,tG))),((D,tD),(gmor_id D,(H,tH)))))]
      (G,tG) (D,tD) (H,tH) ((D,tD),(gmor_id D,(G,tG))) ((D,tD),(gmor_id D,(H,tH))) /\
    subgraph D G /\ subgraph D H
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (irule (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >> first_assum ACCEPT_TAC) >>
  PairCases_on `p` >>
  fs[fagt_5_2_def, fagt_11_11_aux_1, GraphsTG_def, fagt_2_6_mor_def] >>
  metis_tac[fagt_2_24_c1_gmor_incl_subgraph, graph_incl_def]
QED

(* aux for 3.30-c1: a subgraph of a typed subgraph, typed by restriction *)
Theorem e330_sub_typed:
  !(TG : (num,num) graph) (X : (num,num) graph) Y tY Z tZ.
    subgraph X Y /\ subgraph Y Z /\ is_typed_gmor TG Y tY Z tZ (gmor_id Y) ==>
    is_typed_gmor TG X (gmor_comp X tZ (gmor_id X)) Y tY (gmor_id X)
Proof
  rw[fagt_2_6_mor_def, fagt_2_6_def, subgraph_def, SUBSET_DEF, gmor_comp_def,
     gmor_id_def, restrict_def, fagt_2_4_def, fagt_2_1_def] >> rw[] >> metis_tac[]
QED

(* aux for 3.30-c1: the derived span of inclusions extended by one step of inclusions, via the intersection *)
Theorem e330_snoc:
  !(TG : (num,num) graph) ts G0 tG0 (D' : (num,num) graph) tD' Gn tGn p Dn tDn Gn1 tGn1 m k n.
    derived_span (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) ts (G0,tG0) (D',tD') (Gn,tGn)
      ((D',tD'),(gmor_id D',(G0,tG0))) ((D',tD'),(gmor_id D',(Gn,tGn))) /\
    subgraph D' G0 /\ subgraph D' Gn /\
    is_direct_trans (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG)) p
      ((Gn,tGn),(Dn,tDn),(Gn1,tGn1))
      (m,k,n,((Dn,tDn),(gmor_id Dn,(Gn,tGn))),((Dn,tDn),(gmor_id Dn,(Gn1,tGn1)))) ==>
    derived_span (tag_cat (GraphsTG TG)) (tag_mono (GraphsTG TG))
      (SNOC (p,((Gn,tGn),(Dn,tDn),(Gn1,tGn1)),
             (m,k,n,((Dn,tDn),(gmor_id Dn,(Gn,tGn))),((Dn,tDn),(gmor_id Dn,(Gn1,tGn1))))) ts)
      (G0,tG0)
      (graph_inter Dn D', gmor_comp (graph_inter Dn D') tGn (gmor_id (graph_inter Dn D')))
      (Gn1,tGn1)
      ((graph_inter Dn D', gmor_comp (graph_inter Dn D') tGn (gmor_id (graph_inter Dn D'))),
       (gmor_id (graph_inter Dn D'),(G0,tG0)))
      ((graph_inter Dn D', gmor_comp (graph_inter Dn D') tGn (gmor_id (graph_inter Dn D'))),
       (gmor_id (graph_inter Dn D'),(Gn1,tGn1))) /\
    subgraph (graph_inter Dn D') G0 /\ subgraph (graph_inter Dn D') Gn1
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `X = graph_inter Dn D'` >>
  qabbrev_tac `tX = gmor_comp X tGn (gmor_id X)` >>
  qpat_assum `derived_span _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_6_14_aux_span_hom) >>
  impl_tac >- simp[fagt_11_11_aux_3, fagt_2_12_c3] >> strip_tac >>
  `is_typed_gmor TG D' tD' G0 tG0 (gmor_id D') /\ is_typed_gmor TG D' tD' Gn tGn (gmor_id D')` by
    fs[fagt_11_11_aux_1, GraphsTG_def] >>
  `is_typed_gmor TG Dn tDn Gn tGn (gmor_id Dn) /\ is_typed_gmor TG Dn tDn Gn1 tGn1 (gmor_id Dn)` by
    (PairCases_on `p` >> fs[fagt_5_2_def, fagt_11_11_aux_1, GraphsTG_def]) >>
  `wf_graph Dn /\ wf_graph Gn /\ wf_graph Gn1` by
    (PairCases_on `p` >> fs[fagt_5_2_def, fagt_11_11_aux_1, GraphsTG_def]) >>
  `is_gmor Dn Gn (gmor_id Dn) /\ is_gmor Dn Gn1 (gmor_id Dn)` by fs[fagt_2_6_mor_def] >>
  `subgraph Dn Gn /\ subgraph Dn Gn1` by
    metis_tac[fagt_2_24_c1_gmor_incl_subgraph, graph_incl_def] >>
  `subgraph X Dn /\ subgraph X D'` by metis_tac[fagt_2_24_c1_graph_inter_subgraph] >>
  `is_pullback Graphs (X,Dn,D',Gn) (gmor_id D', gmor_id Dn) (gmor_id X, gmor_id X)` by
    metis_tac[fagt_2_24_c1_graphs_inter, graph_incl_def] >>
  `is_typed_gmor TG X tX Dn tDn (gmor_id X) /\ is_typed_gmor TG X tX D' tD' (gmor_id X)` by
    metis_tac[e330_sub_typed] >>
  `is_pullback (GraphsTG TG) ((X,tX),(Dn,tDn),(D',tD'),(Gn,tGn))
     (gmor_id D', gmor_id Dn) (gmor_id X, gmor_id X)` by
    metis_tac[fagt_2_25_c1_aux_tgpb] >>
  `subgraph X G0 /\ subgraph X Gn1` by metis_tac[e330_sub_trans] >>
  `gmor_comp X (gmor_id D') (gmor_id X) = gmor_id X /\
   gmor_comp X (gmor_id Dn) (gmor_id X) = gmor_id X` by
    metis_tac[e330_comp_id, subgraph_def] >>
  asm_rewrite_tac[] >>
  qspecl_then [`tag_cat (GraphsTG TG)`, `tag_mono (GraphsTG TG)`, `ts`, `(G0,tG0)`,
    `(D',tD')`, `(Gn,tGn)`, `((D',tD'),(gmor_id D',(G0,tG0)))`,
    `((D',tD'),(gmor_id D',(Gn,tGn)))`, `p`, `(Dn,tDn)`, `(Gn1,tGn1)`, `m`, `k`, `n`,
    `((Dn,tDn),(gmor_id Dn,(Gn,tGn)))`, `((Dn,tDn),(gmor_id Dn,(Gn1,tGn1)))`,
    `(X,tX)`, `((X,tX),(gmor_id X,(D',tD')))`, `((X,tX),(gmor_id X,(Dn,tDn)))`]
    mp_tac (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 fagt_6_9_rules))) >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[fagt_11_11_aux_7]) >>
  simp[fagt_11_11_aux_1, GraphsTG_def]
QED

(* aux for 3.30-c1: one typed DPO step as an entry of a transformation of the tagged category *)
Definition e330_st_def:
  e330_st L tL K tK R tR l r G tG m D tD k f H tH n g =
    (((L,tL),(K,tK),(R,tR),((K,tK),(l,(L,tL))),((K,tK),(r,(R,tR)))),
     ((G,tG),(D,tD),(H,tH)),
     (((L,tL),(m,(G,tG))),((K,tK),(k,(D,tD))),((R,tR),(n,(H,tH))),
      ((D,tD),(f,(G,tG))),((D,tD),(g,(H,tH)))))
End

(* aux for 3.30-c1: the transformation t : S =>* G_5 of Ex 3.6 (Claim 3.6-c1) *)
Definition e330_ts_def:
  e330_ts = [
    e330_st sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
      sf_S sf_tS sf_m sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g;
    e330_st st1_L st1_tL st1_K st1_tK st1_R st1_tR st1_l st1_r
      sf_H sf_tH t1_m t1_D t1_tD t1_k t1_f t1_H t1_tH t1_n t1_g;
    e330_st en_L en_tL en_K en_tK en_R en_tR en_l en_r
      t1_H t1_tH e5_m e5_D e5_tD e5_k e5_f t1_H e5_tH e5_n e5_g;
    e330_st sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r
      t1_H e5_tH e6_m e6_D e6_tD e6_k e6_f e6_H e6_tH e6_n e6_g;
    e330_st ex_L ex_tL ex_K ex_tK ex_R ex_tR ex_l ex_r
      e6_H e6_tH e7_m e7_D e7_tD e7_k e7_f e7_H e7_tH e7_n e7_g]
End

(* aux for 3.30-c1: the spans of the five steps of t are inclusions *)
Theorem e330_incl:
  sf_f = gmor_id sf_D /\ sf_g = gmor_id sf_D /\ t1_f = gmor_id t1_D /\ t1_g = gmor_id t1_D /\
  e5_f = gmor_id e5_D /\ e5_g = gmor_id e5_D /\ e6_f = gmor_id e6_D /\ e6_g = gmor_id e6_D /\
  e7_f = gmor_id e7_D /\ e7_g = gmor_id e7_D
Proof
  rw[gmor_id_def, restrict_def, sf_f_def, sf_g_def, t1_f_def, t1_g_def, e5_f_def, e5_g_def,
     e6_f_def, e6_g_def, e7_f_def, e7_g_def, sf_D_def, t1_D_def, e5_D_def, e6_D_def,
     e7_D_def, FUN_EQ_THM] >> rw[]
QED

(* aux for 3.30-c1: the derived span of t, a common subgraph D of S and G_5 that keeps p_1 *)
Theorem e330_span:
  ?D tD.
    derived_span (tag_cat (GraphsTG ME_TG)) (tag_mono (GraphsTG ME_TG)) e330_ts
      (sf_S,sf_tS) (D,tD) (e7_H,e7_tH)
      ((D,tD),(gmor_id D,(sf_S,sf_tS))) ((D,tD),(gmor_id D,(e7_H,e7_tH))) /\
    subgraph D sf_S /\ subgraph D e7_H /\ 0 IN D.V
Proof
  let
    fun st th = REWRITE_RULE [e330_incl]
                  (MATCH_MP e330_step (CONJ fagt_3_6_u1_aux_TG_wf th))
    val b = MATCH_MP e330_base (st fagt_3_6_c3)
    fun sn (s, th) = MATCH_MP e330_snoc
      (LIST_CONJ [CONJUNCT1 th, CONJUNCT1 (CONJUNCT2 th), CONJUNCT2 (CONJUNCT2 th), st s])
    val fin = REWRITE_RULE [listTheory.SNOC] (foldl sn b [fagt_3_6_c4, fagt_3_6_c5, fagt_3_6_c6, fagt_3_6_c7])
    val (_, args) = strip_comb (hd (strip_conj (concl fin)))
    val (X, tX) = pairSyntax.dest_pair (el 5 args)
  in
    MAP_EVERY EXISTS_TAC [X, tX] >>
    PURE_REWRITE_TAC[e330_ts_def, e330_st_def, e330_incl] >>
    rpt conj_tac >> TRY (ACCEPT_TAC (CONJUNCT1 fin)) >>
    TRY (ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 fin))) >>
    TRY (ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 fin))) >>
    simp[graph_inter_def, sf_D_def, t1_D_def, e5_D_def, e6_D_def, e7_D_def]
  end
QED

(* aux for 3.30-c1: the boundary B, typed as a subgraph of S *)
Definition e330_B_def:
  e330_B = (gbd2 sf_S e330_G0' e330_k0,
            gmor_comp (gbd2 sf_S e330_G0' e330_k0) sf_tS (gmor_id (gbd2 sf_S e330_G0' e330_k0)))
End

(* aux for 3.30-c1: the context C, typed as a subgraph of G'_0 *)
Definition e330_C_def:
  e330_C = (gctx2 sf_S e330_G0' e330_k0,
            gmor_comp (gctx2 sf_S e330_G0' e330_k0) e330_tG0' (gmor_id (gctx2 sf_S e330_G0' e330_k0)))
End

(* aux for 3.30-c1: k_0 and the inclusions of B and C as arrows of the tagged category *)
Definition e330_tk0_def:
  e330_tk0 = ((sf_S,sf_tS),(e330_k0,(e330_G0',e330_tG0')))
End

(* aux for 3.30-c1: an inclusion is injective *)
Theorem e330_id_inj:
  !(X : ('v,'e) graph) Y. subgraph X Y ==> gmor_inj X Y (gmor_id X)
Proof
  rw[fagt_2_4_inj_def, subgraph_def, SUBSET_DEF, gmor_id_def, restrict_def,
     fagt_2_4_def, fagt_2_1_def] >> rw[] >> metis_tac[]
QED

(* Claim 3.30-c1 p58 l1 | deps: Thm 3.28, Thm 3.29, Constr 3.27-u1, Ex 3.6, Def 3.9, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_30_c1:
  (FST e330_B).V = {0} /\ (FST e330_B).E = {} /\
  (FST e330_C).V = {0; 6; 7} /\ (FST e330_C).E = {10; 11} /\
  tg_boundary_context ME_TG (sf_S,sf_tS) (e330_G0',e330_tG0') e330_tk0 e330_B e330_C
    (e330_B,(gmor_id (FST e330_B),(sf_S,sf_tS)))
    (e330_B,(gbu2 sf_S e330_G0' e330_k0,e330_C))
    (e330_C,(gmor_id (FST e330_C),(e330_G0',e330_tG0'))) /\
  ?D d0 dn.
    tg_consistent ME_TG e330_ts (sf_S,sf_tS) D (e7_H,e7_tH) d0 dn
      (e330_G0',e330_tG0') e330_tk0 /\
    ?G5' k5 c5.
      tg_extension_diagram ME_TG (MAP FST e330_ts) (sf_S,sf_tS) (e330_G0',e330_tG0')
        e330_tk0 (e7_H,e7_tH) G5' k5 /\
      is_pushout (tag_cat (GraphsTG ME_TG)) (e330_B,(e7_H,e7_tH),e330_C,G5')
        ((e330_B,(gmor_id (FST e330_B),(e7_H,e7_tH))),
         (e330_B,(gbu2 sf_S e330_G0' e330_k0,e330_C))) (c5,k5)
Proof
  rewrite_tac[e330_B_def, e330_C_def, e330_tk0_def, fagt_3_27_u1_tboundary_def,
    fagt_3_27_u1_tconsistent_def, fagt_3_27_u1_typed_def, pairTheory.FST] >>
  strip_assume_tac e330_k0_typed >> strip_assume_tac e330_bd >>
  assume_tac fagt_3_6_u1_aux_S_typed >> assume_tac fagt_3_6_u1_aux_TG_wf >>
  `is_gmor sf_S e330_G0' e330_k0` by fs[fagt_2_6_mor_def] >>
  qspecl_then [`sf_S`,`e330_G0'`,`e330_k0`] mp_tac fagt_6_2_c2_aux_1 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `(sf_S,sf_tS) IN (GraphsTG ME_TG).obj /\ (e330_G0',e330_tG0') IN (GraphsTG ME_TG).obj /\
   e330_k0 IN (GraphsTG ME_TG).hom (sf_S,sf_tS) (e330_G0',e330_tG0')` by
    simp[GraphsTG_def] >>
  mp_tac (MATCH_MP (Q.INST_TYPE [`:'v` |-> `:num`, `:'e` |-> `:num`, `:'vt` |-> `:num`, `:'et` |-> `:num`] e330_ipo)
            (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)) >>
  disch_then (qspecl_then [`ME_TG`,`sf_S`,`sf_tS`,`e330_G0'`,`e330_tG0'`,`e330_k0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  asm_rewrite_tac[] >>
  `is_category (GraphsTG ME_TG : ((num,num,num,num) gmor,
      (num,num) graph # (num,num,num,num) gmor) cat)` by simp[fagt_2_12_c3] >>
  `is_adhesive_category (GraphsTG ME_TG : ((num,num,num,num) gmor,
      (num,num) graph # (num,num,num,num) gmor) cat)` by
    metis_tac[MATCH_MP fagt_3_20_aux_6 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV)] >>
  `is_adhesive_hlr_category (tag_cat (GraphsTG ME_TG : ((num,num,num,num) gmor,
      (num,num) graph # (num,num,num,num) gmor) cat)) (tag_mono (GraphsTG ME_TG))` by
    (irule fagt_3_20_aux_2 >> asm_rewrite_tac[]) >>
  `is_category (tag_cat (GraphsTG ME_TG : ((num,num,num,num) gmor,
      (num,num) graph # (num,num,num,num) gmor) cat))` by metis_tac[fagt_11_11_aux_3] >>
  strip_assume_tac e330_span >>
  qabbrev_tac `B = gbd2 sf_S e330_G0' e330_k0` >>
  qabbrev_tac `tB = gmor_comp B sf_tS (gmor_id B)` >>
  `wf_graph D` by fs[subgraph_def] >>
  `subgraph B D` by
    (qpat_x_assum `B.V = _` mp_tac >> qpat_x_assum `B.E = _` mp_tac >>
     asm_simp_tac (srw_ss()) [subgraph_def, SUBSET_DEF]) >>
  qpat_assum `derived_span _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_6_14_aux_span_hom) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `is_typed_graph ME_TG D tD /\ is_typed_gmor ME_TG D tD sf_S sf_tS (gmor_id D)` by
    fs[fagt_11_11_aux_1, GraphsTG_def] >>
  `is_typed_gmor ME_TG B tB D tD (gmor_id B)` by
    (qunabbrev_tac `tB` >> irule e330_sub_typed >> metis_tac[]) >>
  `is_typed_graph ME_TG B tB` by fs[fagt_2_6_mor_def] >>
  `mono (GraphsTG ME_TG) (B,tB) (D,tD) (gmor_id B)` by
    metis_tac[MATCH_MP fagt_3_20_aux_6 (CONJ INFINITE_NUM_UNIV INFINITE_NUM_UNIV),
              e330_id_inj] >>
  `((B,tB),(gmor_id B,(D,tD))) IN tag_mono (GraphsTG ME_TG) /\
   ((B,tB),(gmor_id B,(D,tD))) IN (tag_cat (GraphsTG ME_TG)).hom (B,tB) (D,tD)` by
    (simp_tac (srw_ss()) [tag_mono_def, fagt_11_11_aux_1] >> asm_rewrite_tac[] >>
     simp[GraphsTG_def]) >>
  `gmor_comp B (gmor_id D) (gmor_id B) = gmor_id B` by
    metis_tac[e330_comp_id, subgraph_def] >>
  `!X. (tag_cat (GraphsTG ME_TG)).comp (B,tB) (D,tD) X ((D,tD),(gmor_id D,X))
         ((B,tB),(gmor_id B,(D,tD))) = ((B,tB),(gmor_id B,X))` by
    asm_simp_tac (srw_ss()) [fagt_11_11_aux_1, GraphsTG_def] >>
  qexistsl_tac [`(D,tD)`, `((D,tD),(gmor_id D,(sf_S,sf_tS)))`,
                `((D,tD),(gmor_id D,(e7_H,e7_tH)))`] >>
  qmatch_asmsub_abbrev_tac `is_initial_pushout _ _ _ _ _ _ Cx b0 u c0` >>
  conj_tac
  >- (rewrite_tac[fagt_6_12_def] >> asm_rewrite_tac[] >>
      conj_tac >- simp[fagt_11_11_aux_1] >>
      conj_tac >- simp[fagt_11_11_aux_1] >>
      qexistsl_tac [`(B,tB)`, `Cx`, `b0`, `u`, `c0`, `((B,tB),(gmor_id B,(D,tD)))`] >>
      asm_rewrite_tac[] >> simp[Abbr `b0`]) >>
  qpat_assum `derived_span _ _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_6_14_aux_main) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`(B,tB)`] mp_tac) >>
  qpat_x_assum `is_initial_pushout _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o
    REWRITE_RULE [fagt_6_1_def]) >>
  disch_then (qspecl_then [`Cx`, `u`, `c0`, `((B,tB),(gmor_id B,(D,tD)))`,
                           `(e330_G0',e330_tG0')`,
                           `((sf_S,sf_tS),(e330_k0,(e330_G0',e330_tG0')))`] mp_tac) >>
  asm_rewrite_tac[] >> impl_tac
  >- (qpat_x_assum `is_pushout _ _ _ _` mp_tac >> simp[Abbr `b0`]) >>
  strip_tac >> qexistsl_tac [`Gn'`, `kn`, `cn`] >> asm_rewrite_tac[] >>
  qpat_x_assum `is_pushout _ (_,(e7_H,e7_tH),_,_) _ _` mp_tac >> asm_rewrite_tac[]
QED
