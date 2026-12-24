Theory agraph12_22

Ancestors agraph12_22a agraph12_21 agraph12_16u1 agraph12_15 agraph9_4 pred_set relation pair

(* aux for 12.22: by deletion conditions 1 and 3 a deletion production deletes a type t with dl t <= pl p *)
Theorem fagt_12_22_aux_1:
  !TG pl k0 cl dl p.
    f1215_del_conds TG pl k0 cl dl p ==>
    ?t. f1215_deletes TG p t /\ dl t <= pl p
Proof
  rw[f1215_del_conds_def] >> metis_tac[]
QED

(* aux for 12.22: a graph of layer k where the layers up to k' admit no step is derivable in layer k' *)
Theorem fagt_12_22_aux_9:
  !d DSIG Sd zc TG Mp P pl NACp k0 G0 k G.
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\ k + d <= k0 /\
    (!j. k <= j /\ j < k + d ==> !H. ~f1215_step DSIG Sd zc TG Mp P pl NACp j G H) ==>
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 (k + d) G
Proof
  Induct >- simp[] >>
  rpt strip_tac >>
  `f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 (k + d) G` by
    (first_x_assum irule >> simp[]) >>
  `k + SUC d = (k + d) + 1` by decide_tac >>
  pop_assum SUBST1_TAC >>
  irule (cj 3 f1215_derivable_rules) >> simp[]
QED

(* aux for 12.22: every graph of an infinite layered sequence is derivable in its layer *)
Theorem fagt_12_22_aux_10:
  !DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay.
    f1221_inf_seq DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay ==>
    !i. f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 (lay i) (seq i)
Proof
  rpt gen_tac >> strip_tac >> fs[f1221_inf_seq_def] >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  Induct
  >- (qspecl_then [`lay 0`,`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`P`,`pl`,`NACp`,`k0`,`seq 0`,`0`,`seq 0`]
        mp_tac fagt_12_22_aux_9 >>
      simp[f1215_derivable_rules])
  >> `f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 (lay i) (seq (SUC i))` by
       metis_tac[f1215_derivable_rules] >>
  `lay i <= lay (SUC i)` by metis_tac[] >>
  `?d. lay (SUC i) = lay i + d` by metis_tac[arithmeticTheory.LESS_EQ_EXISTS] >>
  qspecl_then [`d`,`DSIG`,`Sd`,`zc`,`TG`,`Mp`,`P`,`pl`,`NACp`,`k0`,`G0`,`lay i`,`seq (SUC i)`]
    mp_tac fagt_12_22_aux_9 >>
  impl_tac >- (rpt strip_tac >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 12.22: a measure per layer that drops at every step from a derivable graph of that layer rules out infinite layered sequences *)
Theorem fagt_12_22_aux_measure:
  !DSIG Sd zc TG Mp P pl NACp k0 G0 mu.
    (!k G H. k <= k0 /\ f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
             f1215_step DSIG Sd zc TG Mp P pl NACp k G H ==> mu k H < mu k G) ==>
    ~?seq lay. f1221_inf_seq DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay
Proof
  rpt strip_tac >>
  drule fagt_12_22_aux_10 >> strip_tac >>
  fs[f1221_inf_seq_def] >>
  `!i. lay i <= k0` by (Cases >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `WF ($< LEX $<)` by simp[pairTheory.WF_LEX, prim_recTheory.WF_LESS] >>
  fs[relationTheory.WF_DEF] >>
  first_x_assum (qspec_then `\x. ?i. x = (k0 - lay i, mu (lay i) (seq i))` mp_tac) >>
  simp[PULL_EXISTS] >>
  gen_tac >> Cases_on `?i. min = (k0 - lay i, mu (lay i) (seq i))` >> gvs[] >>
  disj2_tac >> qexists_tac `SUC i` >> simp[pairTheory.LEX_DEF] >>
  `lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\ lay i <= k0 /\
   f1215_step DSIG Sd zc TG Mp P pl NACp (lay i) (seq i) (seq (SUC i))` by metis_tac[] >>
  Cases_on `lay i = lay (SUC i)`
  >- (qpat_x_assum `!k G H. _` (qspecl_then [`lay i`, `seq i`, `seq (SUC i)`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  disj1_tac >> decide_tac
QED

(* aux for 12.22: a set covered by the image of C is smaller than a finite set into which C embeds missing one element *)
Theorem fagt_12_22_aux_card:
  !(SG : 'a set) (SH : 'a set) (C : 'a set) fi gi z.
    FINITE SG /\ z IN SG /\
    (!c. c IN C ==> fi c IN SG /\ fi c <> z) /\
    (!c1 c2. c1 IN C /\ c2 IN C /\ fi c1 = fi c2 ==> c1 = c2) /\
    SH SUBSET IMAGE gi C ==>
    CARD SH < CARD SG
Proof
  rpt strip_tac >>
  `INJ fi C (SG DELETE z)` by (simp[INJ_DEF] >> metis_tac[]) >>
  `FINITE (SG DELETE z)` by simp[] >>
  `FINITE C` by metis_tac[FINITE_INJ] >>
  `CARD C <= CARD (SG DELETE z)` by metis_tac[INJ_CARD] >>
  `CARD (IMAGE gi C) <= CARD C` by simp[CARD_IMAGE] >>
  `CARD SH <= CARD (IMAGE gi C)` by (irule CARD_SUBSET >> simp[]) >>
  `CARD (SG DELETE z) = CARD SG - 1` by simp[CARD_DELETE] >>
  `CARD SG <> 0` by (strip_tac >> gvs[CARD_EQ_0]) >>
  decide_tac
QED

(* aux for 12.22: the number of items with deletion layer at most k drops at every step of the deletion layer k *)
Theorem fagt_12_22_aux_11:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del k G H.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    del k /\ f1215_fin_graph TG G /\
    f1215_step DSIG Sd zc TG Mp P pl NACp k G H ==>
    CARD {x | f1215_item_in TG (FST (FST H), SND H) x /\ dl (f1215_type (SND H) x) <= k} <
    CARD {x | f1215_item_in TG (FST (FST G), SND G) x /\ dl (f1215_type (SND G) x) <= k}
Proof
  rpt gen_tac >> strip_tac >>
  fs[f1215_step_def, fagt_12_15_def] >>
  rename1 `pl (A0,(GL,tL),(GK,tK),(GR,tR),l,r) = k` >>
  qabbrev_tac `p = (A0,(GL,tL),(GK,tK),(GR,tR),l,r)` >>
  `f1215_del_conds TG pl k0 cl dl p` by metis_tac[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [f1215_del_conds_def]) >>
  `dl t <= k /\ t IN f1215_TYPE TG` by
    (conj_tac >- metis_tac[] >>
     qpat_x_assum `f1215_deletes TG p t` mp_tac >>
     simp[Abbr `p`, f1215_deletes_def] >> metis_tac[]) >>
  qpat_x_assum `f1215_deletes TG p t` mp_tac >>
  simp[Abbr `p`, f1215_deletes_def] >> strip_tac >>
  drule_at (Pos last) fagt_12_22_aux_8 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  first_x_assum (qspec_then `x` mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  irule fagt_12_22_aux_card >>
  conj_tac
  >- (irule SUBSET_FINITE >>
      qexists_tac `{x | f1215_item_in TG (FST (FST G), SND G) x}` >>
      fs[f1215_fin_graph_def, SUBSET_DEF])
  >> qexistsl_tac [`{c | c IN ItD /\ tyD c IN f1215_TYPE TG /\ dl (tyD c) <= k}`,
                   `fi`,`gi`,`z`] >>
  rpt conj_tac
  >- (simp[] >> metis_tac[])
  >- (simp[f1215_item_in_def, f1215_TYPE_def] >> rpt strip_tac >> res_tac >> gvs[f1215_TYPE_def])
  >- (simp[f1215_item_in_def] >> gvs[])
  >> simp[SUBSET_DEF, f1215_item_in_def] >> rpt strip_tac >>
  rename1 `y IN f1215_items _` >>
  qpat_x_assum `!y. y IN f1215_items _ ==> _` (qspec_then `y` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac
  >- (qexists_tac `c` >>
      qpat_x_assum `!c. c IN ItD ==> _ /\ _` (qspec_then `c` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >> metis_tac[])
  >> `f1215_creates TG (A0,(GL,tL),(GK,tK),(GR,tR),l,r) (f1215_type (SND H) y)` by
       (simp[f1215_creates_def] >> qexists_tac `b` >> fs[]) >>
  `cl (f1215_type (SND H) y) > k` by metis_tac[] >>
  `cl (f1215_type (SND H) y) <= dl (f1215_type (SND H) y)` by metis_tac[] >>
  `F` suffices_by rewrite_tac[] >>
  rpt (qpat_x_assum `!x. _` kall_tac) >> decide_tac
QED

(* Lem 12.22 p254 l6 | deps: Def 12.15, 12.16-u1, Def 12.21, Assum 12.14-u1 | proof: book *)
Theorem fagt_12_22:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    (!k. k <= k0 ==> del k) ==>
    layered_terminates ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp
Proof
  rpt strip_tac >> rewrite_tac[fagt_12_21_def] >>
  (* 1, 5 *)
  irule fagt_12_22_aux_measure >>
  qexists_tac `\k G. CARD {x | f1215_item_in TG (FST (FST G), SND G) x /\
                               dl (f1215_type (SND G) x) <= k}` >>
  rpt strip_tac >> BETA_TAC >>
  (* 2, 3, 4, 6, 7 *)
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`P`,`G0`,`Mp`,`pl`,`k0`,`NACp`,`cl`,`dl`,`del`,`k`,`G`,`H`]
    mp_tac fagt_12_22_aux_11 >>
  impl_tac >- (
    asm_rewrite_tac[] >>
    conj_tac >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
    qpat_x_assum `is_layered_grammar _ _ _ _ _ _ _ _` mp_tac >>
    rewrite_tac[fagt_12_15_def, f1215_finitary_def] >> metis_tac[]) >>
  (* 8 *)
  disch_then ACCEPT_TAC
QED
