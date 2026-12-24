Theory agraph12_26

Ancestors agraph12_25 agraph12_22a agraph12_22 agraph12_21 agraph12_16u1 agraph12_15 agraph9_4 pred_set relation pair

(* aux for 12.26: the number of items with deletion layer at most k drops at every step of the deletion layer k *)
Theorem fagt_12_26_aux_del:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del k G H.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    f1225_layered Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    del k /\ f1215_fin_graph TG G /\
    f1225_step Mp DSIG Sd zc TG Mp P pl NACp k G H ==>
    CARD {x | f1215_item_in TG (FST (FST H), SND H) x /\ dl (f1215_type (SND H) x) <= k} <
    CARD {x | f1215_item_in TG (FST (FST G), SND G) x /\ dl (f1215_type (SND G) x) <= k}
Proof
  rpt gen_tac >> strip_tac >>
  fs[f1225_step_def, f1225_layered_def] >>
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


(* Thm 12.26 p256 l48 | deps: Lem 12.22, Lem 12.25, Def 12.15, Def 12.21, Assum 12.14-u1, Lem 12.24, Def 12.23 | proof: own *)
Theorem fagt_12_26:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
     P G0 Mp pl k0 NACp cl dl del.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    f1225_layered Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    agraph_nondel_assum DSIG Sd zc TG Mp /\
    FINITE {p | p IN P /\ ~del (pl p)} ==>
    f1225_terminates Mp ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp
Proof
  rpt strip_tac >> rewrite_tac[f1225_terminates_def] >>
  irule fagt_12_25_aux_20 >>
  qexists_tac `\k G. if del k then
                       CARD {x | f1215_item_in TG (FST (FST G), SND G) x /\
                                 dl (f1215_type (SND G) x) <= k}
                     else CARD (f1225_pm DSIG Sd zc TG Mp P pl NACp k G)` >>
  rpt strip_tac >> BETA_TAC >>
  Cases_on `del k` >> asm_rewrite_tac[]
  >- (`f1215_fin_graph TG G` by
        (qpat_x_assum `f1225_layered _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [f1225_layered_def, f1225_finitary_def]) >>
         metis_tac[]) >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`P`,`G0`,`Mp`,`pl`,`k0`,`NACp`,`cl`,`dl`,`del`,`k`,`G`,`H`]
        mp_tac fagt_12_26_aux_del >>
      impl_tac >- asm_rewrite_tac[] >> simp[])
  >- (qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`P`,`G0`,`Mp`,`pl`,`k0`,`NACp`,`cl`,`dl`,`del`,`k`,`G`,`H`]
        mp_tac fagt_12_25_aux_14 >> impl_tac >- asm_rewrite_tac[] >> simp[])
QED
