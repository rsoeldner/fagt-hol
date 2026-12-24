Theory agraph9_9

Ancestors agraph9_8 agraph11_3 agraph9_7 agraph9_1 graph3_11 agraph10_7 agraph10_5u1 agraph4_11c10b agraph4_11c5 agraph4_11c8 agraph9_19u1 agraph11_5 agraph8_16 hlr4_26 hlr5_29 agraph8_12 agraph8_11c4 agraph8_11c3 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_1 catA_1b catA_1 algB_8 algB_7 pred_set

(* aux for 9.9: one sort of the context graph, items of G outside m(L) plus m(l(K)) *)
Definition ctx_set_def:
  ctx_set (G : 'a set) (m : 'a -> 'a) (L : 'a set) (l : 'a -> 'a) (Kc : 'a set) =
    {z | z IN G /\ (z NOTIN IMAGE m L \/ z IN IMAGE m (IMAGE l Kc))}
End

(* aux for 9.9: the context graph D, data part as in G *)
Definition ctx_ag_def:
  ctx_ag (Kp : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (Lp : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (Gp : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
         (l : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
         (m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (<| VG := ctx_set (FST Gp).VG (FST m).fVG (FST Lp).VG (FST l).fVG (FST Kp).VG;
        EG := ctx_set (FST Gp).EG (FST m).fEG (FST Lp).EG (FST l).fEG (FST Kp).EG;
        VD := (FST Gp).VD;
        ENA := ctx_set (FST Gp).ENA (FST m).fENA (FST Lp).ENA (FST l).fENA (FST Kp).ENA;
        EEA := ctx_set (FST Gp).EEA (FST m).fEEA (FST Lp).EEA (FST l).fEEA (FST Kp).EEA;
        sourceG := (FST Gp).sourceG; targetG := (FST Gp).targetG;
        sourceNA := (FST Gp).sourceNA; targetNA := (FST Gp).targetNA;
        sourceEA := (FST Gp).sourceEA; targetEA := (FST Gp).targetEA |>, SND Gp)
End

(* aux for 9.9: the context set is a pushout complement in Sets *)
Theorem fagt_9_9_aux_1:
  !(Kc : 'a set) L G (l : 'a -> 'a) (m : 'a -> 'a).
    (!a. a IN Kc ==> l a IN L) /\ (!b. b IN L ==> m b IN G) /\
    (!b. b NOTIN L ==> m b = ARB) /\
    (!a1 a2. a1 IN Kc /\ a2 IN Kc /\ l a1 = l a2 ==> a1 = a2) /\
    (!b1 b2. b1 IN L /\ b2 IN L /\ b1 <> b2 /\ m b1 = m b2 ==>
             ?a. a IN Kc /\ l a = b1) ==>
    spo Kc L (ctx_set G m L l Kc) l (\a. if a IN Kc then m (l a) else ARB) G
      (\z. if z IN ctx_set G m L l Kc then z else ARB) m
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`Kc`,`L`,`G`,`l`,`m`] mp_tac fagt_3_11_aux_spo >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  REWRITE_TAC [restrict_def, ctx_set_def] >> BETA_TAC >> REWRITE_TAC []
QED

(* aux for 9.9: sources of context items are context items *)
Theorem fagt_9_9_aux_2:
  !(Gv : 'v set) (Ge : 'e set) sG mv me Lv Le sL lv le Kv Ke sK.
    (!e. e IN Ge ==> sG e IN Gv) /\
    (!e. e IN Le ==> mv (sL e) = sG (me e)) /\
    (!e. e IN Ke ==> lv (sK e) = sL (le e) /\ sK e IN Kv /\ le e IN Le) /\
    (!v e. v IN Lv /\ e IN Ge /\ e NOTIN IMAGE me Le /\ mv v = sG e ==>
           ?a. a IN Kv /\ lv a = v) ==>
    !e. e IN ctx_set Ge me Le le Ke ==> sG e IN ctx_set Gv mv Lv lv Kv
Proof
  rpt gen_tac >> strip_tac >> simp[ctx_set_def] >> rpt strip_tac
  >- (Cases_on `sG e IN IMAGE mv Lv` >> simp[] >> fs[] >> metis_tac[])
  >> rpt BasicProvers.VAR_EQ_TAC >> disj2_tac >>
  qexists_tac `lv (sK x')` >> metis_tac[]
QED

(* aux for 9.9: projections of the context graph *)
Theorem ctx_ag_proj:
  (FST (ctx_ag Kp Lp Gp l m)).VG =
    ctx_set (FST Gp).VG (FST m).fVG (FST Lp).VG (FST l).fVG (FST Kp).VG /\
  (FST (ctx_ag Kp Lp Gp l m)).EG =
    ctx_set (FST Gp).EG (FST m).fEG (FST Lp).EG (FST l).fEG (FST Kp).EG /\
  (FST (ctx_ag Kp Lp Gp l m)).ENA =
    ctx_set (FST Gp).ENA (FST m).fENA (FST Lp).ENA (FST l).fENA (FST Kp).ENA /\
  (FST (ctx_ag Kp Lp Gp l m)).EEA =
    ctx_set (FST Gp).EEA (FST m).fEEA (FST Lp).EEA (FST l).fEEA (FST Kp).EEA /\
  (FST (ctx_ag Kp Lp Gp l m)).VD = (FST Gp).VD /\
  (FST (ctx_ag Kp Lp Gp l m)).sourceG = (FST Gp).sourceG /\
  (FST (ctx_ag Kp Lp Gp l m)).targetG = (FST Gp).targetG /\
  (FST (ctx_ag Kp Lp Gp l m)).sourceNA = (FST Gp).sourceNA /\
  (FST (ctx_ag Kp Lp Gp l m)).targetNA = (FST Gp).targetNA /\
  (FST (ctx_ag Kp Lp Gp l m)).sourceEA = (FST Gp).sourceEA /\
  (FST (ctx_ag Kp Lp Gp l m)).targetEA = (FST Gp).targetEA /\
  SND (ctx_ag Kp Lp Gp l m) = SND Gp
Proof
  REWRITE_TAC [ctx_ag_def] >> simp_tac (srw_ss()) []
QED

(* aux for 9.9: the gluing condition, pointwise *)
Theorem fagt_9_9_aux_3:
  !SIG Sd L Kc R G l r m.
    gluing_condition_AGraphs SIG Sd L Kc R G l r m ==>
    (!b1 b2. b1 IN (FST L).VG /\ b2 IN (FST L).VG /\ b1 <> b2 /\
             (FST m).fVG b1 = (FST m).fVG b2 ==>
             ?a. a IN (FST Kc).VG /\ (FST l).fVG a = b1) /\
    (!b1 b2. b1 IN (FST L).EG /\ b2 IN (FST L).EG /\ b1 <> b2 /\
             (FST m).fEG b1 = (FST m).fEG b2 ==>
             ?a. a IN (FST Kc).EG /\ (FST l).fEG a = b1) /\
    (!b1 b2. b1 IN (FST L).ENA /\ b2 IN (FST L).ENA /\ b1 <> b2 /\
             (FST m).fENA b1 = (FST m).fENA b2 ==>
             ?a. a IN (FST Kc).ENA /\ (FST l).fENA a = b1) /\
    (!b1 b2. b1 IN (FST L).EEA /\ b2 IN (FST L).EEA /\ b1 <> b2 /\
             (FST m).fEEA b1 = (FST m).fEEA b2 ==>
             ?a. a IN (FST Kc).EEA /\ (FST l).fEEA a = b1) /\
    (!v e. v IN (FST L).VG /\ e IN (FST G).EG /\
           e NOTIN IMAGE (FST m).fEG (FST L).EG /\
           (FST m).fVG v = (FST G).sourceG e ==>
           ?a. a IN (FST Kc).VG /\ (FST l).fVG a = v) /\
    (!v e. v IN (FST L).VG /\ e IN (FST G).EG /\
           e NOTIN IMAGE (FST m).fEG (FST L).EG /\
           (FST m).fVG v = (FST G).targetG e ==>
           ?a. a IN (FST Kc).VG /\ (FST l).fVG a = v) /\
    (!v e. v IN (FST L).VG /\ e IN (FST G).ENA /\
           e NOTIN IMAGE (FST m).fENA (FST L).ENA /\
           (FST m).fVG v = (FST G).sourceNA e ==>
           ?a. a IN (FST Kc).VG /\ (FST l).fVG a = v) /\
    (!v e. v IN (FST L).EG /\ e IN (FST G).EEA /\
           e NOTIN IMAGE (FST m).fEEA (FST L).EEA /\
           (FST m).fEG v = (FST G).sourceEA e ==>
           ?a. a IN (FST Kc).EG /\ (FST l).fEG a = v)
Proof
  rpt gen_tac >>
  simp[fagt_9_8_def, ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def,
       dp_vg_def, dp_eg_def, gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def] >>
  strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fVG x /\ _` (qspec_then `b1` mp_tac) >>
      impl_tac >- (disj1_tac >> asm_rewrite_tac[] >> qexists_tac `b2` >> asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fEG x /\ _` (qspec_then `b1` mp_tac) >>
      impl_tac >- (disj1_tac >> asm_rewrite_tac[] >> qexists_tac `b2` >> asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fENA x /\ _` (qspec_then `b1` mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> qexists_tac `b2` >> asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fEEA x /\ _` (qspec_then `b1` mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> qexists_tac `b2` >> asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fVG x /\ _` (qspec_then `v` mp_tac) >>
      impl_tac >- (disj2_tac >> asm_rewrite_tac[] >> disj2_tac >> qexists_tac `e` >>
                   asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fVG x /\ _` (qspec_then `v` mp_tac) >>
      impl_tac >- (disj2_tac >> asm_rewrite_tac[] >> disj2_tac >> qexists_tac `e` >>
                   asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!a. _ ==> ?x. a = (FST l).fVG x /\ _` (qspec_then `v` mp_tac) >>
      impl_tac >- (disj2_tac >> asm_rewrite_tac[] >> disj1_tac >> qexists_tac `e` >>
                   asm_rewrite_tac[]) >>
      strip_tac >> qexists_tac `x` >> asm_rewrite_tac[])
  >> qpat_x_assum `!a. _ ==> ?x. a = (FST l).fEG x /\ _` (qspec_then `v` mp_tac) >>
  impl_tac >- (disj2_tac >> asm_rewrite_tac[] >> qexists_tac `e` >> asm_rewrite_tac[]) >>
  strip_tac >> qexists_tac `x` >> asm_rewrite_tac[]
QED

(* aux for 9.9: the context graph is an E-graph *)
Theorem fagt_9_9_aux_4:
  !SIG Sd L Kc R G l r m.
    gluing_condition_AGraphs SIG Sd L Kc R G l r m ==>
    wf_egraph (FST (ctx_ag Kc L G l m))
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_9_9_aux_3 >>
  `wf_egraph (FST G) /\ wf_egraph (FST Kc) /\ is_egmor (FST Kc) (FST L) (FST l) /\
   is_egmor (FST L) (FST G) (FST m)` by
    fs[fagt_9_8_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _` kall_tac >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  REWRITE_TAC [fagt_8_1_def, ctx_ag_proj] >> rpt conj_tac
  >- (ho_match_mp_tac fagt_9_9_aux_2 >> qexistsl_tac [`(FST L).sourceG`,`(FST Kc).sourceG`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >- (ho_match_mp_tac fagt_9_9_aux_2 >> qexistsl_tac [`(FST L).targetG`,`(FST Kc).targetG`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >- (ho_match_mp_tac fagt_9_9_aux_2 >> qexistsl_tac [`(FST L).sourceNA`,`(FST Kc).sourceNA`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >- (simp[ctx_set_def])
  >- (ho_match_mp_tac fagt_9_9_aux_2 >> qexistsl_tac [`(FST L).sourceEA`,`(FST Kc).sourceEA`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  >> simp[ctx_set_def]
QED

(* aux for 9.9: k is m after l *)
Definition ctx_k_ag_def:
  ctx_k_ag (Kp : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg)
           (l : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd))
           (m : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'vd,'vd,'vg) egmor # ('s -> 'vd -> 'vd)) =
    (egmor_comp (FST Kp) (FST m) (FST l),
     (\s x. if x IN (SND Kp).carrier s then SND m s (SND l s x) else ARB))
End

(* aux for 9.9: f is the inclusion of the context graph *)
Definition ctx_f_ag_def:
  ctx_f_ag (Dp : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) =
    (egmor_id (FST Dp), (\s (x:'vd). if x IN (SND Dp).carrier s then x else ARB))
End

(* aux for 9.9: k is a morphism into the context graph *)
Theorem fagt_9_9_aux_5:
  !(SIG : ('o,'s) alg_sig) Sd L (Kc : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) R G l r m.
    gluing_condition_AGraphs SIG Sd L Kc R G l r m ==>
    ctx_ag Kc L G l m IN (AGraphs SIG Sd).obj /\
    ctx_k_ag Kc l m IN (AGraphs SIG Sd).hom Kc (ctx_ag Kc L G l m)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fagt_9_9_aux_4 >>
  `l IN (AGraphs SIG Sd).hom Kc L /\ m IN (AGraphs SIG Sd).hom L G` by fs[fagt_9_8_def] >>
  `ctx_k_ag Kc l m = (AGraphs SIG Sd).comp Kc L G m l` by simp[ctx_k_ag_def, fagt_8_6_def] >>
  `ctx_k_ag Kc l m IN (AGraphs SIG Sd).hom Kc G` by
    (pop_assum SUBST1_TAC >>
     qspecl_then [`SIG`,`Sd`] assume_tac fagt_8_12_aux_cat >>
     `Kc IN (AGraphs SIG Sd).obj /\ L IN (AGraphs SIG Sd).obj /\ G IN (AGraphs SIG Sd).obj` by
       fs[fagt_9_8_def] >>
     fs[fagt_2_10_def]) >>
  `is_attr_graph SIG Sd (FST G) (SND G) /\ is_attr_graph SIG Sd (FST Kc) (SND Kc)` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `is_attr_graph SIG Sd (FST (ctx_ag Kc L G l m)) (SND (ctx_ag Kc L G l m))` by
    (qpat_x_assum `is_attr_graph _ _ (FST G) _` mp_tac >>
     asm_rewrite_tac[fagt_8_4_def] >> REWRITE_TAC [ctx_ag_proj] >> strip_tac >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `ctx_k_ag Kc l m = _` kall_tac >>
  conj_tac >- simp[fagt_8_6_def] >>
  `is_egmor (FST Kc) (FST L) (FST l)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `ctx_k_ag Kc l m IN _` mp_tac >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
  REWRITE_TAC [ctx_ag_proj] >> asm_rewrite_tac[] >>
  qpat_x_assum `is_egmor _ (FST G) _` mp_tac >>
  qpat_x_assum `is_egmor _ (FST L) _` mp_tac >>
  REWRITE_TAC [fagt_8_1_egmor_def, ctx_ag_proj] >>
  simp[ctx_k_ag_def, egmor_comp_def, ctx_set_def] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.9: the square is the componentwise construction of Fact 8.12 *)
Theorem fagt_9_9_aux_6:
  !(SIG : ('o,'s) alg_sig) Sd L (Kc : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) R G l r m.
    gluing_condition_AGraphs SIG Sd L Kc R G l r m /\ is_M_attr_mor SIG Sd Kc L l ==>
    apo Kc L (ctx_ag Kc L G l m) l (ctx_k_ag Kc l m) G (ctx_f_ag (ctx_ag Kc L G l m)) m
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac fagt_9_9_aux_4 >>
  drule_then strip_assume_tac fagt_9_9_aux_3 >>
  drule_then strip_assume_tac fagt_8_12_aux_vd >>
  drule_then strip_assume_tac fagt_8_12_aux_setinv >>
  drule_then strip_assume_tac fagt_8_11_c4_aux_inv >>
  `is_egmor (FST Kc) (FST L) (FST l) /\ is_egmor (FST L) (FST G) (FST m) /\
   is_hom SIG (SND L) (SND G) (SND m) /\ is_hom SIG (SND Kc) (SND L) (SND l)` by
    fs[fagt_9_8_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `INJ (FST l).fVG (FST Kc).VG (FST L).VG /\ INJ (FST l).fEG (FST Kc).EG (FST L).EG /\
   INJ (FST l).fENA (FST Kc).ENA (FST L).ENA /\ INJ (FST l).fEEA (FST Kc).EEA (FST L).EEA` by
    fs[fagt_8_10_def] >>
  qpat_x_assum `gluing_condition_AGraphs _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `is_M_attr_mor _ _ _ _ _` kall_tac >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def])) >>
  qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def, ctx_ag_proj]) >>
  REWRITE_TAC [apo_def, ctx_ag_proj] >>
  `(FST (ctx_k_ag Kc l m)).fVG = (\a. if a IN (FST Kc).VG then (FST m).fVG ((FST l).fVG a) else ARB) /\
   (FST (ctx_k_ag Kc l m)).fEG = (\a. if a IN (FST Kc).EG then (FST m).fEG ((FST l).fEG a) else ARB) /\
   (FST (ctx_k_ag Kc l m)).fENA = (\a. if a IN (FST Kc).ENA then (FST m).fENA ((FST l).fENA a) else ARB) /\
   (FST (ctx_k_ag Kc l m)).fEEA = (\a. if a IN (FST Kc).EEA then (FST m).fEEA ((FST l).fEEA a) else ARB) /\
   (FST (ctx_k_ag Kc l m)).fVD = (\a. if a IN (FST Kc).VD then (FST m).fVD ((FST l).fVD a) else ARB) /\
   SND (ctx_k_ag Kc l m) = (\s x. if x IN (SND Kc).carrier s then SND m s (SND l s x) else ARB)` by
    simp[ctx_k_ag_def, egmor_comp_def] >>
  `(FST (ctx_f_ag (ctx_ag Kc L G l m))).fVG =
     (\z. if z IN ctx_set (FST G).VG (FST m).fVG (FST L).VG (FST l).fVG (FST Kc).VG then z else ARB) /\
   (FST (ctx_f_ag (ctx_ag Kc L G l m))).fEG =
     (\z. if z IN ctx_set (FST G).EG (FST m).fEG (FST L).EG (FST l).fEG (FST Kc).EG then z else ARB) /\
   (FST (ctx_f_ag (ctx_ag Kc L G l m))).fENA =
     (\z. if z IN ctx_set (FST G).ENA (FST m).fENA (FST L).ENA (FST l).fENA (FST Kc).ENA then z else ARB) /\
   (FST (ctx_f_ag (ctx_ag Kc L G l m))).fEEA =
     (\z. if z IN ctx_set (FST G).EEA (FST m).fEEA (FST L).EEA (FST l).fEEA (FST Kc).EEA then z else ARB) /\
   (FST (ctx_f_ag (ctx_ag Kc L G l m))).fVD = (\v. if v IN (FST G).VD then v else ARB) /\
   SND (ctx_f_ag (ctx_ag Kc L G l m)) = (\s x. if x IN (SND G).carrier s then x else ARB)` by
    simp[ctx_f_ag_def, egmor_id_def, ctx_ag_proj] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (irule fagt_9_9_aux_1 >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule fagt_9_9_aux_1 >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule fagt_9_9_aux_1 >> asm_rewrite_tac[] >> metis_tac[])
  >- (irule fagt_9_9_aux_1 >> asm_rewrite_tac[] >> metis_tac[])
  >- (simp[FUN_EQ_THM] >> gen_tac >> IF_CASES_TAC >> simp[])
  >- (simp[FUN_EQ_THM] >> rpt gen_tac >> IF_CASES_TAC >> simp[])
  >> simp[] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.9: composites of AGraphs stay in the hom-sets *)
Theorem fagt_9_9_aux_10:
  !(SIG : ('o,'s) alg_sig) Sd (A : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) B Cc g f.
    f IN (AGraphs SIG Sd).hom A B /\ g IN (AGraphs SIG Sd).hom B Cc ==>
    (AGraphs SIG Sd).comp A B Cc g f IN (AGraphs SIG Sd).hom A Cc
Proof
  rpt strip_tac >>
  `A IN (AGraphs SIG Sd).obj /\ B IN (AGraphs SIG Sd).obj /\ Cc IN (AGraphs SIG Sd).obj` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qspecl_then [`SIG`,`Sd`] mp_tac fagt_8_12_aux_cat >>
  REWRITE_TAC [fagt_2_10_def] >> strip_tac >>
  first_x_assum (qspecl_then [`A`,`B`,`Cc`,`g`,`f`] mp_tac) >> asm_rewrite_tac[]
QED

(* aux for 9.9: the gluing condition yields the pushout in AGraphs_ATG, with f in M *)
Theorem fagt_9_9_aux_7:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (Kc : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
     tK L tL R G tG l r m D tD.
    gluing_condition_AGraphs SIG Sd L Kc R G l r m /\
    is_M_typed_mor SIG Sd zc TG Kc tK L tL l /\
    is_typed_attr_gmor SIG Sd zc TG L tL G tG m /\
    D = ctx_ag Kc L G l m /\
    tD = (AGraphs SIG Sd).comp D G (TG, final_alg_on zc SIG) tG (ctx_f_ag D) ==>
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((Kc,tK),(L,tL),(D,tD),(G,tG))
      (((Kc,tK),(l,(L,tL))), ((Kc,tK),(ctx_k_ag Kc l m,(D,tD))))
      (((D,tD),(ctx_f_ag D,(G,tG))), ((L,tL),(m,(G,tG)))) /\
    is_M_typed_mor SIG Sd zc TG D tD G tG (ctx_f_ag D)
Proof
  rpt gen_tac >> strip_tac >>
  `is_M_attr_mor SIG Sd Kc L l /\ is_typed_attr_gmor SIG Sd zc TG Kc tK L tL l` by
    fs[fagt_8_10_typed_def] >>
  `apo Kc L D l (ctx_k_ag Kc l m) G (ctx_f_ag D) m` by
    (asm_rewrite_tac[] >> irule fagt_9_9_aux_6 >> metis_tac[]) >>
  `D IN (AGraphs SIG Sd).obj /\ ctx_k_ag Kc l m IN (AGraphs SIG Sd).hom Kc D` by
    metis_tac[fagt_9_9_aux_5] >>
  `ctx_f_ag D IN (AGraphs SIG Sd).hom D G /\ is_M_attr_mor SIG Sd D G (ctx_f_ag D)` by
    metis_tac[fagt_8_12_aux_fhom] >>
  `(AGraphs SIG Sd).comp Kc D G (ctx_f_ag D) (ctx_k_ag Kc l m) =
   (AGraphs SIG Sd).comp Kc L G m l` by metis_tac[fagt_8_12_aux_comm] >>
  qpat_x_assum `D = _` kall_tac >>
  qabbrev_tac `T0 = (TG, final_alg_on zc SIG)` >>
  `is_attr_type_graph SIG Sd zc TG /\ T0 IN (AGraphs SIG Sd).obj /\
   Kc IN (AGraphs SIG Sd).obj /\ L IN (AGraphs SIG Sd).obj /\ G IN (AGraphs SIG Sd).obj /\
   l IN (AGraphs SIG Sd).hom Kc L /\ m IN (AGraphs SIG Sd).hom L G /\
   tK IN (AGraphs SIG Sd).hom Kc T0 /\ tL IN (AGraphs SIG Sd).hom L T0 /\
   tG IN (AGraphs SIG Sd).hom G T0 /\
   (AGraphs SIG Sd).comp L G T0 tG m = tL /\
   (AGraphs SIG Sd).comp Kc L T0 tL l = tK` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def, Abbr `T0`] >> simp[fagt_8_6_def]) >>
  `tD IN (AGraphs SIG Sd).hom D T0` by
    (qpat_assum `tD = _` SUBST1_TAC >>
     irule fagt_9_9_aux_10 >> asm_rewrite_tac[]) >>
  `(AGraphs SIG Sd).comp Kc D T0 tD (ctx_k_ag Kc l m) = tK` by
    (`(AGraphs SIG Sd).comp Kc D T0 ((AGraphs SIG Sd).comp D G T0 tG (ctx_f_ag D)) (ctx_k_ag Kc l m) =
      (AGraphs SIG Sd).comp Kc G T0 tG ((AGraphs SIG Sd).comp Kc D G (ctx_f_ag D) (ctx_k_ag Kc l m))` by
       (irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]) >>
     `(AGraphs SIG Sd).comp Kc L T0 ((AGraphs SIG Sd).comp L G T0 tG m) l =
      (AGraphs SIG Sd).comp Kc G T0 tG ((AGraphs SIG Sd).comp Kc L G m l)` by
       (irule fagt_8_11_c1_aux_comp_assoc >> asm_rewrite_tac[]) >>
     qpat_assum `tD = _` SUBST1_TAC >>
     qpat_x_assum `_ = tK` (SUBST1_TAC o SYM) >>
     qpat_x_assum `_ = tL` (SUBST1_TAC o SYM) >>
     asm_rewrite_tac[]) >>
  `is_typed_attr_graph SIG Sd zc TG D tD /\ is_typed_attr_graph SIG Sd zc TG G tG /\
   is_typed_attr_graph SIG Sd zc TG Kc tK` by
    (fs[fagt_8_7_mor_def, fagt_8_7_def, Abbr `T0`]) >>
  `is_typed_attr_gmor SIG Sd zc TG Kc tK D tD (ctx_k_ag Kc l m) /\
   is_typed_attr_gmor SIG Sd zc TG D tD G tG (ctx_f_ag D)` by
    (REWRITE_TAC [fagt_8_7_mor_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     fs[Abbr `T0`]) >>
  conj_tac
  >- (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Kc`,`tK`,`L`,`tL`,`D`,`tD`,`l`,`ctx_k_ag Kc l m`,
                   `G`,`ctx_f_ag D`,`m`] mp_tac fagt_8_12_aux_typed >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (mp_tac o CONJUNCT2) >> disch_then irule >>
      fs[Abbr `T0`])
  >> asm_rewrite_tac[fagt_8_10_typed_def]
QED

(* aux for 9.9: a pushout along l in M gives the gluing condition *)
Theorem fagt_9_9_aux_8:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (Kc : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg)
     tK L tL R G tG l r m D tD k f.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_M_typed_mor SIG Sd zc TG Kc tK L tL l /\
    R IN (AGraphs SIG Sd).obj /\ r IN (AGraphs SIG Sd).hom Kc R /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) ((Kc,tK),(L,tL),(D,tD),(G,tG))
      (((Kc,tK),(l,(L,tL))), ((Kc,tK),(k,(D,tD))))
      (((D,tD),(f,(G,tG))), ((L,tL),(m,(G,tG)))) ==>
    gluing_condition_AGraphs SIG Sd L Kc R G l r m
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout (AGraphs SIG Sd) (Kc,L,D,G) (l,k) (f,m)` by
    (irule fagt_4_11_c10_aux_28 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_M_attr_mor SIG Sd Kc L l` by fs[fagt_8_10_typed_def] >>
  `bc_cand L G m (bc_img Kc L l)` by
    (irule fagt_10_7_aux_cand >> asm_rewrite_tac[] >> metis_tac[]) >>
  `Kc IN (AGraphs SIG Sd).obj /\ L IN (AGraphs SIG Sd).obj /\ G IN (AGraphs SIG Sd).obj /\
   l IN (AGraphs SIG Sd).hom Kc L /\ m IN (AGraphs SIG Sd).hom L G` by
    fs[fagt_A_17_def] >>
  asm_rewrite_tac[fagt_9_8_def] >>
  pop_assum kall_tac >> pop_assum kall_tac >>
  qpat_x_assum `bc_cand _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  simp[bc_cand_def, bc_img_def, bc_vstar_def, bc_estar_def, bc_nstar_def, bc_astar_def,
       SUBSET_DEF, ip_vg_def, ip_eg_def, ip_ena_def, ip_eea_def,
       dp_vg_def, dp_eg_def, gp_vg_def, gp_eg_def, gp_ena_def, gp_eea_def] >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 9.9: pushout complements along M are unique up to isomorphism *)
Theorem fagt_9_9_aux_9:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Kt Lt G D k f D' k' f' lt mt.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    is_attr_type_graph SIG Sd zc TG /\ lt IN atg_M SIG Sd zc TG /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (Kt,Lt,D,G) (lt,k) (f,mt) /\
    is_pushout (AGraphs_ATG SIG Sd zc TG) (Kt,Lt,D',G) (lt,k') (f',mt) ==>
    ?i. iso (AGraphs_ATG SIG Sd zc TG) D D' i /\
        (AGraphs_ATG SIG Sd zc TG).comp Kt D D' i k = k' /\
        (AGraphs_ATG SIG Sd zc TG).comp D D' G f' i = f
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (REWRITE_TAC [fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
     REWRITE_TAC [fagt_8_12_aux_cat] >> fs[fagt_8_7_atg_def, fagt_8_6_def]) >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)` by
    (irule fagt_5_29_aux_adh_weak >> irule fagt_4_11_c5 >> asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`atg_M SIG Sd zc TG`,`Kt`,`Lt`,`D`,`D'`,`G`,
               `lt`,`k`,`mt`,`f`,`k'`,`f'`] mp_tac (cj 4 fagt_4_26) >>
  impl_tac >- (asm_rewrite_tac[] >> fs[fagt_A_17_def]) >>
  disch_then ACCEPT_TAC
QED

(* Fact 9.9 p189 l16 | deps: Def 9.1, Def 9.8, Def 8.10, Fact 8.12, Fact 3.11, Claim 4.11-c5, Thm 4.26 | proof: book *)
Theorem fagt_9_9:
  (!(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G m.
     is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
     (((GL,Ad),tL),(m,G)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) G ==>
     gluing_condition_AGraphs_ATG SIG Sd zc TG
       ((GL,Ad),tL) ((GK,Ad),tK) ((GR,Ad),tR) G
       (((GK,Ad),tK),(l,((GL,Ad),tL))) (((GK,Ad),tK),(r,((GR,Ad),tR)))
       (((GL,Ad),tL),(m,G)) ==>
     ?D k f.
       is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D,G)
         ((((GK,Ad),tK),(l,((GL,Ad),tL))), k) (f, (((GL,Ad),tL),(m,G))) /\
       f IN agraphs_atg_M SIG Sd zc TG) /\
  (INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
   INFINITE univ(:'ena) /\ INFINITE univ(:'eea) ==>
   !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G m.
     is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
     (((GL,Ad),tL),(m,G)) IN (AGraphs_ATG SIG Sd zc TG).hom ((GL,Ad),tL) G ==>
     (?D k f.
        is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D,G)
          ((((GK,Ad),tK),(l,((GL,Ad),tL))), k) (f, (((GL,Ad),tL),(m,G)))) ==>
     gluing_condition_AGraphs_ATG SIG Sd zc TG
       ((GL,Ad),tL) ((GK,Ad),tK) ((GR,Ad),tR) G
       (((GK,Ad),tK),(l,((GL,Ad),tL))) (((GK,Ad),tK),(r,((GR,Ad),tR)))
       (((GL,Ad),tL),(m,G))) /\
  (INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
   INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
   !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad
     GL tL GK tK GR tR l r G m D k f D' k' f'.
     is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r /\
     is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D,G)
       ((((GK,Ad),tK),(l,((GL,Ad),tL))), k) (f, (((GL,Ad),tL),(m,G))) /\
     is_pushout (AGraphs_ATG SIG Sd zc TG) (((GK,Ad),tK),((GL,Ad),tL),D',G)
       ((((GK,Ad),tK),(l,((GL,Ad),tL))), k') (f', (((GL,Ad),tL),(m,G))) ==>
     ?i. iso (AGraphs_ATG SIG Sd zc TG) D D' i /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GK,Ad),tK) D D' i k = k' /\
         (AGraphs_ATG SIG Sd zc TG).comp D D' G f' i = f)
Proof
  rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      `?G0 tG. G = (G0,tG)` by metis_tac[pairTheory.pair_CASES] >>
      BasicProvers.VAR_EQ_TAC >>
      `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l` by fs[fagt_9_1_def] >>
      `INJ zc SIG.sorts UNIV` by
        fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
      `is_typed_attr_gmor SIG Sd zc TG (GL,Ad) tL G0 tG m` by
        (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _` mp_tac >>
         simp[fagt_4_11_c8_aux_hom]) >>
      `gluing_condition_AGraphs SIG Sd (GL,Ad) (GK,Ad) (GR,Ad) G0 l r m` by
        fs[fagt_9_8_atg_def] >>
      qabbrev_tac `D0 = ctx_ag (GK,Ad) (GL,Ad) G0 l m` >>
      qabbrev_tac `tD = (AGraphs SIG Sd).comp D0 G0 (TG, final_alg_on zc SIG) tG (ctx_f_ag D0)` >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`(GK,Ad)`,`tK`,`(GL,Ad)`,`tL`,`(GR,Ad)`,`G0`,`tG`,
                   `l`,`r`,`m`,`D0`,`tD`] mp_tac fagt_9_9_aux_7 >>
      impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `tD`, Abbr `D0`]) >> strip_tac >>
      qexistsl_tac [`(D0,tD)`,`(((GK,Ad),tK),(ctx_k_ag (GK,Ad) l m,(D0,tD)))`,
                    `((D0,tD),(ctx_f_ag D0,(G0,tG)))`] >>
      asm_rewrite_tac[fagt_8_16_aux_10, fagt_4_11_c8_aux_memM])
  >- (strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
      `?G0 tG. G = (G0,tG)` by metis_tac[pairTheory.pair_CASES] >>
      `?D0 tD. D = (D0,tD)` by metis_tac[pairTheory.pair_CASES] >>
      rpt BasicProvers.VAR_EQ_TAC >>
      `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l /\
       is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r` by fs[fagt_9_1_def] >>
      `INJ zc SIG.sorts UNIV` by
        fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_7_atg_def] >>
      `(GR,Ad) IN (AGraphs SIG Sd).obj /\ r IN (AGraphs SIG Sd).hom (GK,Ad) (GR,Ad)` by
        (fs[fagt_8_10_typed_def, fagt_8_10_def] >>
         fs[fagt_8_6_def, fagt_8_4_mor_def]) >>
      `k IN (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) (D0,tD) /\
       f IN (AGraphs_ATG SIG Sd zc TG).hom (D0,tD) (G0,tG)` by fs[fagt_A_17_def] >>
      qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `k IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
      qpat_assum `INJ zc _ _` (fn hz => qpat_x_assum `f IN _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom hz])) >>
      rpt BasicProvers.VAR_EQ_TAC >>
      simp[fagt_9_8_atg_def] >>
      irule fagt_9_9_aux_8 >> asm_rewrite_tac[] >> metis_tac[])
  >> strip_tac >> rpt gen_tac >> strip_tac >>
  irule fagt_9_9_aux_9 >> asm_rewrite_tac[] >>
  `is_M_typed_mor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l` by fs[fagt_9_1_def] >>
  conj_tac
  >- fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def]
  >> qexistsl_tac [`((GL,Ad),tL)`,`(((GK,Ad),tK),(l,((GL,Ad),tL)))`,
                   `(((GL,Ad),tL),(m,G))`] >>
  asm_rewrite_tac[fagt_4_11_c8_aux_memM]
QED
