Theory agraph10_16c2b

Ancestors agraph10_16c2a agraph10_16c3a agraph9_15c1 agraph9_13c2 agraph9_4 agraph9_2 agraph9_1 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph10_7 case13_13 agraph4_11c10b agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 graph2_3 graph2_2 algB_16 algB_15 algB_14 algB_11on algB_8 algB_7 algB_1 catA_1b catA_1 relation alist list pred_set pair

(* aux for 10.16-c2: the facts go back along injective morphisms keeping types *)
Theorem fagt_10_16_c2_aux_b_eg:
  !Q G f t t'.
    wf_egraph Q /\ is_egmor Q G f /\
    INJ f.fVG Q.VG G.VG /\ INJ f.fEG Q.EG G.EG /\ INJ f.fENA Q.ENA G.ENA /\ INJ f.fEEA Q.EEA G.EEA /\
    (!e. e IN Q.EG ==> t'.fEG (f.fEG e) = t.fEG e) /\
    (!e. e IN Q.ENA ==> t'.fENA (f.fENA e) = t.fENA e) /\
    c1016_inv G t' ==> c1016_inv Q t
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o GSYM o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  rpt (qpat_x_assum `!v. v NOTIN _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `!v. ARB = _ <=> _` kall_tac) >>
  qpat_x_assum `c1016_inv _ _` (strip_assume_tac o REWRITE_RULE [c1016_inv_def]) >>
  REWRITE_TAC[c1016_inv_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`f.fEG e1 = f.fEG e2` by (qpat_x_assum `!e1 e2. _ /\ _ /\ _ /\ _ /\ G.targetG _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEG e1 = f.fEG e2` by (qpat_x_assum `!e1 e2. _ /\ _ /\ _ /\ _ /\ G.sourceG _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fENA a1 = f.fENA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ _ /\ G.sourceNA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEEA a1 = f.fEEA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceEA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >> `f.fEEA a1 = f.fEEA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceG _ = _ /\ _ ==> _` irule >> metis_tac[]) >> metis_tac[]
QED

(* aux for 10.16-c2: a typed morphism as an E-graph morphism that keeps types *)
Theorem fagt_10_16_c2_aux_b_mor:
  !Q0 Q1 tQ G0 G1 tG m.
    m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((Q0,Q1),tQ) ((G0,G1),tG) ==>
    ?f. m = (((Q0,Q1),tQ),(f,((G0,G1),tG))) /\
        wf_egraph Q0 /\ wf_egraph G0 /\ is_egmor Q0 G0 (FST f) /\ is_hom mm_sig Q1 G1 (SND f) /\
        is_egmor Q0 mm_TG (FST tQ) /\ is_egmor G0 mm_TG (FST tG) /\
        is_attr_graph mm_sig mm_SD Q0 Q1 /\ is_attr_graph mm_sig mm_SD G0 G1 /\
        is_hom mm_sig Q1 (final_alg_on I mm_sig) (SND tQ) /\
        (!s x. s IN mm_SD /\ x IN Q1.carrier s ==> (FST f).fVD x = SND f s x) /\
        (!s x. s IN mm_SD /\ x IN Q1.carrier s ==> (FST tQ).fVD x = SND tQ s x) /\
        (!e. e IN Q0.EG ==> (FST tG).fEG ((FST f).fEG e) = (FST tQ).fEG e) /\
        (!e. e IN Q0.ENA ==> (FST tG).fENA ((FST f).fENA e) = (FST tQ).fENA e)
Proof
  rpt strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  qpat_x_assum `m IN _.hom _ _` (strip_assume_tac o REWRITE_RULE [MATCH_MP fagt_4_11_c8_aux_hom (ASSUME ``INJ (I : mm_el -> mm_el) mm_sig.sorts UNIV``)]) >>
  fs[fagt_8_7_mor_def, fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  gvs[egmor_comp_def]
QED

(* aux for 10.16-c2: a graph with an M'_2-morphism into a graph with the facts has the facts *)
Theorem fagt_10_16_c2_aux_b_sub:
  !Q G m. m IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom Q G /\ m IN agM2 mm_sig mm_SD I mm_TG /\
          c1016_inv (FST (FST G)) (FST (SND G)) ==>
          c1016_inv (FST (FST Q)) (FST (SND Q))
Proof
  rpt gen_tac >> `?Q0 Q1 tQ. Q = ((Q0,Q1),tQ)` by metis_tac[pair_CASES] >>
  `?G0 G1 tG. G = ((G0,G1),tG)` by metis_tac[pair_CASES] >> strip_tac >>
  gvs[] >> drule fagt_10_16_c2_aux_b_mor >> strip_tac >>
  irule fagt_10_16_c2_aux_b_eg >> gvs[agM2_def] >> metis_tac[]
QED

(* aux for 10.16-c2: the number of a data value *)
Definition c1016b_num_def:
  c1016b_num x = (case x of MM_val (V_nat n) => n | _ => 0n)
End

(* aux for 10.16-c2: the inductive facts: uniqueness of edges and attributes, distinct orders per Method, bounded by noOfPars, for the values v *)
Definition c1016b_ci_def:
  c1016b_ci (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
            (v : mm_el -> num) <=>
    (!e1 e2. e1 IN g.EG /\ e2 IN g.EG /\ t.fEG e1 = MM_eg T_param /\ t.fEG e2 = MM_eg T_param /\
             g.targetG e1 = g.targetG e2 ==> e1 = e2) /\
    (!e1 e2. e1 IN g.EG /\ e2 IN g.EG /\ t.fEG e1 = MM_eg T_type /\ t.fEG e2 = MM_eg T_type /\
             g.sourceG e1 = g.sourceG e2 ==> e1 = e2) /\
    (!a1 a2. a1 IN g.ENA /\ a2 IN g.ENA /\ t.fENA a1 = t.fENA a2 /\
             g.sourceNA a1 = g.sourceNA a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN g.EEA /\ a2 IN g.EEA /\ g.sourceEA a1 = g.sourceEA a2 ==> a1 = a2) /\
    (!a1 a2. a1 IN g.EEA /\ a2 IN g.EEA /\
             g.sourceG (g.sourceEA a1) = g.sourceG (g.sourceEA a2) /\
             v (g.targetEA a1) = v (g.targetEA a2) ==> a1 = a2) /\
    (!a b. a IN g.ENA /\ b IN g.EEA /\ t.fENA a = MM_ena T_noOfPars /\
           g.sourceG (g.sourceEA b) = g.sourceNA a ==> v (g.targetEA b) <= v (g.targetNA a))
End

(* aux for 10.16-c2: an injective map of graphs keeping types and values *)
Definition c1016b_mor_def:
  c1016b_mor (d : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
             (dt : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) (dv : mm_el -> num)
             (g : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
             (t : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) (v : mm_el -> num)
             (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    (!e. e IN d.EG ==> d.sourceG e IN d.VG /\ d.targetG e IN d.VG /\ f.fEG e IN g.EG /\
         g.sourceG (f.fEG e) = f.fVG (d.sourceG e) /\ g.targetG (f.fEG e) = f.fVG (d.targetG e) /\
         t.fEG (f.fEG e) = dt.fEG e) /\
    (!a. a IN d.ENA ==> d.sourceNA a IN d.VG /\ f.fENA a IN g.ENA /\
         g.sourceNA (f.fENA a) = f.fVG (d.sourceNA a) /\ t.fENA (f.fENA a) = dt.fENA a) /\
    (!a. a IN d.ENA /\ dt.fENA a = MM_ena T_noOfPars ==>
         v (g.targetNA (f.fENA a)) = dv (d.targetNA a)) /\
    (!b. b IN d.EEA ==> d.sourceEA b IN d.EG /\ f.fEEA b IN g.EEA /\
         g.sourceEA (f.fEEA b) = f.fEG (d.sourceEA b) /\
         v (g.targetEA (f.fEEA b)) = dv (d.targetEA b))
End

(* aux for 10.16-c2: injectivity on the graph items *)
Definition c1016b_inj_def:
  c1016b_inj (d : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
             (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    (!x y. x IN d.VG /\ y IN d.VG /\ f.fVG x = f.fVG y ==> x = y) /\
    (!x y. x IN d.EG /\ y IN d.EG /\ f.fEG x = f.fEG y ==> x = y) /\
    (!x y. x IN d.ENA /\ y IN d.ENA /\ f.fENA x = f.fENA y ==> x = y) /\
    (!x y. x IN d.EEA /\ y IN d.EEA /\ f.fEEA x = f.fEEA y ==> x = y)
End

(* aux for 10.16-c2: the inductive facts go back along injective maps *)
Theorem fagt_10_16_c2_aux_b_pull:
  !d dt dv g t v f.
    c1016b_mor d dt dv g t v f /\ c1016b_inj d f /\ c1016b_ci g t v ==> c1016b_ci d dt dv
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_mor_def]) >>
  qpat_x_assum `c1016b_inj _ _` (strip_assume_tac o REWRITE_RULE [c1016b_inj_def]) >>
  qpat_x_assum `c1016b_ci _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_ci_def]) >>
  REWRITE_TAC[c1016b_ci_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`f.fEG e1 = f.fEG e2` by (qpat_x_assum `!e1 e2. _ /\ _ /\ _ /\ _ /\ g.targetG _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEG e1 = f.fEG e2` by (qpat_x_assum `!e1 e2. _ /\ _ /\ _ /\ _ /\ g.sourceG _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fENA a1 = f.fENA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ _ /\ g.sourceNA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEEA a1 = f.fEEA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ g.sourceEA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEEA a1 = f.fEEA a2` by (qpat_x_assum `!a1 a2. _ /\ _ /\ g.sourceG _ = _ /\ _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >> qpat_x_assum `!a b. _ ==> _ <= _` (qspecl_then [`f.fENA a`,`f.fEEA b`] mp_tac) >> metis_tac[]
QED

(* aux for 10.16-c2: G is D with the items of X outside K added *)
Definition c1016b_sp_def:
  c1016b_sp (X : mm_el set) KK D G (n : mm_el -> mm_el) (k : mm_el -> mm_el) (f : mm_el -> mm_el) <=>
    (!d. d IN D ==> f d IN G) /\ (!x. x IN X ==> n x IN G) /\
    (!x. x IN KK ==> k x IN D /\ f (k x) = n x) /\
    (!z. z IN G ==> (?d. d IN D /\ f d = z) \/ (?x. x IN X /\ x NOTIN KK /\ n x = z)) /\
    (!d x. d IN D /\ x IN X /\ x NOTIN KK ==> f d <> n x /\ n x <> f d) /\
    (!x y. x IN X /\ y IN X /\ n x = n y ==> x = y \/ x IN KK /\ y IN KK)
End

(* aux for 10.16-c2: a set pushout along an inclusion KK -> X adds the items of X outside KK *)
Theorem fagt_10_16_c2_aux_b_sp:
  !KK X D G i k f n.
    spo KK X D i k G f n /\ (!x. x IN KK ==> x IN X /\ i x = x /\ k x IN D) ==>
    c1016b_sp X KK D G n k f
Proof
  rpt strip_tac >>
  `!x. x IN KK ==> f (k x) = n x` by metis_tac[spo_comm] >>
  `?kB kC. (!b : mm_el. kB b = if b IN KK then NONE else SOME b) /\ (!c : mm_el. kC c = (NONE : mm_el option))` by
    (qexistsl_tac [`\b. if b IN KK then NONE else SOME b`,`\c. NONE`] >> simp[]) >>
  `!a. a IN KK ==> kB (i a) = kC (k a)` by simp[] >>
  `!b. b IN X ==> po_med X D G f n kC kB (n b) = kB b` by metis_tac[spo_med_INL] >>
  `!c. c IN D ==> po_med X D G f n kC kB (f c) = kC c` by metis_tac[spo_med_INR] >>
  qpat_x_assum `spo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
  REWRITE_TAC[c1016b_sp_def] >> rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >> `kC d <> kB x` by simp[] >> metis_tac[])
  >> rpt strip_tac >> `kB x = kB y` by metis_tac[] >>
  Cases_on `x IN KK` >> Cases_on `y IN KK` >> gvs[]
QED

(* aux for 10.16-c2: one half of a step: G is D with the items of X outside K added, for typed graphs with values *)
Definition c1016b_st_def:
  c1016b_st X xt xv Kg D dt dv G gt gv
      (n : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
      (k : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor)
      (f : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    c1016b_mor D dt dv G gt gv f /\ c1016b_inj D f /\ c1016b_mor X xt xv G gt gv n /\
    c1016b_sp X.VG (Kg : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph).VG D.VG G.VG n.fVG k.fVG f.fVG /\
    c1016b_sp X.EG Kg.EG D.EG G.EG n.fEG k.fEG f.fEG /\
    c1016b_sp X.ENA Kg.ENA D.ENA G.ENA n.fENA k.fENA f.fENA /\
    c1016b_sp X.EEA Kg.EEA D.EEA G.EEA n.fEEA k.fEEA f.fEEA
End

(* aux for 10.16-c2: how old and new items meet in G *)
Theorem fagt_10_16_c2_aux_b_spu:
  !X KK D G n k f.
    c1016b_sp X KK D G n k f ==> (!x y. x IN D /\ y IN D /\ f x = f y ==> x = y) ==>
    (!d x. d IN D /\ x IN X /\ f d = n x ==> x IN KK /\ d = k x) /\
    (!d x. d IN D /\ x IN X /\ n x = f d ==> x IN KK /\ d = k x) /\
    (!x y. x IN X /\ y IN X /\ n x = n y ==> x = y \/ x IN KK /\ y IN KK) /\
    (!z. z IN G ==> (?d. z = f d /\ d IN D) \/ (?x. z = n x /\ x IN X /\ x NOTIN KK))
Proof
  REWRITE_TAC[c1016b_sp_def] >> rpt gen_tac >> ntac 2 strip_tac >> rpt conj_tac >> metis_tac[]
QED

(* aux for 10.16-c2: tactics that split facts and drop the assumptions on some kinds of items *)
val c1016b_split = map (SIMP_RULE bool_ss []) o CONJUNCTS o SIMP_RULE bool_ss [IMP_CONJ_THM, FORALL_AND_THM];
fun c1016b_drop cs =
  POP_ASSUM_LIST (fn l => MAP_EVERY ASSUME_TAC (rev (filter (fn th =>
    not (can (find_term (fn t => is_const t andalso
      List.exists (fn c => (String.isSuffix ("_" ^ c) (#1 (dest_const t)) orelse String.isSuffix ("." ^ c) (#1 (dest_const t)))) cs)) (concl th))) l)));

(* aux for 10.16-c2: tactic that moves the equations on G to X and D along the packed morphisms *)
val c1016b_push =
  rpt (qpat_x_assum `_ = _` mp_tac) >>
  ASSUM_LIST (fn l =>
    let val (ms,rest) = partition (fn th => same_const (#1 (strip_comb (concl th))) ``c1016b_mor`` handle HOL_ERR _ => false) l
        val mors = List.concat (map (c1016b_split o REWRITE_RULE [c1016b_mor_def]) ms)
        val ground = filter (not o is_forall o concl) rest
        val mems = filter (fn th => same_const (#1 (strip_comb (#2 (dest_imp (#2 (strip_forall (concl th))))))) ``$IN`` handle HOL_ERR _ => false) mors
    in simp_tac bool_ss (mors @ ground) >> MAP_EVERY assume_tac mems end);

(* aux for 10.16-c2: the facts after adding the items of X outside K to D, from conditions on the new items *)
Theorem fagt_10_16_c2_aux_b_ext:
  !X xt xv Kg D dt dv G gt gv n k f.
    c1016b_st X xt xv Kg D dt dv G gt gv n k f /\ c1016b_ci D dt dv /\
    (!x y. x IN X.EG /\ x NOTIN Kg.EG /\ y IN X.EG /\ y NOTIN Kg.EG /\
           xt.fEG x = MM_eg T_param /\ xt.fEG y = MM_eg T_param ==>
           X.targetG x NOTIN Kg.VG /\ (X.targetG x = X.targetG y ==> x = y)) /\
    (!x y. x IN X.EG /\ x NOTIN Kg.EG /\ y IN X.EG /\ y NOTIN Kg.EG /\
           xt.fEG x = MM_eg T_type /\ xt.fEG y = MM_eg T_type ==>
           X.sourceG x NOTIN Kg.VG /\ (X.sourceG x = X.sourceG y ==> x = y)) /\
    (!x y. x IN X.ENA /\ x NOTIN Kg.ENA /\ y IN X.ENA /\ y NOTIN Kg.ENA /\
           xt.fENA x = xt.fENA y ==> x = y) /\
    (!x a. x IN X.ENA /\ x NOTIN Kg.ENA /\ a IN D.ENA /\ dt.fENA a = xt.fENA x /\
           X.sourceNA x IN Kg.VG /\ D.sourceNA a = k.fVG (X.sourceNA x) ==> F) /\
    (!x y. x IN X.EEA /\ x NOTIN Kg.EEA /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           n.fEG (X.sourceEA x) = n.fEG (X.sourceEA y) ==> x = y) /\
    (!x b. x IN X.EEA /\ x NOTIN Kg.EEA /\ b IN D.EEA /\
           X.sourceEA x IN Kg.EG /\ D.sourceEA b = k.fEG (X.sourceEA x) ==> F) /\
    (!x y. x IN X.EEA /\ x NOTIN Kg.EEA /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           xv (X.targetEA x) = xv (X.targetEA y) ==> x = y) /\
    (!x b. x IN X.EEA /\ x NOTIN Kg.EEA /\ b IN D.EEA /\ X.sourceG (X.sourceEA x) IN Kg.VG /\
           D.sourceG (D.sourceEA b) = k.fVG (X.sourceG (X.sourceEA x)) /\
           dv (D.targetEA b) = xv (X.targetEA x) ==> F) /\
    (!x y. x IN X.ENA /\ x NOTIN Kg.ENA /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           xt.fENA x = MM_ena T_noOfPars ==> xv (X.targetEA y) <= xv (X.targetNA x)) /\
    (!x b. x IN X.ENA /\ x NOTIN Kg.ENA /\ b IN D.EEA /\ xt.fENA x = MM_ena T_noOfPars /\
           X.sourceNA x IN Kg.VG /\ D.sourceG (D.sourceEA b) = k.fVG (X.sourceNA x) ==>
           dv (D.targetEA b) <= xv (X.targetNA x)) /\
    (!a y. a IN D.ENA /\ dt.fENA a = MM_ena T_noOfPars /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           X.sourceG (X.sourceEA y) IN Kg.VG /\
           D.sourceNA a = k.fVG (X.sourceG (X.sourceEA y)) ==>
           xv (X.targetEA y) <= dv (D.targetNA a)) ==>
    c1016b_ci G gt gv
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `c1016b_st _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_st_def]) >>
  qpat_x_assum `c1016b_inj _ _` (strip_assume_tac o REWRITE_RULE [c1016b_inj_def]) >>
  rpt (qpat_x_assum `c1016b_sp _ _ _ _ _ _ _` (mp_tac o MATCH_MP fagt_10_16_c2_aux_b_spu)) >>
  ntac 4 (disch_then (fn th => first_assum (strip_assume_tac o MATCH_MP th))) >>
  qpat_x_assum `c1016b_ci _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_ci_def]) >>
  REWRITE_TAC[c1016b_ci_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`(?d. e1 = f.fEG d /\ d IN D.EG) \/ (?x. e1 = n.fEG x /\ x IN X.EG /\ x NOTIN Kg.EG)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. e2 = f.fEG d /\ d IN D.EG) \/ (?x. e2 = n.fEG x /\ x IN X.EG /\ x NOTIN Kg.EG)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["ENA","EEA","sourceG"] >> metis_tac[])
  >- (`(?d. e1 = f.fEG d /\ d IN D.EG) \/ (?x. e1 = n.fEG x /\ x IN X.EG /\ x NOTIN Kg.EG)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. e2 = f.fEG d /\ d IN D.EG) \/ (?x. e2 = n.fEG x /\ x IN X.EG /\ x NOTIN Kg.EG)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["ENA","EEA","targetG"] >> metis_tac[])
  >- (`(?d. a1 = f.fENA d /\ d IN D.ENA) \/ (?x. a1 = n.fENA x /\ x IN X.ENA /\ x NOTIN Kg.ENA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. a2 = f.fENA d /\ d IN D.ENA) \/ (?x. a2 = n.fENA x /\ x IN X.ENA /\ x NOTIN Kg.ENA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["EG","EEA"] >> metis_tac[])
  >- (`(?d. a1 = f.fEEA d /\ d IN D.EEA) \/ (?x. a1 = n.fEEA x /\ x IN X.EEA /\ x NOTIN Kg.EEA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. a2 = f.fEEA d /\ d IN D.EEA) \/ (?x. a2 = n.fEEA x /\ x IN X.EEA /\ x NOTIN Kg.EEA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["ENA","VG","targetEA"] >> metis_tac[])
  >- (`(?d. a1 = f.fEEA d /\ d IN D.EEA) \/ (?x. a1 = n.fEEA x /\ x IN X.EEA /\ x NOTIN Kg.EEA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. a2 = f.fEEA d /\ d IN D.EEA) \/ (?x. a2 = n.fEEA x /\ x IN X.EEA /\ x NOTIN Kg.EEA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["ENA","targetG","fEG","fEEA"] >> metis_tac[])
  >> `(?d. a = f.fENA d /\ d IN D.ENA) \/ (?x. a = n.fENA x /\ x IN X.ENA /\ x NOTIN Kg.ENA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  `(?d. b = f.fEEA d /\ d IN D.EEA) \/ (?x. b = n.fEEA x /\ x IN X.EEA /\ x NOTIN Kg.EEA)` by metis_tac[] >>
  BasicProvers.VAR_EQ_TAC >>
  c1016b_push >> c1016b_drop ["targetG","fEG","fEEA"] >> metis_tac[]
QED

(* aux for 10.16-c2: an item of D is not a deleted item of G *)
Theorem fagt_10_16_c2_aux_b_del:
  !X xt xv Kg D dt dv G gt gv m k f.
    c1016b_st X xt xv Kg D dt dv G gt gv m k f /\ c1016b_ci G gt gv ==>
    c1016b_ci D dt dv /\
    (!x a. x IN X.ENA /\ x NOTIN Kg.ENA /\ a IN D.ENA /\ dt.fENA a = xt.fENA x /\
           X.sourceNA x IN Kg.VG /\ D.sourceNA a = k.fVG (X.sourceNA x) ==> F) /\
    (!x b. x IN X.EEA /\ x NOTIN Kg.EEA /\ b IN D.EEA /\
           X.sourceEA x IN Kg.EG /\ D.sourceEA b = k.fEG (X.sourceEA x) ==> F) /\
    (!x b. x IN X.EEA /\ x NOTIN Kg.EEA /\ b IN D.EEA /\ X.sourceG (X.sourceEA x) IN Kg.VG /\
           D.sourceG (D.sourceEA b) = k.fVG (X.sourceG (X.sourceEA x)) /\
           dv (D.targetEA b) = xv (X.targetEA x) ==> F) /\
    (!x y. x IN X.EEA /\ x NOTIN Kg.EEA /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           m.fEG (X.sourceEA x) = m.fEG (X.sourceEA y) ==> x = y) /\
    (!x y. x IN X.EEA /\ x NOTIN Kg.EEA /\ y IN X.EEA /\ y NOTIN Kg.EEA /\
           X.sourceG (X.sourceEA x) = X.sourceG (X.sourceEA y) /\
           xv (X.targetEA x) = xv (X.targetEA y) ==> x = y) /\
    (!x b. x IN X.ENA /\ b IN D.EEA /\ xt.fENA x = MM_ena T_noOfPars /\
           X.sourceNA x IN Kg.VG /\ D.sourceG (D.sourceEA b) = k.fVG (X.sourceNA x) ==>
           dv (D.targetEA b) <= xv (X.targetNA x)) /\
    (!a y. a IN D.ENA /\ dt.fENA a = MM_ena T_noOfPars /\ y IN X.EEA /\
           X.sourceG (X.sourceEA y) IN Kg.VG /\
           D.sourceNA a = k.fVG (X.sourceG (X.sourceEA y)) ==>
           xv (X.targetEA y) <= dv (D.targetNA a)) /\
    (!x. x IN Kg.EG ==> m.fEG x = f.fEG (k.fEG x))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `c1016b_st _ _ _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_st_def]) >>
  conj_tac >- (irule fagt_10_16_c2_aux_b_pull >> metis_tac[]) >>
  rpt (qpat_x_assum `c1016b_sp _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_sp_def])) >>
  rpt (qpat_x_assum `c1016b_mor _ _ _ _ _ _ _` (MAP_EVERY assume_tac o c1016b_split o REWRITE_RULE [c1016b_mor_def])) >>
  qpat_x_assum `c1016b_inj _ _` kall_tac >>
  qpat_x_assum `c1016b_ci _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_ci_def]) >>
  rpt (qpat_x_assum `!z. _ ==> _ \/ _` kall_tac) >>
  rpt conj_tac >> rpt strip_tac
  >- (`f.fENA a = m.fENA x` by (qpat_x_assum `!a1 a2. _ /\ _ /\ gt.fENA _ = _ /\ _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEEA b = m.fEEA x` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceEA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`f.fEEA b = m.fEEA x` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceG _ = _ /\ _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`m.fEEA x = m.fEEA y` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceEA _ = _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (`m.fEEA x = m.fEEA y` by (qpat_x_assum `!a1 a2. _ /\ _ /\ G.sourceG _ = _ /\ _ ==> _` irule >> metis_tac[]) >> metis_tac[])
  >- (qpat_x_assum `!a b. _ ==> _ <= _` (qspecl_then [`m.fENA x`,`f.fEEA b`] mp_tac) >> metis_tac[])
  >- (qpat_x_assum `!a b. _ ==> _ <= _` (qspecl_then [`f.fENA a`,`m.fEEA y`] mp_tac) >> metis_tac[])
  >> metis_tac[]
QED
