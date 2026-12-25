Theory agraph10_16c2b

Ancestors agraph10_16c2a agraph10_16c3a agraph9_15c1 agraph9_13c2 agraph9_4 agraph9_2 agraph9_1 agraph12_2c3 agraph9_6u1 agraph9_6u1a agraph10_7 case13_13 agraph4_11c10b agraph4_11c9 agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 graph2_3 graph2_2 algB_16 algB_15 algB_14 algB_11on algB_8 algB_7 algB_1 catA_1b catA_1 relation alist list pred_set pair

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

(* aux for 10.16-c2: the operations of an algebra over DSIG moved along e *)
Theorem fagt_10_16_c2_aux_b_op:
  !(e : 'a -> mm_el) d A op w s args.
    (!x. d (e x) = x) /\ op IN dsig.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
    (mm_lift e d A).opfn op (MAP e args) = e (A.opfn op args)
Proof
  rpt strip_tac >>
  `MAP d (MAP e args) = args` by simp[MAP_MAP_o, combinTheory.o_DEF] >>
  simp[mm_lift_def] >> rw[] >>
  `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
  qexistsl_tac [`MAP MM_sort w`,`MM_sort s`] >>
  simp[fagt_9_6_u1_aux_ops, EL_MAP, mm_lcar_def]
QED

(* aux for 10.16-c2: the operations zero, succ and add of D *)
Theorem fagt_10_16_c2_aux_b_opD:
  mm_D.opfn DS_zero [] = MM_val (V_nat 0) /\
  (!a. mm_D.opfn DS_succ [MM_val (V_nat a)] = MM_val (V_nat (a + 1))) /\
  (!a b. mm_D.opfn DS_add [MM_val (V_nat a); MM_val (V_nat b)] = MM_val (V_nat (a + b)))
Proof
  simp[mm_D_def] >> rpt conj_tac >> rpt gen_tac
  >- (qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_zero`,`[]`,`DS_nat`,`[]`] mp_tac
        (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
      simp[mm_unval_def, dsig_def, fagt_9_15_c1_aux_zero])
  >- (qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_succ`,`[DS_nat]`,`DS_nat`,`[V_nat a]`] mp_tac
        (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
      impl_tac >- simp[mm_unval_def, dsig_def, fagt_8_5_c2_def, dsig_carrier_def] >>
      simp[] >> disch_then kall_tac >>
      simp[fagt_8_5_c2_def] >> rw[dsig_opfn_def] >>
      `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
      qexistsl_tac [`[DS_nat]`,`DS_nat`] >> simp[dsig_def, dsig_carrier_def])
  >> qspecl_then [`MM_val`,`mm_unval`,`fagt_8_5_c2`,`DS_add`,`[DS_nat;DS_nat]`,`DS_nat`,`[V_nat a;V_nat b]`] mp_tac
        (INST_TYPE [alpha |-> ``:dsig_val``] fagt_10_16_c2_aux_b_op) >>
  impl_tac
  >- (simp[mm_unval_def, dsig_def] >> Cases >> simp[fagt_8_5_c2_def, dsig_carrier_def] >>
      Cases_on `n` >> simp[dsig_carrier_def]) >>
  simp[] >> disch_then kall_tac >>
  simp[fagt_8_5_c2_def] >> rw[dsig_opfn_def] >>
  `F` suffices_by simp[] >> pop_assum mp_tac >> simp[] >>
  qexistsl_tac [`[DS_nat;DS_nat]`,`DS_nat`] >> simp[dsig_def] >>
  Cases >> simp[dsig_carrier_def] >> Cases_on `n` >> simp[dsig_carrier_def]
QED

(* aux for 10.16-c2: the term n+1 as operations of the term algebra *)
Theorem fagt_10_16_c2_aux_b_opT:
  mm_T.opfn DS_zero [] = mm_zero /\
  mm_T.opfn DS_succ [mm_zero] IN mm_T.carrier (MM_sort DS_nat) /\
  mm_T.opfn DS_add [mm_vn; mm_T.opfn DS_succ [mm_zero]] = mm_n1
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `!w s. DS_zero IN dsig.ops (w,s) <=> w = [] /\ s = DS_nat` by (rw[dsig_def] >> rw[] >> gvs[]) >>
  `!w s. DS_succ IN dsig.ops (w,s) <=> w = [DS_nat] /\ s = DS_nat` by (rw[dsig_def] >> rw[] >> gvs[]) >>
  `!w s. DS_add IN dsig.ops (w,s) <=> w = [DS_nat;DS_nat] /\ s = DS_nat` by (rw[dsig_def] >> rw[] >> gvs[]) >>
  `DS_nat IN dsig.sorts` by simp[dsig_def] >>
  `TConst DS_nat DS_zero IN fagt_B_13 dsig mm_X DS_nat /\ TVar DS_nat MV_n IN fagt_B_13 dsig mm_X DS_nat` by
    simp[fagt_B_13_def, wf_term_def, term_sort_def, mm_X_def] >>
  `TOp DS_nat DS_succ [TConst DS_nat DS_zero] IN fagt_B_13 dsig mm_X DS_nat` by
    (fs[fagt_B_13_def] >> simp[wf_term_def, term_sort_def]) >>
  `mm_T.opfn DS_zero [] = mm_zero` by
    (qspecl_then [`MM_tm`,`mm_untm`,`term_alg dsig mm_X`,`DS_zero`,`[]`,`DS_nat`,`[]`] mp_tac
       (INST_TYPE [alpha |-> ``:(dsig_op, dsig_sort, mm_var) sigma_term``] fagt_10_16_c2_aux_b_op) >>
     simp[mm_untm_def, mm_T_def, mm_zero_def, fagt_B_15_def]) >>
  `mm_T.opfn DS_succ [mm_zero] = MM_tm (TOp DS_nat DS_succ [TConst DS_nat DS_zero])` by
    (qspecl_then [`MM_tm`,`mm_untm`,`term_alg dsig mm_X`,`DS_succ`,`[DS_nat]`,`DS_nat`,`[TConst DS_nat DS_zero]`] mp_tac
       (INST_TYPE [alpha |-> ``:(dsig_op, dsig_sort, mm_var) sigma_term``] fagt_10_16_c2_aux_b_op) >>
     simp[mm_untm_def, mm_T_def, mm_zero_def, fagt_B_15_def]) >>
  `!i. i < 2 ==> EL i [TVar DS_nat MV_n; TOp DS_nat DS_succ [TConst DS_nat DS_zero]] IN
         fagt_B_13 dsig mm_X (EL i [DS_nat;DS_nat])` by
    (Cases >> simp[] >> Cases_on `n` >> simp[]) >>
  simp[] >> conj_tac
  >- simp[fagt_9_6_u1_aux_car, fagt_B_15_def] >>
  qspecl_then [`MM_tm`,`mm_untm`,`term_alg dsig mm_X`,`DS_add`,`[DS_nat;DS_nat]`,`DS_nat`,
     `[TVar DS_nat MV_n; TOp DS_nat DS_succ [TConst DS_nat DS_zero]]`] mp_tac
       (INST_TYPE [alpha |-> ``:(dsig_op, dsig_sort, mm_var) sigma_term``] fagt_10_16_c2_aux_b_op) >>
  simp[mm_untm_def, mm_T_def, mm_vn_def, mm_n1_def, fagt_B_15_def]
QED

(* aux for 10.16-c2: the elements of D of sort nat *)
Theorem fagt_10_16_c2_aux_b_carD:
  !x. x IN mm_D.carrier (MM_sort DS_nat) <=> ?a. x = MM_val (V_nat a)
Proof
  simp[fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def] >> gen_tac >> eq_tac >> rw[] >>
  metis_tac[]
QED

(* aux for 10.16-c2: a homomorphism into D gives n+1 the successor of the value of n *)
Theorem fagt_10_16_c2_aux_b_n1:
  !e. is_hom mm_sig mm_T mm_D e ==>
      c1016b_num (e (MM_sort DS_nat) mm_n1) = c1016b_num (e (MM_sort DS_nat) mm_vn) + 1
Proof
  rpt strip_tac >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  `DS_zero IN mm_sig.ops ([],MM_sort DS_nat) /\ DS_succ IN mm_sig.ops ([MM_sort DS_nat],MM_sort DS_nat) /\
   DS_add IN mm_sig.ops ([MM_sort DS_nat; MM_sort DS_nat],MM_sort DS_nat)` by
    (rpt conj_tac
     >- (qspecl_then [`[]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >- (qspecl_then [`[DS_nat]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def])
     >> qspecl_then [`[DS_nat;DS_nat]`,`DS_nat`] mp_tac (cj 1 fagt_9_6_u1_aux_ops) >> simp[dsig_def]) >>
  strip_assume_tac fagt_10_16_c2_aux_b_opT >> strip_assume_tac fagt_9_6_u1_aux_terms >>
  `e (MM_sort DS_nat) mm_zero = MM_val (V_nat 0)` by
    (first_x_assum (qspecl_then [`[]`,`MM_sort DS_nat`,`DS_zero`,`[]`] mp_tac) >>
     simp[fagt_10_16_c2_aux_b_opD]) >>
  `e (MM_sort DS_nat) (mm_T.opfn DS_succ [mm_zero]) = MM_val (V_nat 1)` by
    (first_x_assum (qspecl_then [`[MM_sort DS_nat]`,`MM_sort DS_nat`,`DS_succ`,`[mm_zero]`] mp_tac) >>
     simp[fagt_10_16_c2_aux_b_opD]) >>
  `?a. e (MM_sort DS_nat) mm_vn = MM_val (V_nat a)` by
    metis_tac[fagt_10_16_c2_aux_b_carD] >>
  `e (MM_sort DS_nat) mm_n1 = MM_val (V_nat (a + 1))` by
    (first_x_assum (qspecl_then [`[MM_sort DS_nat;MM_sort DS_nat]`,`MM_sort DS_nat`,`DS_add`,
        `[mm_vn; mm_T.opfn DS_succ [mm_zero]]`] mp_tac) >>
     impl_tac >- (simp[] >> Cases >> simp[] >> Cases_on `n` >> simp[]) >>
     simp[fagt_10_16_c2_aux_b_opD]) >>
  simp[c1016b_num_def]
QED

(* aux for 10.16-c2: the values of noOfPars and order are of sort nat *)
Theorem fagt_10_16_c2_aux_b_nat:
  !Q0 Q1 tQ.
    is_attr_graph mm_sig mm_SD Q0 Q1 /\ is_egmor Q0 mm_TG (FST tQ) /\
    is_hom mm_sig Q1 (final_alg_on I mm_sig) (SND tQ) /\
    (!s x. s IN mm_SD /\ x IN Q1.carrier s ==> (FST tQ).fVD x = SND tQ s x) ==>
    (!a. a IN Q0.ENA /\ (FST tQ).fENA a = MM_ena T_noOfPars ==>
         Q0.targetNA a IN Q1.carrier (MM_sort DS_nat)) /\
    (!b. b IN Q0.EEA ==> Q0.targetEA b IN Q1.carrier (MM_sort DS_nat))
Proof
  rpt gen_tac >> strip_tac >>
  `!x. x IN Q0.VD /\ (FST tQ).fVD x = MM_sort DS_nat ==> x IN Q1.carrier (MM_sort DS_nat)` by
    (rpt strip_tac >>
     `?s. s IN mm_SD /\ x IN Q1.carrier s` by
       (qpat_x_assum `is_attr_graph _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
        qpat_x_assum `x IN _` mp_tac >> asm_rewrite_tac[] >> simp[PULL_EXISTS] >> metis_tac[]) >>
     `s IN mm_sig.sorts` by metis_tac[fagt_9_6_u1_aux_tg, SUBSET_DEF] >>
     `SND tQ s x IN (final_alg_on I mm_sig).carrier s` by metis_tac[fagt_B_8_def] >>
     `SND tQ s x = s` by (pop_assum mp_tac >> simp[final_alg_on_carrier]) >> metis_tac[]) >>
  `wf_egraph Q0` by fs[fagt_8_4_def] >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  `mm_TG.targetNA (MM_ena T_noOfPars) = MM_sort DS_nat /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x = MM_sort DS_nat)` by
    (simp[mm_TG_def, ex89_TG_def] >> rw[] >> simp[]) >>
  metis_tac[]
QED

(* aux for 10.16-c2: a typed morphism that keeps values is a map as above *)
Theorem fagt_10_16_c2_aux_b_mk:
  !Q0 Q1 tQ G0 G1 tG f qv gv.
    (((Q0,Q1),tQ),(f,((G0,G1),tG))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((Q0,Q1),tQ) ((G0,G1),tG) /\
    (!x. x IN Q1.carrier (MM_sort DS_nat) ==> gv (SND f (MM_sort DS_nat) x) = qv x) ==>
    c1016b_mor Q0 (FST tQ) qv G0 (FST tG) gv (FST f)
Proof
  rpt strip_tac >> drule fagt_10_16_c2_aux_b_mor >> strip_tac >> fs[] >> rpt BasicProvers.VAR_EQ_TAC >>
  qspecl_then [`Q0`,`Q1`,`tQ`] mp_tac fagt_10_16_c2_aux_b_nat >> impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  `MM_sort DS_nat IN mm_SD` by simp[mm_SD_def, dsig_SD_def] >>
  qpat_x_assum `is_egmor Q0 G0 _` (strip_assume_tac o GSYM o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  qpat_x_assum `wf_egraph Q0` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def]) >>
  REWRITE_TAC[c1016b_mor_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac >> metis_tac[]
QED

(* aux for 10.16-c2: an E-graph map that is an inclusion *)
Definition c1016b_inc_def:
  c1016b_inc (K : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) (X : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
             (l : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor) <=>
    (!x. x IN K.VG ==> x IN X.VG /\ l.fVG x = x) /\ (!x. x IN K.EG ==> x IN X.EG /\ l.fEG x = x) /\
    (!x. x IN K.ENA ==> x IN X.ENA /\ l.fENA x = x) /\ (!x. x IN K.EEA ==> x IN X.EEA /\ l.fEEA x = x)
End

(* aux for 10.16-c2: a pushout of a step, seen on the E-graphs and algebras *)
Theorem fagt_10_16_c2_aux_b_po:
  !GK tK X tX D0 D1 tD G0 G1 tG l k f m.
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((GK,mm_T),tK),((X,mm_T),tX),((D0,D1),tD),((G0,G1),tG))
      ((((GK,mm_T),tK),(l,((X,mm_T),tX))), (((GK,mm_T),tK),(k,((D0,D1),tD))))
      ((((D0,D1),tD),(f,((G0,G1),tG))), (((X,mm_T),tX),(m,((G0,G1),tG)))) /\
    is_M_typed_mor mm_sig mm_SD I mm_TG (GK,mm_T) tK (X,mm_T) tX l ==>
    is_pushout (AGraphs mm_sig mm_SD) ((GK,mm_T),(X,mm_T),(D0,D1),(G0,G1)) (l,k) (f,m) /\
    is_M_attr_mor mm_sig mm_SD (D0,D1) (G0,G1) f /\
    (!s x. x IN mm_T.carrier s ==> SND f s (SND k s x) = SND m s (SND l s x))
Proof
  rpt gen_tac >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  conj_asm1_tac
  >- (irule fagt_4_11_c10_aux_28 >> asm_rewrite_tac[] >> metis_tac[]) >>
  conj_tac
  >- (irule fagt_4_11_c10_aux_41 >> asm_rewrite_tac[] >> metis_tac[fagt_8_10_typed_def]) >>
  qpat_x_assum `is_pushout (AGraphs _ _) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  drule fagt_8_12_aux_commpt >> simp[]
QED

(* aux for 10.16-c2: M-morphisms are injective on graph items *)
Theorem fagt_10_16_c2_aux_b_Minj:
  !D0 D1 G f. is_M_attr_mor mm_sig mm_SD (D0,D1) G f ==> c1016b_inj D0 (FST f)
Proof
  rpt gen_tac >> REWRITE_TAC[fagt_8_10_def, INJ_DEF, FST] >> strip_tac >>
  REWRITE_TAC[c1016b_inj_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  res_tac
QED

(* aux for 10.16-c2: a pushout of a step along an inclusion adds the items outside K *)
Theorem fagt_10_16_c2_aux_b_half:
  !GK tK X tX D0 D1 tD G0 G1 tG l k f m xv dv gv.
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (((GK,mm_T),tK),((X,mm_T),tX),((D0,D1),tD),((G0,G1),tG))
      ((((GK,mm_T),tK),(l,((X,mm_T),tX))), (((GK,mm_T),tK),(k,((D0,D1),tD))))
      ((((D0,D1),tD),(f,((G0,G1),tG))), (((X,mm_T),tX),(m,((G0,G1),tG)))) /\
    is_M_typed_mor mm_sig mm_SD I mm_TG (GK,mm_T) tK (X,mm_T) tX l /\ c1016b_inc GK X (FST l) /\
    (!x. x IN D1.carrier (MM_sort DS_nat) ==> gv (SND f (MM_sort DS_nat) x) = dv x) /\
    (!x. x IN mm_T.carrier (MM_sort DS_nat) ==> gv (SND m (MM_sort DS_nat) x) = xv x) ==>
    c1016b_st X (FST tX) xv GK D0 (FST tD) dv G0 (FST tG) gv (FST m) (FST k) (FST f)
Proof
  rpt gen_tac >> strip_tac >> drule_all fagt_10_16_c2_aux_b_po >> strip_tac >>
  `INFINITE univ(:mm_el)` by simp[fagt_9_6_u1_aux_norm] >>
  `is_egmor GK D0 (FST k)` by
    (qpat_x_assum `is_pushout (AGraphs _ _) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
     fs[fagt_8_6_def, fagt_8_4_mor_def]) >>
  drule_all fagt_13_13_aux_spo >> disch_then (strip_assume_tac o REWRITE_RULE [FST]) >>
  qpat_x_assum `is_pushout (AGraphs_ATG _ _ _ _) _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `!X h k. _` kall_tac >>
  REWRITE_TAC[c1016b_st_def] >> conj_tac
  >- (irule fagt_10_16_c2_aux_b_mk >> metis_tac[]) >>
  conj_tac
  >- metis_tac[fagt_10_16_c2_aux_b_Minj] >>
  conj_tac
  >- (irule fagt_10_16_c2_aux_b_mk >> metis_tac[]) >>
  qpat_x_assum `c1016b_inc _ _ _` (strip_assume_tac o REWRITE_RULE [c1016b_inc_def]) >>
  qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def]) >>
  rpt conj_tac >> irule fagt_10_16_c2_aux_b_sp >> metis_tac[]
QED

(* aux for 10.16-c2: a production keeps the facts, for the values xv of its terms *)
Definition c1016b_keep_def:
  c1016b_keep L tL Kg R tR <=>
    !xv D dt dv G gt gv H ht hv m n k f g.
      xv mm_n1 = xv mm_vn + 1n /\ c1016b_ci G gt gv /\
      c1016b_st L tL xv Kg D dt dv G gt gv m k f /\ c1016b_st R tR xv Kg D dt dv H ht hv n k g ==>
      c1016b_ci H ht hv
End

(* aux for 10.16-c2: edges of K with one image in H have one image in G *)
Theorem fagt_10_16_c2_aux_b_ke:
  !L xt xv Kg D dt dv G gt gv m k f R xt' H ht hv n g.
    c1016b_st L xt xv Kg D dt dv G gt gv m k f /\ c1016b_st R xt' xv Kg D dt dv H ht hv n k g ==>
    !x y. x IN Kg.EG /\ y IN Kg.EG /\ n.fEG x = n.fEG y ==> m.fEG x = m.fEG y
Proof
  REWRITE_TAC[c1016b_st_def, c1016b_sp_def, c1016b_inj_def] >> rpt gen_tac >> strip_tac >>
  metis_tac[]
QED

(* aux for 10.16-c2: tactic for one production: the facts of D from G, then the conditions for H *)
val c1016b_ptac0 =
  REWRITE_TAC[c1016b_keep_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `c1016b_st _ _ _ _ _ _ _ H _ _ _ _ _` (fn b =>
    qpat_assum `c1016b_st _ _ _ _ _ _ _ G _ _ _ _ _` (fn a =>
      assume_tac (MATCH_MP fagt_10_16_c2_aux_b_ke (CONJ a b)))) >>
  qpat_x_assum `c1016b_ci G _ _` (fn b =>
    qpat_x_assum `c1016b_st _ _ _ _ _ _ _ G _ _ _ _ _` (fn a =>
      strip_assume_tac (MATCH_MP fagt_10_16_c2_aux_b_del (CONJ a b)))) >>
  MATCH_MP_TAC fagt_10_16_c2_aux_b_ext >>
  goal_assum (first_x_assum o mp_then (Pos hd) mp_tac) >> asm_rewrite_tac[] >>
  rpt (qpat_x_assum `c1016b_ci _ _ _` kall_tac) >>
  rpt (pop_assum mp_tac);

(* aux for 10.16-c2: tactic for one production: the facts of D from G, then those of H from D *)
fun c1016b_ptac defs =
  c1016b_ptac0 >>
  simp(defs @ [mm_gr_def, mm_ty_def, mm_fn_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  rpt strip_tac >> rpt conj_tac >> rpt strip_tac >> CCONTR_TAC >> gvs[] >> res_tac >> fs[];

(* aux for 10.16-c2: addMethod keeps the facts *)
Theorem fagt_10_16_c2_aux_b_addMethod:
  c1016b_keep mm_addMethod_L (FST mm_addMethod_tL) mm_addMethod_K
              mm_addMethod_R (FST mm_addMethod_tR)
Proof
  c1016b_ptac [mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
               mm_addMethod_tR_def, mm_addMethod_F_def, mm_addMethod_typ_def]
QED

(* aux for 10.16-c2: addClass keeps the facts *)
Theorem fagt_10_16_c2_aux_b_addClass:
  c1016b_keep mm_addClass_L (FST mm_addClass_tL) mm_addClass_K
              mm_addClass_R (FST mm_addClass_tR)
Proof
  c1016b_ptac [mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
               mm_addClass_tR_def, mm_addClass_F_def, mm_addClass_typ_def]
QED

(* aux for 10.16-c2: addParameter keeps the facts *)
Theorem fagt_10_16_c2_aux_b_addParameter:
  c1016b_keep mm_addParameter_L (FST mm_addParameter_tL) mm_addParameter_K
              mm_addParameter_R (FST mm_addParameter_tR)
Proof
  c1016b_ptac [mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tL_def,
               mm_addParameter_tR_def, mm_addParameter_F_def, mm_addParameter_typ_def]
QED

(* aux for 10.16-c2: tactic that takes the facts of D at the items its of the production, by its table tab *)
fun c1016b_inst its th =
  let val (v,_) = dest_forall (concl th)
      val nm = #1 (dest_var v)
      val vs = #1 (strip_forall (concl th))
      val rest = filter (fn u => not (mem (#1 (dest_var u)) ["x","y"])) vs
      fun go t [] = [GENL rest t]
        | go t (u::us) = if op_mem aconv u rest then go (SPEC u t) us
                         else List.concat (map (fn i => go (SPEC i t) us) its)
  in go th vs end handle HOL_ERR _ => [th];
fun c1016b_gtac tab ns =
  let val its = map (fn n => mk_comb (``MM_it``, numSyntax.term_of_int n)) ns
  in rpt (disch_then (fn th => MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [tab]) (c1016b_inst its th))) end;

(* aux for 10.16-c2: the items, maps and types of exchangeParameter *)
Theorem fagt_10_16_c2_aux_b_exchangeParameter_tab:
  mm_exchangeParameter_L.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_exchangeParameter_L.EG = {MM_it 4; MM_it 5} /\
  mm_exchangeParameter_L.ENA = {} /\
  mm_exchangeParameter_L.EEA = {MM_it 6; MM_it 7} /\
  mm_exchangeParameter_L.sourceG (MM_it 4) = MM_it 3 /\
  mm_exchangeParameter_L.targetG (MM_it 4) = MM_it 1 /\
  (FST mm_exchangeParameter_tL).fEG (MM_it 4) = MM_eg T_param /\
  mm_exchangeParameter_L.sourceG (MM_it 5) = MM_it 3 /\
  mm_exchangeParameter_L.targetG (MM_it 5) = MM_it 2 /\
  (FST mm_exchangeParameter_tL).fEG (MM_it 5) = MM_eg T_param /\
  mm_exchangeParameter_L.sourceEA (MM_it 6) = MM_it 4 /\
  mm_exchangeParameter_L.targetEA (MM_it 6) = mm_vx /\
  mm_exchangeParameter_L.sourceEA (MM_it 7) = MM_it 5 /\
  mm_exchangeParameter_L.targetEA (MM_it 7) = mm_vy /\
  mm_exchangeParameter_K.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_exchangeParameter_K.EG = {MM_it 4; MM_it 5} /\
  mm_exchangeParameter_K.ENA = {} /\
  mm_exchangeParameter_K.EEA = {} /\
  mm_exchangeParameter_R.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_exchangeParameter_R.EG = {MM_it 4; MM_it 5} /\
  mm_exchangeParameter_R.ENA = {} /\
  mm_exchangeParameter_R.EEA = {MM_it 8; MM_it 9} /\
  mm_exchangeParameter_R.sourceG (MM_it 4) = MM_it 3 /\
  mm_exchangeParameter_R.targetG (MM_it 4) = MM_it 1 /\
  (FST mm_exchangeParameter_tR).fEG (MM_it 4) = MM_eg T_param /\
  mm_exchangeParameter_R.sourceG (MM_it 5) = MM_it 3 /\
  mm_exchangeParameter_R.targetG (MM_it 5) = MM_it 2 /\
  (FST mm_exchangeParameter_tR).fEG (MM_it 5) = MM_eg T_param /\
  mm_exchangeParameter_R.sourceEA (MM_it 8) = MM_it 4 /\
  mm_exchangeParameter_R.targetEA (MM_it 8) = mm_vy /\
  mm_exchangeParameter_R.sourceEA (MM_it 9) = MM_it 5 /\
  mm_exchangeParameter_R.targetEA (MM_it 9) = mm_vx
Proof
  rpt conj_tac >>
  simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_R_def, mm_exchangeParameter_tL_def,
       mm_exchangeParameter_tR_def, mm_exchangeParameter_F_def, mm_exchangeParameter_typ_def,
       mm_gr_def, mm_ty_def, mm_fn_def]
QED

(* aux for 10.16-c2: exchangeParameter keeps the facts *)
Theorem fagt_10_16_c2_aux_b_exchangeParameter:
  c1016b_keep mm_exchangeParameter_L (FST mm_exchangeParameter_tL) mm_exchangeParameter_K
              mm_exchangeParameter_R (FST mm_exchangeParameter_tR)
Proof
  c1016b_ptac0 >>
  c1016b_gtac fagt_10_16_c2_aux_b_exchangeParameter_tab [4,5,6,7] >>
  rpt conj_tac >> rpt gen_tac >>
  REWRITE_TAC[fagt_10_16_c2_aux_b_exchangeParameter_tab, IN_INSERT, NOT_IN_EMPTY] >>
  rpt strip_tac >> gvs[fagt_10_16_c2_aux_b_exchangeParameter_tab] >> metis_tac[]
QED

(* aux for 10.16-c2: the items, maps and types of checkNewParameter *)
Theorem fagt_10_16_c2_aux_b_checkNewParameter_tab:
  mm_checkNewParameter_L.VG = {MM_it 1; MM_it 2; MM_it 3; MM_it 6} /\
  mm_checkNewParameter_L.EG = {MM_it 4; MM_it 5; MM_it 7; MM_it 8} /\
  mm_checkNewParameter_L.ENA = {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} /\
  mm_checkNewParameter_L.EEA = {MM_it 14} /\
  mm_checkNewParameter_L.sourceG (MM_it 4) = MM_it 1 /\
  mm_checkNewParameter_L.targetG (MM_it 4) = MM_it 3 /\
  (FST mm_checkNewParameter_tL).fEG (MM_it 4) = MM_eg T_param /\
  mm_checkNewParameter_L.sourceG (MM_it 5) = MM_it 3 /\
  mm_checkNewParameter_L.targetG (MM_it 5) = MM_it 2 /\
  (FST mm_checkNewParameter_tL).fEG (MM_it 5) = MM_eg T_type /\
  mm_checkNewParameter_L.sourceG (MM_it 7) = MM_it 1 /\
  mm_checkNewParameter_L.targetG (MM_it 7) = MM_it 6 /\
  (FST mm_checkNewParameter_tL).fEG (MM_it 7) = MM_eg T_param /\
  mm_checkNewParameter_L.sourceG (MM_it 8) = MM_it 6 /\
  mm_checkNewParameter_L.targetG (MM_it 8) = MM_it 2 /\
  (FST mm_checkNewParameter_tL).fEG (MM_it 8) = MM_eg T_type /\
  mm_checkNewParameter_L.sourceNA (MM_it 9) = MM_it 3 /\
  mm_checkNewParameter_L.targetNA (MM_it 9) = mm_vp /\
  (FST mm_checkNewParameter_tL).fENA (MM_it 9) = MM_ena T_pname /\
  mm_checkNewParameter_L.sourceNA (MM_it 10) = MM_it 3 /\
  mm_checkNewParameter_L.targetNA (MM_it 10) = mm_vk /\
  (FST mm_checkNewParameter_tL).fENA (MM_it 10) = MM_ena T_kind /\
  mm_checkNewParameter_L.sourceNA (MM_it 11) = MM_it 6 /\
  mm_checkNewParameter_L.targetNA (MM_it 11) = mm_vp /\
  (FST mm_checkNewParameter_tL).fENA (MM_it 11) = MM_ena T_pname /\
  mm_checkNewParameter_L.sourceNA (MM_it 12) = MM_it 6 /\
  mm_checkNewParameter_L.targetNA (MM_it 12) = mm_vk /\
  (FST mm_checkNewParameter_tL).fENA (MM_it 12) = MM_ena T_kind /\
  mm_checkNewParameter_L.sourceNA (MM_it 13) = MM_it 1 /\
  mm_checkNewParameter_L.targetNA (MM_it 13) = mm_n1 /\
  (FST mm_checkNewParameter_tL).fENA (MM_it 13) = MM_ena T_noOfPars /\
  mm_checkNewParameter_L.sourceEA (MM_it 14) = MM_it 7 /\
  mm_checkNewParameter_L.targetEA (MM_it 14) = mm_n1 /\
  mm_checkNewParameter_K.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_checkNewParameter_K.EG = {MM_it 4; MM_it 5} /\
  mm_checkNewParameter_K.ENA = {MM_it 9; MM_it 10} /\
  mm_checkNewParameter_K.EEA = {} /\
  mm_checkNewParameter_R.VG = {MM_it 1; MM_it 2; MM_it 3} /\
  mm_checkNewParameter_R.EG = {MM_it 4; MM_it 5} /\
  mm_checkNewParameter_R.ENA = {MM_it 9; MM_it 10; MM_it 15} /\
  mm_checkNewParameter_R.EEA = {} /\
  mm_checkNewParameter_R.sourceG (MM_it 4) = MM_it 1 /\
  mm_checkNewParameter_R.targetG (MM_it 4) = MM_it 3 /\
  (FST mm_checkNewParameter_tR).fEG (MM_it 4) = MM_eg T_param /\
  mm_checkNewParameter_R.sourceG (MM_it 5) = MM_it 3 /\
  mm_checkNewParameter_R.targetG (MM_it 5) = MM_it 2 /\
  (FST mm_checkNewParameter_tR).fEG (MM_it 5) = MM_eg T_type /\
  mm_checkNewParameter_R.sourceNA (MM_it 9) = MM_it 3 /\
  mm_checkNewParameter_R.targetNA (MM_it 9) = mm_vp /\
  (FST mm_checkNewParameter_tR).fENA (MM_it 9) = MM_ena T_pname /\
  mm_checkNewParameter_R.sourceNA (MM_it 10) = MM_it 3 /\
  mm_checkNewParameter_R.targetNA (MM_it 10) = mm_vk /\
  (FST mm_checkNewParameter_tR).fENA (MM_it 10) = MM_ena T_kind /\
  mm_checkNewParameter_R.sourceNA (MM_it 15) = MM_it 1 /\
  mm_checkNewParameter_R.targetNA (MM_it 15) = mm_vn /\
  (FST mm_checkNewParameter_tR).fENA (MM_it 15) = MM_ena T_noOfPars
Proof
  rpt conj_tac >>
  simp[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_R_def, mm_checkNewParameter_tL_def,
       mm_checkNewParameter_tR_def, mm_checkNewParameter_F_def, mm_checkNewParameter_typ_def,
       mm_gr_def, mm_ty_def, mm_fn_def]
QED

(* aux for 10.16-c2: checkNewParameter keeps the facts *)
Theorem fagt_10_16_c2_aux_b_checkNewParameter:
  c1016b_keep mm_checkNewParameter_L (FST mm_checkNewParameter_tL) mm_checkNewParameter_K
              mm_checkNewParameter_R (FST mm_checkNewParameter_tR)
Proof
  c1016b_ptac0 >>
  c1016b_gtac fagt_10_16_c2_aux_b_checkNewParameter_tab [4,5,13,14] >>
  rpt conj_tac >> rpt gen_tac >>
  REWRITE_TAC[fagt_10_16_c2_aux_b_checkNewParameter_tab, IN_INSERT, NOT_IN_EMPTY] >>
  rpt strip_tac >> gvs[fagt_10_16_c2_aux_b_checkNewParameter_tab] >>
  metis_tac[DECIDE ``!a b. a <= b + 1n /\ a <> b + 1 ==> a <= b``]
QED

(* aux for 10.16-c2: the inductive invariant: the facts hold for the values under some evaluation in D *)
Definition c1016b_INV_def:
  c1016b_INV (G : ((mm_el,mm_el,mm_el,mm_el,mm_el) egraph # (mm_el,dsig_op,mm_el) alg) #
                  ((mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
                   (mm_el -> mm_el -> mm_el))) <=>
    ?h. is_hom mm_sig (SND (FST G)) mm_D h /\
        c1016b_ci (FST (FST G)) (FST (SND G)) (\x. c1016b_num (h (MM_sort DS_nat) x))
End

(* aux for 10.16-c2: the invariant gives the facts *)
Theorem fagt_10_16_c2_aux_b_INVinv:
  !G. c1016b_INV G ==> c1016_inv (FST (FST G)) (FST (SND G))
Proof
  REWRITE_TAC[c1016b_INV_def, c1016b_ci_def, c1016_inv_def] >> BETA_TAC >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 10.16-c2: the algebra part of an M-morphism is bijective on every carrier *)
Theorem fagt_10_16_c2_aux_b_Mbij:
  !D0 D1 G0 G1 f. is_M_attr_mor mm_sig mm_SD (D0,D1) (G0,G1) f ==>
    is_hom mm_sig D1 G1 (SND f) /\ !s. BIJ (SND f s) (D1.carrier s) (G1.carrier s)
Proof
  rpt gen_tac >> REWRITE_TAC[fagt_8_10_def] >> strip_tac >>
  `is_hom mm_sig D1 G1 (SND f)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  asm_rewrite_tac[] >> gen_tac >> Cases_on `s IN mm_sig.sorts`
  >- metis_tac[SND] >>
  `D1.carrier s = {} /\ G1.carrier s = {}` by metis_tac[fagt_B_8_def, fagt_B_7_def] >>
  simp[]
QED

(* aux for 10.16-c2: an isomorphism keeps the invariant *)
Theorem fagt_10_16_c2_aux_b_iso:
  !G H i. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) G H i /\ c1016b_INV G ==> c1016b_INV H
Proof
  rpt strip_tac >>
  `?j. iso (AGraphs_ATG mm_sig mm_SD I mm_TG) H G j` by
    (qpat_x_assum `iso _ _ _ _` mp_tac >> REWRITE_TAC[fagt_A_9_def] >> metis_tac[]) >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `j IN atg_M mm_sig mm_SD I mm_TG` by metis_tac[fagt_4_11_c9_aux_isoM] >>
  `j IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom H G` by metis_tac[fagt_A_9_def] >>
  `?G0 G1 tG. G = ((G0,G1),tG)` by metis_tac[pair_CASES] >>
  `?H0 H1 tH. H = ((H0,H1),tH)` by metis_tac[pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  drule fagt_10_16_c2_aux_b_mor >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
  `is_M_attr_mor mm_sig mm_SD (H0,H1) (G0,G1) f` by
    metis_tac[fagt_4_11_c8_aux_memM, fagt_8_10_typed_def] >>
  drule fagt_10_16_c2_aux_b_Minj >> strip_tac >>
  qpat_x_assum `c1016b_INV _` (strip_assume_tac o REWRITE_RULE [c1016b_INV_def, FST, SND]) >>
  REWRITE_TAC[c1016b_INV_def, FST, SND] >>
  qexists_tac `\s x. if x IN H1.carrier s then h s (SND f s x) else ARB` >> conj_tac
  >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >>
  irule fagt_10_16_c2_aux_b_pull >>
  qexistsl_tac [`FST f`,`G0`,`FST tG`,`\x. c1016b_num (h (MM_sort DS_nat) x)`] >>
  asm_rewrite_tac[] >>
  irule fagt_10_16_c2_aux_b_mk >> goal_assum (first_assum o mp_then Any mp_tac) >> simp[]
QED

(* aux for 10.16-c2: the identity of an algebra is a homomorphism *)
Theorem fagt_10_16_c2_aux_b_id:
  !A : (mm_el,dsig_op,mm_el) alg. is_alg mm_sig A ==>
    is_hom mm_sig A A (\s x. if x IN A.carrier s then x else ARB)
Proof
  rpt strip_tac >> simp[fagt_B_8_def] >> rpt strip_tac >>
  `A.opfn op args IN A.carrier s` by metis_tac[fagt_B_7_def] >> simp[] >>
  AP_TERM_TAC >> irule listTheory.LIST_EQ >> simp[]
QED

(* aux for 10.16-c2: the start graph has the invariant *)
Theorem fagt_10_16_c2_aux_b_base:
  c1016b_INV mm_S
Proof
  REWRITE_TAC[c1016b_INV_def, mm_S_def, FST, SND] >>
  qexists_tac `\s x. if x IN mm_D.carrier s then x else ARB` >> conj_tac
  >- (irule fagt_10_16_c2_aux_b_id >> simp[fagt_9_6_u1_aux_alg]) >>
  simp[c1016b_ci_def, mm_gr_def]
QED

(* aux for 10.16-c2: a step by a production that keeps the facts keeps the invariant *)
Theorem fagt_10_16_c2_aux_b_step:
  !GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g /\
    c1016b_inc GK GL (FST l) /\ c1016b_inc GK GR (FST r) /\
    c1016b_keep GL (FST tL) GK GR (FST tR) /\ c1016b_INV G ==> c1016b_INV H
Proof
  rpt gen_tac >> REWRITE_TAC[fagt_9_2_def, fagt_9_1_def] >> strip_tac >>
  `?G0 G1 tG. G = ((G0,G1),tG)` by metis_tac[pair_CASES] >>
  `?H0 H1 tH. H = ((H0,H1),tH)` by metis_tac[pair_CASES] >>
  `?D0 D1 tD. D = ((D0,D1),tD)` by metis_tac[pair_CASES] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `k IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((GK,mm_T),tK) ((D0,D1),tD) /\
   f IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((D0,D1),tD) ((G0,G1),tG)` by
    metis_tac[fagt_2_16_def] >>
  `g IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((D0,D1),tD) ((H0,H1),tH) /\
   (((GR,mm_T),tR),(n,((H0,H1),tH))) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).hom ((GR,mm_T),tR) ((H0,H1),tH)` by
    metis_tac[fagt_2_16_def] >>
  `?k0 f0 g0. k = (((GK,mm_T),tK),(k0,((D0,D1),tD))) /\ f = (((D0,D1),tD),(f0,((G0,G1),tG))) /\
     g = (((D0,D1),tD),(g0,((H0,H1),tH)))` by metis_tac[fagt_10_16_c2_aux_b_mor] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `is_hom mm_sig mm_T G1 (SND m)` by
    (qpat_x_assum `(((GL,mm_T),tL),_) IN _` (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_mor) >>
     gvs[]) >>
  `is_hom mm_sig mm_T D1 (SND k0)` by
    (qpat_x_assum `(((GK,mm_T),tK),_) IN _` (strip_assume_tac o MATCH_MP fagt_10_16_c2_aux_b_mor) >>
     gvs[]) >>
  qpat_x_assum `c1016b_INV _` (strip_assume_tac o REWRITE_RULE [c1016b_INV_def, FST, SND]) >>
  `is_M_attr_mor mm_sig mm_SD (D0,D1) (G0,G1) f0 /\
   (!s x. x IN mm_T.carrier s ==> SND f0 s (SND k0 s x) = SND m s (SND l s x))` by
    metis_tac[fagt_10_16_c2_aux_b_po] >>
  `is_M_attr_mor mm_sig mm_SD (D0,D1) (H0,H1) g0 /\
   (!s x. x IN mm_T.carrier s ==> SND g0 s (SND k0 s x) = SND n s (SND r s x))` by
    metis_tac[fagt_10_16_c2_aux_b_po] >>
  `is_hom mm_sig D1 G1 (SND f0)` by metis_tac[fagt_10_16_c2_aux_b_Mbij] >>
  `is_hom mm_sig D1 H1 (SND g0) /\ !s. BIJ (SND g0 s) (D1.carrier s) (H1.carrier s)` by
    metis_tac[fagt_10_16_c2_aux_b_Mbij] >>
  `?gi. is_hom mm_sig H1 D1 gi /\ !s x. x IN D1.carrier s ==> gi s (SND g0 s x) = x` by
    metis_tac[fagt_8_11_c4] >>
  `?hD. is_hom mm_sig D1 mm_D hD /\ !s x. x IN D1.carrier s ==> hD s x = h s (SND f0 s x)` by
    (qexists_tac `\s x. if x IN D1.carrier s then h s (SND f0 s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `?hH. is_hom mm_sig H1 mm_D hH /\ !s x. x IN H1.carrier s ==> hH s x = hD s (gi s x)` by
    (qexists_tac `\s x. if x IN H1.carrier s then hD s (gi s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `?hT. is_hom mm_sig mm_T mm_D hT /\ !s x. x IN mm_T.carrier s ==> hT s x = h s (SND m s x)` by
    (qexists_tac `\s x. if x IN mm_T.carrier s then h s (SND m s x) else ARB` >> conj_tac
     >- (irule fagt_8_11_c1_aux_hom >> metis_tac[]) >> simp_tac bool_ss []) >>
  `!s x. x IN D1.carrier s ==> SND g0 s x IN H1.carrier s` by metis_tac[fagt_B_8_def] >>
  `!s x. x IN mm_T.carrier s ==> SND k0 s x IN D1.carrier s` by metis_tac[fagt_B_8_def] >>
  `!s x. x IN mm_T.carrier s ==> SND l s x = x /\ SND r s x = x` by asm_simp_tac bool_ss [] >>
  `!s x. x IN D1.carrier s ==> hH s (SND g0 s x) = hD s x` by metis_tac[] >>
  `!s x. x IN mm_T.carrier s ==> hH s (SND n s x) = hT s x` by metis_tac[] >>
  REWRITE_TAC[c1016b_INV_def, FST, SND] >> qexists_tac `hH` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `c1016b_keep _ _ _ _ _` (irule o REWRITE_RULE [c1016b_keep_def]) >>
  qexistsl_tac [`D0`,`G0`,`FST tD`,`\x. c1016b_num (hD (MM_sort DS_nat) x)`,`FST f0`,`FST g0`,
    `FST tG`,`\x. c1016b_num (h (MM_sort DS_nat) x)`,`FST k0`,`FST m`,`FST n`,
    `\x. c1016b_num (hT (MM_sort DS_nat) x)`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (BETA_TAC >> irule fagt_10_16_c2_aux_b_n1 >> first_assum ACCEPT_TAC) >>
  irule fagt_10_16_c2_aux_b_half >> BETA_TAC >> metis_tac[]
QED

(* aux for 10.16-c2: each production is over mm_T, has inclusions, and keeps the facts *)
Theorem fagt_10_16_c2_aux_b_prods:
  !Alg GL tL GK tK GR tR l r.
    (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN mm_P ==>
    Alg = mm_T /\ c1016b_inc GK GL (FST l) /\ c1016b_inc GK GR (FST r) /\
    c1016b_keep GL (FST tL) GK GR (FST tR)
Proof
  rpt gen_tac >> REWRITE_TAC[mm_P_def, IN_INSERT, NOT_IN_EMPTY] >> strip_tac >>
  pop_assum (strip_assume_tac o REWRITE_RULE [mm_addMethod_def, mm_addClass_def, mm_addParameter_def,
    mm_exchangeParameter_def, mm_checkNewParameter_def, PAIR_EQ]) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  REWRITE_TAC[fagt_10_16_c2_aux_b_addMethod, fagt_10_16_c2_aux_b_addClass,
    fagt_10_16_c2_aux_b_addParameter, fagt_10_16_c2_aux_b_exchangeParameter,
    fagt_10_16_c2_aux_b_checkNewParameter] >>
  simp[c1016b_inc_def, mm_addMethod_k_def, mm_addClass_k_def, mm_addParameter_k_def,
    mm_exchangeParameter_k_def, mm_checkNewParameter_k_def, mm_inc_def, egmor_id_def,
    mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_F_def,
    mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_F_def,
    mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_F_def,
    mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_R_def,
    mm_exchangeParameter_F_def, mm_checkNewParameter_L_def, mm_checkNewParameter_K_def,
    mm_checkNewParameter_R_def, mm_checkNewParameter_F_def, mm_gr_def] >>
  metis_tac[]
QED

(* aux for 10.16-c2: derivations keep the invariant *)
Theorem fagt_10_16_c2_aux_b_star:
  !G H. attr_gt_star mm_sig mm_SD I mm_TG mm_P G H ==> c1016b_INV G ==> c1016b_INV H
Proof
  REWRITE_TAC[attr_gt_star_def] >> ho_match_mp_tac RTC_INDUCT >> conj_tac
  >- REWRITE_TAC[] >>
  BETA_TAC >> rpt strip_tac >> first_x_assum irule
  >- (qpat_x_assum `attr_gt_direct _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [attr_gt_direct_def]) >>
      drule fagt_10_16_c2_aux_b_prods >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
      metis_tac[fagt_10_16_c2_aux_b_step]) >>
  metis_tac[fagt_10_16_c2_aux_b_iso]
QED

(* aux for 10.16-c2: every graph of the language has the facts *)
Theorem fagt_10_16_c2_aux_inv:
  !G. G IN typed_attr_language fagt_9_6_u1 ==> c1016_inv (FST (FST G)) (FST (SND G))
Proof
  simp[fagt_9_6_u1_def, fagt_9_4_lang_def] >> rpt strip_tac >>
  irule fagt_10_16_c2_aux_b_INVinv >>
  metis_tac[fagt_10_16_c2_aux_b_star, fagt_10_16_c2_aux_b_base]
QED

(* aux for 10.16-c2: the overlap of a critical pair in the language has the facts *)
Theorem fagt_10_16_c2_aux_invK:
  !p1 p2 Q o1 o2. c1016_lcp p1 p2 Q o1 o2 ==> c1016_inv (FST (FST Q)) (FST (SND Q))
Proof
  REWRITE_TAC[c1016_lcp_def] >> rpt strip_tac >>
  metis_tac[fagt_10_16_c2_aux_b_sub, fagt_10_16_c2_aux_inv]
QED
