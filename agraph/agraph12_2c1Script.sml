Theory agraph12_2c1

Ancestors agraph12_2c3 agraph4_11c8 agraph12_2c2 algB_11on agraph12_1 hlr7_2 agraph11_3 graph2_3 agraph9_21c3 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_11c1 algB_11 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.2-c1: one graph node v, data nodes the carriers of D *)
Definition c122a_P_def:
  c122a_P (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := ({} : 'ena set); EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. ARB); targetNA := (\e. ARB);
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c1: node v with attribute edges Es from v to tgt *)
Definition c122a_C_def:
  c122a_C (Sd : 's set) (D : ('a,'o,'s) alg) (v : 'vg) (Es : 'ena set) (tgt : 'ena -> 'a) =
    <| VG := {v}; EG := ({} : 'eg set);
       VD := BIGUNION (IMAGE D.carrier Sd);
       ENA := Es; EEA := ({} : 'eea set);
       sourceG := (\e. ARB); targetG := (\e. ARB);
       sourceNA := (\e. v); targetNA := tgt;
       sourceEA := (\e. ARB); targetEA := (\e. ARB) |>
End

(* aux for 12.2-c1: a morphism of AGraphs_ATG, unpacked with its components *)
Theorem fagt_12_2_c1_aux_unp:
  !SIG Sd zc TG P A tP G D tG M.
    M IN (AGraphs_ATG SIG Sd zc TG).hom ((P,A),tP) ((G,D),tG) ==>
    ?m0 m1. M = (((P,A),tP), ((m0,m1), ((G,D),tG))) /\
      is_egmor P G m0 /\ is_hom SIG A D m1 /\
      (!x. x IN P.VG ==> (FST tG).fVG (m0.fVG x) = (FST tP).fVG x) /\
      (!e. e IN P.ENA ==> (FST tG).fENA (m0.fENA e) = (FST tP).fENA e)
Proof
  rpt gen_tac >> PairCases_on `tP` >> PairCases_on `tG` >>
  simp[fagt_12_2_c2_aux_hom] >> strip_tac >>
  PairCases_on `m` >> gvs[] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  qpat_x_assum `egmor_comp _ _ _ = _` mp_tac >>
  simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  metis_tac[]
QED

(* aux for 12.2-c1: morphisms of AGraphs out of P over T_DSIG are fixed by the image of v *)
Theorem fagt_12_2_c1_aux_uniq0:
  !SIG Sd T0 i0 v Q f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    f IN (AGraphs SIG Sd).hom (c122a_P Sd T0 v, T0) Q /\
    g IN (AGraphs SIG Sd).hom (c122a_P Sd T0 v, T0) Q /\
    (FST f).fVG v = (FST g).fVG v ==> f = g
Proof
  rpt gen_tac >> PairCases_on `f` >> PairCases_on `g` >> PairCases_on `Q` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
  `f1 = g1` by metis_tac[fagt_12_2_c2_aux_init] >>
  fs[fagt_8_1_egmor_def, c122a_P_def] >>
  simp[egmor_component_equality, FUN_EQ_THM] >> rpt conj_tac >> gen_tac >>
  TRY (simp[] >> NO_TAC)
  >- (Cases_on `x = v` >> simp[])
  >> Cases_on `?s. s IN Sd /\ x IN T0.carrier s`
  >- (fs[] >> metis_tac[])
  >> `f0.fVD x = ARB /\ g0.fVD x = ARB` suffices_by simp[] >>
  conj_tac >> first_x_assum irule >> metis_tac[]
QED

(* aux for 12.2-c1: the same in AGraphs_ATG *)
Theorem fagt_12_2_c1_aux_uniq:
  !SIG Sd zc TG T0 i0 v tP Q f g.
    wf_sig SIG /\ is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    f IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP) Q /\
    g IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP) Q /\
    (FST (FST (SND f))).fVG v = (FST (FST (SND g))).fVG v ==> f = g
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> fs[] >> metis_tac[fagt_12_2_c1_aux_uniq0]
QED

(* aux for 12.2-c1: the graph-node part of a composite in AGraphs_ATG *)
Theorem fagt_12_2_c1_aux_compv:
  !SIG Sd zc TG X Y Z f g x.
    f IN (AGraphs_ATG SIG Sd zc TG).hom X Y /\ g IN (AGraphs_ATG SIG Sd zc TG).hom Y Z /\
    x IN (FST (FST X)).VG ==>
    (FST (FST (SND ((AGraphs_ATG SIG Sd zc TG).comp X Y Z g f)))).fVG x =
    (FST (FST (SND g))).fVG ((FST (FST (SND f))).fVG x)
Proof
  rw[fagt_8_8_def, fagt_A_5_def] >> simp[fagt_8_6_def, egmor_comp_def]
QED

(* aux for 12.2-c1: PC(a) for P one node v says every node of v's type extends to an M'_2 morphism from C *)
Theorem fagt_12_2_c1_aux_core:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph) T0 i0 v tP Cg TX tC a G D tG.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    Cg.VG = {v} /\
    ((c122a_P Sd T0 v, T0), tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((Cg,TX),tC) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP) ((Cg,TX),tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v, T0), tP) ((Cg,TX),tC) a) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = (FST tC).fVG v ==>
         ?q. q IN (AGraphs_ATG SIG Sd zc TG).hom ((Cg,TX),tC) ((G,D),tG) /\
             q IN agM2 SIG Sd zc TG /\ (FST (FST (SND q))).fVG v = w)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
     fs[fagt_8_12_aux_cat, fagt_8_7_atg_def, fagt_8_6_def]) >>
  `v IN (c122a_P Sd T0 v).VG` by simp[c122a_P_def] >>
  `(FST (FST (SND a))).fVG v = v /\ (FST tC).fVG v = (FST tP).fVG v` by
    (drule fagt_12_2_c1_aux_unp >> strip_tac >>
     `m0.fVG v IN Cg.VG` by
       (qpat_x_assum `is_egmor _ _ m0` mp_tac >> simp[fagt_8_1_egmor_def, c122a_P_def]) >>
     `m0.fVG v = v` by gvs[] >>
     qpat_x_assum `!x. x IN (c122a_P Sd T0 v).VG ==> _` (qspec_then `v` mp_tac) >>
     simp[c122a_P_def]) >>
  rewrite_tac[fagt_12_1_def, fagt_7_2_def] >> asm_rewrite_tac[] >> eq_tac
  >- (rpt strip_tac >>
      `is_attr_graph SIG Sd G D` by fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
      `is_alg SIG D` by fs[fagt_8_4_def] >>
      `is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) D (eval_hom SIG D)` by
        (irule fagt_B_16_aux_evh >> fs[]) >>
      qpat_x_assum `is_hom SIG _ T0 i0` mp_tac >>
      qpat_x_assum `!s. BIJ (i0 s) _ _` mp_tac >>
      rpt strip_tac >>
      drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
      `is_hom SIG T0 D (\s x. if x IN T0.carrier s then eval_hom SIG D s (k s x) else ARB)` by
        (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
      qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `c122a_P Sd T0 v : ('eea,'eg,'ena,'vd,'vg) egraph`, `T0`, `tP`, `G`, `D`, `tG`,
                   `\x. if x = v then w else ARB`, `\e:'ena. ARB:'ena`,
                   `\s x. if x IN T0.carrier s then eval_hom SIG D s (k s x) else ARB`]
        mp_tac fagt_12_2_c3_aux_mk >>
      impl_tac
      >- (simp[c122a_P_def, INJ_DEF] >> rw[] >> gvs[]) >>
      strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      qexists_tac `q` >> simp[] >>
      `(FST (FST (SND ((AGraphs_ATG SIG Sd zc TG).comp ((c122a_P Sd T0 v,T0),tP)
          ((Cg,TX),tC) ((G,D),tG) q a)))).fVG v =
       (FST (FST (SND q))).fVG ((FST (FST (SND a))).fVG v)` by
        (irule fagt_12_2_c1_aux_compv >> simp[c122a_P_def] >> metis_tac[]) >>
      gvs[c122_mor_def])
  >- (rpt strip_tac >>
      drule fagt_12_2_c1_aux_unp >> strip_tac >>
      `m0.fVG v IN G.VG /\ (FST tG).fVG (m0.fVG v) = (FST tP).fVG v` by
        (fs[fagt_8_1_egmor_def, c122a_P_def] >> metis_tac[]) >>
      qpat_x_assum `!w. w IN G.VG /\ _ ==> _` (qspec_then `m0.fVG v` mp_tac) >>
      impl_tac >- simp[] >>
      strip_tac >> qexists_tac `q` >> simp[] >>
      `(AGraphs_ATG SIG Sd zc TG).comp ((c122a_P Sd T0 v,T0),tP) ((Cg,TX),tC) ((G,D),tG) q a IN
       (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v,T0),tP) ((G,D),tG)` by
        (qpat_x_assum `is_category _` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
         first_x_assum irule >> simp[] >> metis_tac[]) >>
      `(FST (FST (SND ((AGraphs_ATG SIG Sd zc TG).comp ((c122a_P Sd T0 v,T0),tP)
          ((Cg,TX),tC) ((G,D),tG) q a)))).fVG v =
       (FST (FST (SND q))).fVG ((FST (FST (SND a))).fVG v)` by
        (irule fagt_12_2_c1_aux_compv >> simp[c122a_P_def] >> metis_tac[]) >>
      irule fagt_12_2_c1_aux_uniq >> simp[] >>
      qexistsl_tac [`((G,D),tG)`, `SIG`, `Sd`, `T0`, `TG`, `i0`, `tP`, `v`, `zc`] >>
      gvs[])
QED

(* aux for 12.2-c1: the free extension of an assignment into D, any carrier type *)
Theorem fagt_12_2_c1_aux_ext:
  !(SIG:('o,'s) alg_sig) (X:'s -> 'x set) (D:('d,'o,'s) alg) (asg:'s -> 'x -> 'd).
    wf_sig SIG /\ is_alg SIG D /\ (!s x. x IN X s ==> asg s x IN D.carrier s) ==>
    is_hom SIG (term_alg SIG X) D (b16_bar SIG X D asg) /\
    (!s x. x IN X s ==> b16_bar SIG X D asg s (TVar s x) = asg s x)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (ISPECL [``X:'s -> 'x set``, ``D:('d,'o,'s) alg``, ``asg:'s -> 'x -> 'd``]
            (CONJUNCT1 (UNDISCH (ISPEC ``SIG:('o,'s) alg_sig`` fagt_B_16)))) >>
  impl_tac >- simp[] >> simp[]
QED

(* aux for 12.2-c1: a node w with matching edges gives an M'_2 morphism from c122a_C *)
Theorem fagt_12_2_c1_aux_back:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   (X : 's -> 'x set) TX iX v Es tgt srt xv tC G D tG w nE.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    (!s. X s = {xv e | e IN Es /\ srt e = s}) /\
    (!e1 e2. e1 IN Es /\ e2 IN Es /\ srt e1 = srt e2 /\ xv e1 = xv e2 ==> e1 = e2) /\
    (!e. e IN Es ==> srt e IN Sd /\ tgt e = iX (srt e) (TVar (srt e) (xv e))) /\
    ((c122a_C Sd TX v Es tgt, TX), tC) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    w IN G.VG /\ (FST tG).fVG w = (FST tC).fVG v /\ INJ nE Es G.ENA /\
    (!e. e IN Es ==> G.sourceNA (nE e) = w /\ (FST tG).fENA (nE e) = (FST tC).fENA e) ==>
    ?q. q IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_C Sd TX v Es tgt, TX), tC) ((G,D),tG) /\
        q IN agM2 SIG Sd zc TG /\ (FST (FST (SND q))).fVG v = w
Proof
  rpt strip_tac >>
  qabbrev_tac `Cg = c122a_C Sd TX v Es tgt : ('eea,'eg,'ena,'vd,'vg) egraph` >>
  `is_attr_graph SIG Sd G D /\ is_attr_graph SIG Sd Cg TX` by
    fs[fagt_8_8_def, fagt_A_5_def, fagt_8_6_def] >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  `is_alg SIG D /\ Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  `Cg.VG = {v} /\ Cg.ENA = Es /\ Cg.sourceNA = (\e. v) /\ Cg.EG = {} /\ Cg.EEA = {} /\
   Cg.targetNA = tgt` by simp[Abbr `Cg`, c122a_C_def] >>
  `!e. e IN Es ==> TVar (srt e) (xv e) IN (term_alg SIG X).carrier (srt e)` by
    (rpt strip_tac >> `srt e IN SIG.sorts` by metis_tac[SUBSET_DEF] >>
     simp[fagt_B_15_def, fagt_B_13_def, wf_term_def, term_sort_def] >> metis_tac[]) >>
  `!e. e IN Es ==> tgt e IN TX.carrier (srt e)` by
    (rpt strip_tac >> `tgt e = iX (srt e) (TVar (srt e) (xv e))` by metis_tac[] >>
     fs[fagt_B_8_def]) >>
  `!e. e IN Es ==> nE e IN G.ENA` by fs[INJ_DEF] >>
  `!e. e IN Es ==> G.targetNA (nE e) IN D.carrier (srt e)` by
    (rpt strip_tac >>
     `TG.targetNA ((FST tC).fENA e) = zc (srt e)` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Cg`,`TX`,`tC`,`e`,`srt e`] mp_tac fagt_12_2_c3_aux_ty >>
        impl_tac >- simp[] >> metis_tac[]) >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`G`,`D`,`tG`,`nE e`,`srt e`] mp_tac fagt_12_2_c3_aux_ty >>
     impl_tac >- simp[] >> metis_tac[]) >>
  qabbrev_tac `asg = (\(s:'s) (x:'x). G.targetNA (nE (@e. e IN Es /\ srt e = s /\ xv e = x)))` >>
  `!s x. x IN X s ==> asg s x IN D.carrier s` by
    (rpt gen_tac >> simp[Abbr `asg`] >> strip_tac >>
     SELECT_ELIM_TAC >> metis_tac[]) >>
  `!e. e IN Es ==> asg (srt e) (xv e) = G.targetNA (nE e)` by
    (rpt strip_tac >> simp[Abbr `asg`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `is_hom SIG (term_alg SIG X) D (b16_bar SIG X D asg) /\
   (!s x. x IN X s ==> b16_bar SIG X D asg s (TVar s x) = asg s x)` by
    (irule fagt_12_2_c1_aux_ext >> simp[]) >>
  qabbrev_tac `h = b16_bar SIG X D asg` >>
  drule_all fagt_12_2_c2_aux_inv >> strip_tac >>
  `is_hom SIG TX D (\s x. if x IN TX.carrier s then h s (k s x) else ARB)` by
    (irule fagt_B_11_c1_aux_8 >> metis_tac[]) >>
  qabbrev_tac `f = (\s x. if x IN TX.carrier s then h s (k s x) else ARB)` >>
  `!e. e IN Es ==> f (srt e) (tgt e) = G.targetNA (nE e)` by
    (rpt strip_tac >> simp[Abbr `f`] >>
     `xv e IN X (srt e)` by (simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  `!s e x. s IN Sd /\ e IN Es /\ x IN TX.carrier (srt e) /\ x IN TX.carrier s ==> s = srt e` by
    (rpt strip_tac >> CCONTR_TAC >>
     qpat_x_assum `is_attr_graph SIG Sd Cg TX`
       (strip_assume_tac o REWRITE_RULE [fagt_8_4_def]) >>
     `DISJOINT (TX.carrier s) (TX.carrier (srt e))` by metis_tac[] >>
     fs[DISJOINT_ALT] >> metis_tac[]) >>
  qspecl_then [`SIG`, `Sd`, `zc`,`TG`, `Cg`, `TX`, `tC`, `G`, `D`, `tG`,
               `\x. if x = v then w else ARB`,
               `\e. if e IN Es then nE e else ARB`, `f`]
    mp_tac fagt_12_2_c3_aux_mk >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [] >> rpt conj_tac >>
      FIRST [rw[] >> NO_TAC,
             (fs[INJ_DEF] >> metis_tac[]) >> NO_TAC,
             (rpt strip_tac >> `s = srt e` by metis_tac[] >> metis_tac[]) >> NO_TAC]) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `q IN agM2 SIG Sd zc TG` >>
  qexists_tac `q` >> simp[Abbr `q`, c122_mor_def]
QED

(* aux for 12.2-c1: PC(a) for a one-node premise and a conclusion adding attribute edges Es *)
Theorem fagt_12_2_c1_aux_gen:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   T0 i0 (X : 's -> 'x set) TX iX v Es tgt srt xv tP tC a G D tG.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'y set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'y set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    (!s. X s = {xv e | e IN Es /\ srt e = s}) /\
    (!e1 e2. e1 IN Es /\ e2 IN Es /\ srt e1 = srt e2 /\ xv e1 = xv e2 ==> e1 = e2) /\
    (!e. e IN Es ==> srt e IN Sd /\ tgt e = iX (srt e) (TVar (srt e) (xv e))) /\
    ((c122a_P Sd T0 v, T0), tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122a_C Sd TX v Es tgt, TX), tC) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP)
                                         ((c122a_C Sd TX v Es tgt, TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v, T0), tP) ((c122a_C Sd TX v Es tgt, TX), tC) a) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = (FST tC).fVG v ==>
         ?nE. INJ nE Es G.ENA /\
              !e. e IN Es ==> G.sourceNA (nE e) = w /\ (FST tG).fENA (nE e) = (FST tC).fENA e)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `T0`, `i0`, `v`, `tP`, `c122a_C Sd TX v Es tgt : ('eea,'eg,'ena,'vd,'vg) egraph`,
               `TX`, `tC`, `a`, `G`, `D`, `tG`] mp_tac fagt_12_2_c1_aux_core >>
  impl_tac >- simp[c122a_C_def] >>
  strip_tac >> eq_tac >> rpt strip_tac
  >- (`!w. w IN G.VG /\ (FST tG).fVG w = (FST tC).fVG v ==>
         ?q. q IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_C Sd TX v Es tgt,TX),tC) ((G,D),tG) /\
             q IN agM2 SIG Sd zc TG /\ (FST (FST (SND q))).fVG v = w` by
        (qpat_x_assum `_ <=> _` (fn th => qpat_x_assum `agraph_con_sat _ _ _ _ _ _ _`
           (fn th2 => ACCEPT_TAC (EQ_MP th th2)))) >>
      pop_assum drule_all >> strip_tac >>
      drule fagt_12_2_c1_aux_unp >> strip_tac >> gvs[] >>
      qexists_tac `m0.fENA` >>
      fs[agM2_def, c122a_C_def, fagt_8_1_egmor_def] >> metis_tac[])
  >- (qpat_x_assum `_ <=> _` (fn th => rewrite_tac [th]) >> rpt strip_tac >>
      qpat_x_assum `!w. _ ==> ?nE. _` drule_all >> strip_tac >>
      qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `X`, `TX`, `iX`, `v`, `Es`, `tgt`, `srt`, `xv`,
                   `tC`, `G`, `D`, `tG`, `w`, `nE`] mp_tac fagt_12_2_c1_aux_back >>
      impl_tac >- simp[] >> metis_tac[])
QED

(* aux for 12.2-c1: the two-edge case, a node with edges of distinct types t1, t2 *)
Theorem fagt_12_2_c1_aux_two:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   T0 i0 (X : 's -> 'x set) TX iX v e1 e2 s1 s2 x1 x2 tP tC a G D tG Ty t1 t2.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 /\ e1 <> e2 /\ t1 <> t2 /\
    (!s. X s = if s = s1 then {x1} else if s = s2 then {x2} else EMPTY) /\
    ((c122a_P Sd T0 v, T0), tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122a_C Sd TX v {e1; e2}
        (\e. if e = e1 then iX s1 (TVar s1 x1) else iX s2 (TVar s2 x2)), TX), tC) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC).fVG v = Ty /\ (FST tC).fENA e1 = t1 /\ (FST tC).fENA e2 = t2 /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP)
           ((c122a_C Sd TX v {e1; e2}
              (\e. if e = e1 then iX s1 (TVar s1 x1) else iX s2 (TVar s2 x2)), TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v, T0), tP)
          ((c122a_C Sd TX v {e1; e2}
              (\e. if e = e1 then iX s1 (TVar s1 x1) else iX s2 (TVar s2 x2)), TX), tC) a) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = Ty ==>
         ?n1 n2. n1 IN G.ENA /\ G.sourceNA n1 = w /\ (FST tG).fENA n1 = t1 /\
                 n2 IN G.ENA /\ G.sourceNA n2 = w /\ (FST tG).fENA n2 = t2)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `T0`, `i0`, `X`, `TX`, `iX`, `v`, `{e1; e2}`,
               `\e. if e = e1 then iX s1 (TVar s1 x1) else iX s2 (TVar s2 x2)`,
               `\e. if e = e1 then s1 else s2`, `\e. if e = e1 then x1 else x2`,
               `tP`, `tC`, `a`, `G`, `D`, `tG`] mp_tac fagt_12_2_c1_aux_gen >>
  impl_tac
  >- (simp[] >> rpt conj_tac
      >- (gen_tac >> simp[EXTENSION] >> rw[] >> metis_tac[])
      >- (rw[] >> gvs[])
      >- (rw[] >> simp[])) >>
  disch_then (fn th => rewrite_tac [th]) >> gvs[] >> eq_tac >> rpt strip_tac
  >- (first_x_assum drule_all >> strip_tac >>
      qexistsl_tac [`nE e1`, `nE e2`] >>
      `nE e1 IN G.ENA /\ nE e2 IN G.ENA` by metis_tac[INJ_DEF, IN_INSERT] >> metis_tac[])
  >- (first_x_assum drule_all >> strip_tac >>
      qexists_tac `\e. if e = e1 then n1 else n2` >>
      simp[INJ_DEF] >> rw[] >> gvs[] >> metis_tac[])
QED

(* aux for 12.2-c1: the one-edge case *)
Theorem fagt_12_2_c1_aux_one:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   T0 i0 (X : 's -> 'x set) TX iX v e1 s1 x1 tP tC a G D tG Ty t1.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    s1 IN Sd /\ (!s. X s = if s = s1 then {x1} else EMPTY) /\
    ((c122a_P Sd T0 v, T0), tP) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122a_C Sd TX v {e1} (\e. iX s1 (TVar s1 x1)), TX), tC) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC).fVG v = Ty /\ (FST tC).fENA e1 = t1 /\
    a IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v, T0), tP)
           ((c122a_C Sd TX v {e1} (\e. iX s1 (TVar s1 x1)), TX), tC) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v, T0), tP)
          ((c122a_C Sd TX v {e1} (\e. iX s1 (TVar s1 x1)), TX), tC) a) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = Ty ==>
         ?n. n IN G.ENA /\ G.sourceNA n = w /\ (FST tG).fENA n = t1)
Proof
  rpt strip_tac >>
  qspecl_then [`SIG`, `Sd`, `zc`, `TG`, `T0`, `i0`, `X`, `TX`, `iX`, `v`, `{e1}`,
               `\e:'ena. iX s1 (TVar s1 x1)`, `\e:'ena. s1`, `\e:'ena. x1`,
               `tP`, `tC`, `a`, `G`, `D`, `tG`] mp_tac fagt_12_2_c1_aux_gen >>
  impl_tac
  >- (simp[] >> gen_tac >> simp[EXTENSION] >> rw[] >>
      simp[GSPECIFICATION] >> metis_tac[]) >>
  disch_then (fn th => rewrite_tac [th]) >> gvs[] >> eq_tac >> rpt strip_tac
  >- (first_x_assum drule_all >> strip_tac >>
      qexists_tac `nE e1` >> metis_tac[INJ_DEF, IN_INSERT])
  >- (first_x_assum drule_all >> strip_tac >>
      qexists_tac `\e. n` >> gvs[INJ_DEF])
QED

(* Claim 12.2-c1 p239 l3 | deps: Def 12.1, Ex 8.9 | proof: book *)
Theorem fagt_12_2_c1:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'vd,'vg) egraph)
   Method Class mname noOfPars cname str nat
   T0 i0 (X1 : 's -> 'x set) TX1 iX1 (X2 : 's -> 'x set) TX2 iX2 m n ptype
   v1 e1 e2 tP1 tC1 a1 v2 e3 tP2 tC2 a2 G D tG.
    wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    is_hom SIG (term_alg SIG (\s. (EMPTY:'x set))) T0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (\s. (EMPTY:'x set))).carrier s) (T0.carrier s)) /\
    is_hom SIG (term_alg SIG X1) TX1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (TX1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) TX2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (TX2.carrier s)) /\
    str IN Sd /\ nat IN Sd /\ str <> nat /\ e1 <> e2 /\ mname <> noOfPars /\
    (!s. X1 s = if s = str then {m} else if s = nat then {n} else EMPTY) /\
    (!s. X2 s = if s = str then {ptype} else EMPTY) /\
    ((c122a_P Sd T0 v1, T0), tP1) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122a_C Sd TX1 v1 {e1; e2}
        (\e. if e = e1 then iX1 str (TVar str m) else iX1 nat (TVar nat n)), TX1), tC1) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC1).fVG v1 = Method /\ (FST tC1).fENA e1 = mname /\ (FST tC1).fENA e2 = noOfPars /\
    a1 IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v1, T0), tP1)
            ((c122a_C Sd TX1 v1 {e1; e2}
               (\e. if e = e1 then iX1 str (TVar str m) else iX1 nat (TVar nat n)), TX1), tC1) /\
    ((c122a_P Sd T0 v2, T0), tP2) IN (AGraphs_ATG SIG Sd zc TG).obj /\
    ((c122a_C Sd TX2 v2 {e3} (\e. iX2 str (TVar str ptype)), TX2), tC2) IN
      (AGraphs_ATG SIG Sd zc TG).obj /\
    (FST tC2).fVG v2 = Class /\ (FST tC2).fENA e3 = cname /\
    a2 IN (AGraphs_ATG SIG Sd zc TG).hom ((c122a_P Sd T0 v2, T0), tP2)
            ((c122a_C Sd TX2 v2 {e3} (\e. iX2 str (TVar str ptype)), TX2), tC2) /\
    ((G,D),tG) IN (AGraphs_ATG SIG Sd zc TG).obj ==>
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v1, T0), tP1)
          ((c122a_C Sd TX1 v1 {e1; e2}
             (\e. if e = e1 then iX1 str (TVar str m) else iX1 nat (TVar nat n)), TX1), tC1) a1) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = Method ==>
         ?n1 n2. n1 IN G.ENA /\ G.sourceNA n1 = w /\ (FST tG).fENA n1 = mname /\
                 n2 IN G.ENA /\ G.sourceNA n2 = w /\ (FST tG).fENA n2 = noOfPars) /\
    (agraph_con_sat SIG Sd zc TG (agM2 SIG Sd zc TG) ((G,D),tG)
       (con_atom ((c122a_P Sd T0 v2, T0), tP2)
          ((c122a_C Sd TX2 v2 {e3} (\e. iX2 str (TVar str ptype)), TX2), tC2) a2) <=>
     !w. w IN G.VG /\ (FST tG).fVG w = Class ==>
         ?n3. n3 IN G.ENA /\ G.sourceNA n3 = w /\ (FST tG).fENA n3 = cname)
Proof
  rpt strip_tac
  >- (irule fagt_12_2_c1_aux_two >> simp[] >>
      metis_tac[])
  >- (irule fagt_12_2_c1_aux_one >> simp[] >>
      metis_tac[])
QED
