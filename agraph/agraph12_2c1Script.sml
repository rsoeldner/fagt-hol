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
