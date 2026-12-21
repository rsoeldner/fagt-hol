Theory agraph10_5u2

Ancestors agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* V*, E_G*: dangling and identification points of f : G -> H *)
Definition bnd_star_vg_def:
  bnd_star_vg G H f = dp_vg G H f UNION ip_vg G f
End

Definition bnd_star_eg_def:
  bnd_star_eg G H f = dp_eg G H f UNION ip_eg G f
End

(* attributed subgraph B' of G with the same algebra and V_D containing the four sets *)
Definition bnd_member_def:
  bnd_member SIG Sd G H f B' <=>
    is_attr_graph SIG Sd B' (SND G) /\ B'.VD = (FST G).VD /\
    B'.VG SUBSET (FST G).VG /\ B'.EG SUBSET (FST G).EG /\
    B'.ENA SUBSET (FST G).ENA /\ B'.EEA SUBSET (FST G).EEA /\
    (!e. e IN B'.EG ==> B'.sourceG e = (FST G).sourceG e /\
                        B'.targetG e = (FST G).targetG e) /\
    (!e. e IN B'.ENA ==> B'.sourceNA e = (FST G).sourceNA e /\
                         B'.targetNA e = (FST G).targetNA e) /\
    (!e. e IN B'.EEA ==> B'.sourceEA e = (FST G).sourceEA e /\
                         B'.targetEA e = (FST G).targetEA e) /\
    bnd_star_vg G H f SUBSET B'.VG /\ bnd_star_eg G H f SUBSET B'.EG /\
    ip_ena G f SUBSET B'.ENA /\ ip_eea G f SUBSET B'.EEA
End

(* the boundary graph B: intersection of all such B' *)
Definition bnd_graph_def:
  bnd_graph SIG Sd G H f =
    <| VG := {v | v IN (FST G).VG /\ !B'. bnd_member SIG Sd G H f B' ==> v IN B'.VG};
       VD := (FST G).VD;
       EG := {v | v IN (FST G).EG /\ !B'. bnd_member SIG Sd G H f B' ==> v IN B'.EG};
       ENA := {v | v IN (FST G).ENA /\ !B'. bnd_member SIG Sd G H f B' ==> v IN B'.ENA};
       EEA := {v | v IN (FST G).EEA /\ !B'. bnd_member SIG Sd G H f B' ==> v IN B'.EEA};
       sourceG := (FST G).sourceG; targetG := (FST G).targetG;
       sourceNA := (FST G).sourceNA; targetNA := (FST G).targetNA;
       sourceEA := (FST G).sourceEA; targetEA := (FST G).targetEA |>
End

(* aux for 10.5-u2 *)
Theorem fagt_10_5_u2_aux_wf:
  bnd_member SIG Sd (GG,D) H f B' ==>
  (!e. e IN B'.EG ==> GG.sourceG e IN B'.VG /\ GG.targetG e IN B'.VG) /\
  (!e. e IN B'.ENA ==> GG.sourceNA e IN B'.VG /\ GG.targetNA e IN GG.VD) /\
  (!e. e IN B'.EEA ==> GG.sourceEA e IN B'.EG /\ GG.targetEA e IN GG.VD)
Proof
  strip_tac >> fs[bnd_member_def, fagt_8_4_def, fagt_8_1_def] >>
  rpt conj_tac >> rpt strip_tac >> res_tac >> metis_tac[]
QED

(* Constr 10.5-u2 p212 l13 | deps: Def 10.5, Def 8.1, Def 8.6, Def 9.8 | proof: own *)
Theorem fagt_10_5_u2:
  G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
  f IN (AGraphs SIG Sd).hom G H ==>
  bnd_member SIG Sd G H f (bnd_graph SIG Sd G H f) /\
  (!B'. bnd_member SIG Sd G H f B' ==>
        (bnd_graph SIG Sd G H f).VG SUBSET B'.VG /\
        (bnd_graph SIG Sd G H f).EG SUBSET B'.EG /\
        (bnd_graph SIG Sd G H f).ENA SUBSET B'.ENA /\
        (bnd_graph SIG Sd G H f).EEA SUBSET B'.EEA)
Proof
  strip_tac >>
  `?GG D. G = (GG, D)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  `is_attr_graph SIG Sd GG D` by fs[fagt_8_6_def] >>
  `wf_egraph GG` by fs[fagt_8_4_def] >>
  conj_tac
  >- (`is_attr_graph SIG Sd (bnd_graph SIG Sd (GG,D) H f) D` by
        (fs[fagt_8_4_def] >> rpt conj_tac
         >- (simp[fagt_8_1_def, bnd_graph_def] >> rpt conj_tac >> rpt strip_tac >>
             fs[fagt_8_1_def] >> res_tac >> imp_res_tac fagt_10_5_u2_aux_wf >> rfs[])
         >> fs[bnd_graph_def]) >>
      simp[bnd_member_def] >>
      simp[bnd_graph_def, SUBSET_DEF, bnd_star_vg_def, bnd_star_eg_def,
           dp_vg_def, ip_vg_def, dp_eg_def, ip_eg_def, ip_ena_def, ip_eea_def] >>
      rpt strip_tac >> gvs[] >>
      fs[bnd_member_def, bnd_star_vg_def, bnd_star_eg_def, SUBSET_DEF,
         dp_vg_def, ip_vg_def, dp_eg_def, ip_eg_def, ip_ena_def, ip_eea_def] >>
      metis_tac[])
  >- (simp[bnd_graph_def, SUBSET_DEF] >> rpt strip_tac >> res_tac)
QED
