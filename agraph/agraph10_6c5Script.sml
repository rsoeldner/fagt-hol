Theory agraph10_6c5

Ancestors agraph10_6c4 agraph10_5u2 agraph10_5 agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* aux for 10.6-c5 *)
Theorem fagt_10_6_c5_aux_three:
  !(a:'a set) x y z b.
    b = a UNION x UNION y UNION z ==>
    (a PSUBSET b <=> ~(x SUBSET a) \/ ~(y SUBSET a) \/ ~(z SUBSET a))
Proof
  rw[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 10.6-c5 *)
Theorem fagt_10_6_c5_aux_one:
  !(a:'a set) x b. b = a UNION x ==> (a PSUBSET b <=> ~(x SUBSET a))
Proof
  rw[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> metis_tac[]
QED

(* Claim 10.6-c5 p212 l20 | deps: Def 10.5, Constr 10.5-u2, Claim 10.6-c4 | proof: own *)
Theorem fagt_10_6_c5:
  G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
  f IN (AGraphs SIG Sd).hom G H ==>
  let B = bnd_graph SIG Sd G H f in
    B.VG = bnd_star_vg G H f UNION IMAGE (FST G).sourceG B.EG UNION
           IMAGE (FST G).targetG B.EG UNION
           IMAGE (FST G).sourceNA (ip_ena G f) /\
    B.EG = bnd_star_eg G H f UNION IMAGE (FST G).sourceEA (ip_eea G f) /\
    B.ENA = ip_ena G f /\
    B.EEA = ip_eea G f /\
    (bnd_star_vg G H f PSUBSET B.VG <=>
       ~(IMAGE (FST G).sourceG B.EG SUBSET bnd_star_vg G H f) \/
       ~(IMAGE (FST G).targetG B.EG SUBSET bnd_star_vg G H f) \/
       ~(IMAGE (FST G).sourceNA (ip_ena G f) SUBSET bnd_star_vg G H f)) /\
    (bnd_star_eg G H f PSUBSET B.EG <=>
       ~(IMAGE (FST G).sourceEA (ip_eea G f) SUBSET bnd_star_eg G H f))
Proof
  strip_tac >>
  drule_all fagt_10_6_c4 >> strip_tac >>
  drule_all fagt_10_5_u2 >> strip_tac >>
  `?GG D. G = (GG, D)` by metis_tac[pairTheory.pair_CASES] >> gvs[] >>
  `is_attr_graph SIG Sd GG D` by fs[fagt_8_6_def] >>
  `wf_egraph GG` by fs[fagt_8_4_def] >>
  qabbrev_tac `B = bnd_graph SIG Sd (GG,D) H f` >>
  qabbrev_tac `E0 = bnd_star_eg (GG,D) H f UNION IMAGE GG.sourceEA (ip_eea (GG,D) f)` >>
  qabbrev_tac `V0 = bnd_star_vg (GG,D) H f UNION IMAGE GG.sourceG E0 UNION
                    IMAGE GG.targetG E0 UNION IMAGE GG.sourceNA (ip_ena (GG,D) f)` >>
  qabbrev_tac `B0 = GG with <| VG := V0; EG := E0; ENA := ip_ena (GG,D) f;
                               EEA := ip_eea (GG,D) f |>` >>
  `ip_ena (GG,D) f SUBSET GG.ENA /\ ip_eea (GG,D) f SUBSET GG.EEA` by
    metis_tac[SUBSET_TRANS] >>
  `bnd_star_vg (GG,D) H f SUBSET GG.VG /\ bnd_star_eg (GG,D) H f SUBSET GG.EG` by
    metis_tac[SUBSET_TRANS] >>
  `E0 SUBSET GG.EG` by
    (fs[Abbr `E0`, SUBSET_DEF] >> rw[] >> fs[fagt_8_1_def]) >>
  `V0 SUBSET GG.VG` by
    (fs[Abbr `V0`, SUBSET_DEF] >> rw[] >> fs[fagt_8_1_def]) >>
  `wf_egraph B0` by
    (simp[fagt_8_1_def, Abbr `B0`] >> rpt conj_tac >> rpt strip_tac
     >- (simp[Abbr `V0`] >> metis_tac[])
     >- (simp[Abbr `V0`] >> metis_tac[])
     >- (simp[Abbr `V0`] >> metis_tac[])
     >- fs[fagt_8_1_def, SUBSET_DEF]
     >- (simp[Abbr `E0`] >> metis_tac[])
     >- fs[fagt_8_1_def, SUBSET_DEF]) >>
  `bnd_member SIG Sd (GG,D) H f B0` by
    (`is_attr_graph SIG Sd B0 D` by
       (qpat_x_assum `is_attr_graph SIG Sd GG D` mp_tac >>
        simp[fagt_8_4_def] >> strip_tac >> simp[Abbr `B0`] >> fs[Abbr `B0`]) >>
     simp[bnd_member_def] >> simp[Abbr `B0`] >> fs[] >>
     simp[Abbr `V0`, Abbr `E0`, SUBSET_DEF]) >>
  `B.VG SUBSET V0 /\ B.EG SUBSET E0 /\ B.ENA SUBSET ip_ena (GG,D) f /\
   B.EEA SUBSET ip_eea (GG,D) f` by
    (first_x_assum (qspec_then `B0` mp_tac) >> simp[Abbr `B0`]) >>
  `B.ENA = ip_ena (GG,D) f /\ B.EEA = ip_eea (GG,D) f` by
    metis_tac[SUBSET_ANTISYM] >>
  `(!e. e IN B.EG ==> GG.sourceG e IN B.VG /\ GG.targetG e IN B.VG) /\
   (!e. e IN B.ENA ==> GG.sourceNA e IN B.VG /\ GG.targetNA e IN GG.VD) /\
   (!e. e IN B.EEA ==> GG.sourceEA e IN B.EG /\ GG.targetEA e IN GG.VD)` by
    metis_tac[fagt_10_5_u2_aux_wf] >>
  `B.EG = E0` by
    (irule SUBSET_ANTISYM >> simp[] >> simp[Abbr `E0`] >>
     simp[SUBSET_DEF] >> rw[] >> metis_tac[]) >>
  `B.VG = V0` by
    (irule SUBSET_ANTISYM >> simp[] >> simp[Abbr `V0`] >>
     qpat_x_assum `B.EG = E0` (SUBST_ALL_TAC o SYM) >>
     simp[SUBSET_DEF] >> rw[] >> metis_tac[]) >>
  `B.VG = bnd_star_vg (GG,D) H f UNION IMAGE GG.sourceG B.EG UNION
          IMAGE GG.targetG B.EG UNION IMAGE GG.sourceNA (ip_ena (GG,D) f)` by
    (qpat_x_assum `B.EG = E0` SUBST1_TAC >>
     qpat_x_assum `B.VG = V0` SUBST1_TAC >> simp[Abbr `V0`]) >>
  `B.EG = bnd_star_eg (GG,D) H f UNION IMAGE GG.sourceEA (ip_eea (GG,D) f)` by
    (qpat_x_assum `B.EG = E0` SUBST1_TAC >> simp[Abbr `E0`]) >>
  simp[LET_THM] >>
  qpat_x_assum `B.VG = V0` (fn th => REWRITE_TAC[GSYM th]) >>
  qpat_x_assum `B.EG = E0` (fn th => REWRITE_TAC[GSYM th]) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (match_mp_tac fagt_10_6_c5_aux_three >> first_assum ACCEPT_TAC) >>
  match_mp_tac fagt_10_6_c5_aux_one >> first_assum ACCEPT_TAC
QED
