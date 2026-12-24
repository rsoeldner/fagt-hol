Theory graph3_36

Ancestors graph3_32 graph3_31 graph3_30u1 graph3_30u2 graph3_31u1 graph2_3 graph3_2 graph3_1 graph2_2 graph2_1 algC_1 algC_1u1 catA_1b catA_1 relation

(* aux for 3.36: an applicable production gives a direct step, as graph pushouts exist *)
Theorem fagt_3_36_aux_step:
  !P (G : ('v,'e) graph) L K0 R l r m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
    (L,K0,R,l,r) IN P /\ applicable L K0 R l r G m ==>
    ?H. gt_direct P G H
Proof
  rpt strip_tac >> fs[fagt_3_7_def, fagt_3_1_def] >>
  `wf_graph D /\ is_gmor K0 D k` by
    (qpat_x_assum `is_pushout Graphs _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     fs[Graphs_def]) >>
  `is_gmor K0 R r` by fs[fagt_2_4_inj_def] >>
  `?H g n. gpo K0 R D r k H g n` by
    (metis_tac[fagt_2_17_aux_gex]) >>
  `is_pushout Graphs (K0,R,D,H) (r,k) (g,n)` by
    (irule fagt_2_17_aux_graphs >> simp[]) >>
  `m IN Graphs.hom L G` by
    (qpat_x_assum `is_pushout Graphs (_,L,_,_) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >> fs[]) >>
  qexists_tac `H` >>
  rw[gt_direct_def, fagt_3_2_def, fagt_3_1_def] >>
  qexistsl_tac [`L`,`K0`,`R`,`l`,`r`,`m`,`D`,`k`,`f`,`n`,`g`] >>
  simp[fagt_3_1_def]
QED

(* aux for 3.36: a wellformed graph has a terminating transformation, by induction on the step order *)
Theorem fagt_3_36_aux_ex:
  !P. INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
      gts_terminating (P : (('v,'e) graph # ('v,'e) graph # ('v,'e) graph #
                            ('v,'v,'e,'e) gmor # ('v,'v,'e,'e) gmor) set) ==>
      !G. wf_graph G ==> ?H. gt_terminating P G H
Proof
  rpt strip_tac >>
  `terminating (gt_direct P)` by fs[fagt_C_1_u1_def, fagt_3_31_u1_def] >>
  qspecl_then [`gt_direct P`, `\G. wf_graph G ==> ?H. gt_terminating P G H`]
    mp_tac fagt_C_1 >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    Cases_on `?L K0 R l r m. (L,K0,R,l,r) IN P /\ applicable L K0 R l r n m`
    >- (fs[] >>
        drule_all fagt_3_36_aux_step >> strip_tac >>
        first_x_assum (qspec_then `H` mp_tac) >> simp[] >>
        impl_tac >- (`gt_star P n H` by
                       (rw[gt_star_def] >> irule RTC_SINGLE >> simp[]) >>
                     metis_tac[fagt_3_31_aux_wf]) >>
        strip_tac >> qexists_tac `H'` >>
        fs[gt_terminating_def, gt_star_def] >>
        irule RTC_TRANS >> qexists_tac `H` >> simp[] >>
        irule RTC_SINGLE >> simp[])
    >- (qexists_tac `n` >> rw[gt_terminating_def, gt_star_def] >> metis_tac[RTC_REFL])) >>
  metis_tac[]
QED

(* aux for 3.36: an applicable typed production gives a typed direct step *)
Theorem fagt_3_36_aux_tstep:
  !TG P (G : ('v,'e) graph) tG L tL K0 tK R tR l r m.
    INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
    ((L,tL),(K0,tK),(R,tR),l,r) IN P /\
    tapplicable TG L tL K0 tK R tR l r G tG m ==>
    ?H tH. tgt_direct TG P (G,tG) (H,tH)
Proof
  rpt strip_tac >> fs[fagt_3_7_tapplicable_def, is_tprod_def] >>
  qpat_x_assum `is_pushout (GraphsTG TG) _ _ _`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  fs[GraphsTG_def, fagt_2_6_mor_def] >>
  `is_gmor K0 R r` by fs[fagt_2_4_inj_def] >>
  `is_gmor K0 D k` by fs[fagt_2_6_def] >>
  `?H g n. gpo K0 R D r k H g n` by metis_tac[fagt_2_17_aux_gex] >>
  `is_pushout (GraphsTG TG) ((K0,tK),(R,tR),(D,tD),
      (H, gmed R D H g n tD tR)) (r,k) (g,n)` by
    (irule fagt_2_17_aux_tgpo >> rpt conj_tac >> fs[fagt_2_6_mor_def, fagt_2_6_def]) >>
  qexistsl_tac [`H`,`gmed R D H g n tD tR`] >>
  simp[tgt_direct_def, tdpo_step_def, is_tprod_def] >>
  qexistsl_tac [`L`,`tL`,`K0`,`tK`,`R`,`tR`,`l`,`r`,`m`,`D`,`tD`,`k`,`f`,`n`,`g`] >>
  rpt conj_tac >> TRY (fs[fagt_2_6_mor_def, fagt_2_6_def] >> NO_TAC) >>
  rw[fagt_A_17_def, GraphsTG_def, fagt_2_6_mor_def, fagt_2_6_def] >>
  fs[fagt_2_6_mor_def, fagt_2_6_def] >> metis_tac[]
QED

(* aux for 3.36: an object has a terminating typed transformation, by induction on the step order *)
Theorem fagt_3_36_aux_tex:
  !TG P. INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
      tgts_terminating TG
        (P : ((('v,'e) graph # ('v,'vt,'e,'et) gmor) #
              (('v,'e) graph # ('v,'vt,'e,'et) gmor) #
              (('v,'e) graph # ('v,'vt,'e,'et) gmor) #
              ('v,'v,'e,'e) gmor # ('v,'v,'e,'e) gmor) set) ==>
      !GG. GG IN (GraphsTG TG).obj ==> ?HH. tgt_terminating TG P GG HH
Proof
  rpt strip_tac >>
  `terminating (tgt_direct TG P)` by fs[fagt_C_1_u1_def, fagt_3_31_u1_typed_def] >>
  qspecl_then [`tgt_direct TG P`,
    `\GG. GG IN (GraphsTG TG).obj ==> ?HH. tgt_terminating TG P GG HH`]
    mp_tac fagt_C_1 >>
  impl_tac >- (simp[] >> rpt strip_tac >>
    Cases_on `?L tL K0 tK R tR l r m. ((L,tL),(K0,tK),(R,tR),l,r) IN P /\
                tapplicable TG L tL K0 tK R tR l r (FST n) (SND n) m`
    >- (fs[] >> PairCases_on `n` >> fs[] >>
        drule_all fagt_3_36_aux_tstep >> strip_tac >>
        first_x_assum (qspec_then `(H,tH)` mp_tac) >> simp[] >>
        impl_tac >- (`tgt_star TG P (n0,n1) (H,tH)` by
                       (rw[tgt_star_def] >> irule RTC_SINGLE >> simp[]) >>
                     metis_tac[fagt_3_31_aux_twf]) >>
        strip_tac >> qexists_tac `HH` >>
        fs[tgt_terminating_def, tgt_star_def] >>
        irule RTC_TRANS >> qexists_tac `(H,tH)` >> simp[] >>
        irule RTC_SINGLE >> simp[])
    >- (qexists_tac `n` >> rw[tgt_terminating_def, tgt_star_def] >>
        metis_tac[RTC_REFL])) >>
  metis_tac[]
QED

(* Thm 3.36 p62 l35 | deps: Lem 3.32, Lem 3.31, Def 3.30-u1, Def 3.30-u2, Def 3.31-u1, Def 3.2, Def 3.4 | proof: own *)
Theorem fagt_3_36:
  (!P. INFINITE univ(:'v) /\ INFINITE univ(:'e) /\
       gts_terminating (P : (('v,'e) graph # ('v,'e) graph # ('v,'e) graph #
                             ('v,'v,'e,'e) gmor # ('v,'v,'e,'e) gmor) set) /\
       is_locally_confluent_gts P ==>
       (!G. wf_graph G ==>
          (?H. gt_terminating P G H) /\
          !H1 H2. gt_terminating P G H1 /\ gt_terminating P G H2 ==>
                  ?i. iso Graphs H1 H2 i) /\
       (!G H1 H2. wf_graph G /\ gt_star P G H1 /\ gt_star P G H2 ==>
          ?H. gt_terminating P H1 H /\ gt_terminating P H2 H)) /\
  (!TG P. INFINITE univ(:'v) /\ INFINITE univ(:'e) /\ wf_graph TG /\
       tgts_terminating TG
         (P : ((('v,'e) graph # ('v,'vt,'e,'et) gmor) #
               (('v,'e) graph # ('v,'vt,'e,'et) gmor) #
               (('v,'e) graph # ('v,'vt,'e,'et) gmor) #
               ('v,'v,'e,'e) gmor # ('v,'v,'e,'e) gmor) set) /\
       is_tlocally_confluent_gts TG P ==>
       (!GG. GG IN (GraphsTG TG).obj ==>
          (?HH. tgt_terminating TG P GG HH) /\
          !HH1 HH2. tgt_terminating TG P GG HH1 /\ tgt_terminating TG P GG HH2 ==>
                    ?i. iso (GraphsTG TG) HH1 HH2 i) /\
       (!GG HH1 HH2. GG IN (GraphsTG TG).obj /\
          tgt_star TG P GG HH1 /\ tgt_star TG P GG HH2 ==>
          ?HH. tgt_terminating TG P HH1 HH /\ tgt_terminating TG P HH2 HH))
Proof
  conj_tac
  >- (gen_tac >> strip_tac >>
      `is_confluent_gts P` by metis_tac[fagt_3_32] >>
      conj_tac
      >- (gen_tac >> strip_tac >> conj_tac
          >- metis_tac[fagt_3_36_aux_ex]
          >- metis_tac[fagt_3_31, fagt_3_30_u2_def])
      >- (rpt strip_tac >>
          `?X. gt_star P H1 X /\ gt_star P H2 X` by
            metis_tac[fagt_3_30_u1_def] >>
          `wf_graph X` by metis_tac[fagt_3_31_aux_wf] >>
          `?H. gt_terminating P X H` by metis_tac[fagt_3_36_aux_ex] >>
          qexists_tac `H` >> fs[gt_terminating_def, gt_star_def] >>
          metis_tac[RTC_RTC]))
  >- (rpt gen_tac >> strip_tac >>
      `is_tconfluent_gts TG P` by metis_tac[fagt_3_32] >>
      conj_tac
      >- (gen_tac >> strip_tac >> conj_tac
          >- metis_tac[fagt_3_36_aux_tex]
          >- metis_tac[fagt_3_31_typed, fagt_3_30_u2_typed_def])
      >- (rpt strip_tac >>
          `?XX. tgt_star TG P HH1 XX /\ tgt_star TG P HH2 XX` by
            metis_tac[fagt_3_30_u1_typed_def] >>
          `XX IN (GraphsTG TG).obj` by metis_tac[fagt_3_31_aux_twf] >>
          `?HH. tgt_terminating TG P XX HH` by metis_tac[fagt_3_36_aux_tex] >>
          qexists_tac `HH` >> fs[tgt_terminating_def, tgt_star_def] >>
          metis_tac[RTC_RTC]))
QED
