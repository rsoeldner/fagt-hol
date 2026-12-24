Theory graph3_32

Ancestors graph3_30u1 graph3_31u1 hlr6_25c1 catA_1b algC_1 algC_1u1 graph3_2 graph3_1 graph2_2 catA_1 relation

(* aux for 3.32: a step path starts with a step or is iso-only *)
Theorem fagt_3_32_aux_split:
  !St E. (!x y z. E x y /\ St y z ==> St x z) ==>
    !x y. RTC (\a b. St a b \/ E a b) x y ==>
      RTC E x y \/ ?k. St x k /\ RTC (\a b. St a b \/ E a b) k y
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac RTC_STRONG_INDUCT >> rw[] >> metis_tac[RTC_RULES]
QED

(* aux for 3.32: an iso-only path can be walked back *)
Theorem fagt_3_32_aux_back:
  !St E. (!x y. E x y ==> E y x) ==>
    !x y. RTC E x y ==> RTC (\a b. St a b \/ E a b) y x
Proof
  rpt gen_tac >> strip_tac >>
  ho_match_mp_tac RTC_INDUCT >> rw[] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >> simp[] >>
  qexists_tac `x'` >> simp[]
QED

(* aux for 3.32: Newman's lemma for steps closed under a symmetric iso relation *)
Theorem fagt_3_32_aux_newman:
  !St E. terminating St /\ (!x y. E x y ==> E y x) /\
    (!x y z. E x y /\ St y z ==> St x z) /\
    (!x y1 y2. St x y1 /\ St x y2 ==>
       ?z. RTC (\a b. St a b \/ E a b) y1 z /\ RTC (\a b. St a b \/ E a b) y2 z) ==>
    !x y1 y2. RTC (\a b. St a b \/ E a b) x y1 /\ RTC (\a b. St a b \/ E a b) x y2 ==>
      ?z. RTC (\a b. St a b \/ E a b) y1 z /\ RTC (\a b. St a b \/ E a b) y2 z
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `T0 = \a b. St a b \/ E a b` >>
  ho_match_mp_tac fagt_C_1 >> qexists_tac `St` >> simp[] >>
  rpt strip_tac >>
  `!y. RTC E x y ==> RTC T0 y x` by
    (rw[Abbr`T0`] >> irule fagt_3_32_aux_back >> metis_tac[]) >>
  `RTC E x y1 \/ ?k. St x k /\ RTC T0 k y1` by
    (simp[Abbr`T0`] >> irule fagt_3_32_aux_split >> metis_tac[]) >>
  `RTC E x y2 \/ ?k. St x k /\ RTC T0 k y2` by
    (simp[Abbr`T0`] >> irule fagt_3_32_aux_split >> metis_tac[])
  >- metis_tac[RTC_RTC, RTC_REFL]
  >- metis_tac[RTC_RTC, RTC_REFL]
  >- metis_tac[RTC_RTC, RTC_REFL] >>
  `?w. RTC T0 k w /\ RTC T0 k' w` by metis_tac[] >>
  `?z1. RTC T0 y1 z1 /\ RTC T0 w z1` by metis_tac[] >>
  `?z. RTC T0 y2 z /\ RTC T0 z1 z` by metis_tac[RTC_RTC] >>
  metis_tac[RTC_RTC]
QED

(* aux for 3.32: Newman's lemma with the closure relation named *)
Theorem fagt_3_32_aux_newman2:
  !St E T0. T0 = (\a b. St a b \/ E a b) /\ terminating St /\
    (!x y. E x y ==> E y x) /\ (!x y z. E x y /\ St y z ==> St x z) /\
    (!x y1 y2. St x y1 /\ St x y2 ==> ?z. RTC T0 y1 z /\ RTC T0 y2 z) ==>
    !x y1 y2. RTC T0 x y1 /\ RTC T0 x y2 ==> ?z. RTC T0 y1 z /\ RTC T0 y2 z
Proof
  rpt gen_tac >> strip_tac >> gvs[] >>
  qspecl_then [`St`,`E`] mp_tac fagt_3_32_aux_newman >>
  impl_tac >- metis_tac[] >> simp[]
QED

(* aux for 3.32: a direct step may start from any isomorphic graph *)
Theorem fagt_3_32_aux_iso_step:
  !P (G : ('v,'e) graph) G' H i.
    iso Graphs G G' i /\ gt_direct P G' H ==> gt_direct P G H
Proof
  rw[gt_direct_def, fagt_3_2_def, fagt_A_9_def] >>
  qexistsl_tac [`L`,`K'`,`R`,`l`,`r`, `Graphs.comp L G' G j m`, `D`, `k`,
                `Graphs.comp D G' G j f`, `n`, `g`] >>
  `is_category Graphs` by simp[fagt_2_12_c2] >>
  `L IN Graphs.obj /\ D IN Graphs.obj` by
    metis_tac[fagt_A_17_def] >>
  simp[] >> conj_tac
  >- (irule fagt_6_25_c1_aux_hom_comp >> simp[fagt_2_12_c2] >> metis_tac[])
  >- (irule fagt_6_25_c1_aux_pushout_tgt >> simp[fagt_2_12_c2] >> metis_tac[])
QED

(* aux for 3.32: isomorphism of objects is symmetric *)
Theorem fagt_3_32_aux_iso_sym:
  !(C : ('o,'m) cat) A B i. iso C A B i ==> ?j. iso C B A j
Proof
  rw[fagt_A_9_def] >> metis_tac[]
QED

(* aux for 3.32: a typed direct step may start from any isomorphic typed graph *)
Theorem fagt_3_32_aux_tiso_step:
  !TG P GG GG' HH i.
    iso (GraphsTG TG) GG GG' i /\ tgt_direct TG P GG' HH ==> tgt_direct TG P GG HH
Proof
  rpt gen_tac >> PairCases_on `GG` >> PairCases_on `GG'` >> PairCases_on `HH` >>
  rw[tgt_direct_def, tdpo_step_def, fagt_A_9_def] >>
  qexistsl_tac [`L`,`tL`,`K'`,`tK`,`R`,`tR`,`l`,`r`,
                `(GraphsTG TG).comp (L,tL) (GG'0,GG'1) (GG0,GG1) j m`, `D`, `tD`, `k`,
                `(GraphsTG TG).comp (D,tD) (GG'0,GG'1) (GG0,GG1) j f`, `n`, `g`] >>
  `is_category (GraphsTG TG)` by simp[fagt_2_12_c3] >>
  `(L,tL) IN (GraphsTG TG).obj /\ (D,tD) IN (GraphsTG TG).obj` by
    metis_tac[fagt_A_17_def] >>
  simp[] >> conj_tac
  >- (irule fagt_6_25_c1_aux_hom_comp >> simp[fagt_2_12_c3] >> metis_tac[])
  >- (irule fagt_6_25_c1_aux_pushout_tgt >> simp[fagt_2_12_c3] >> metis_tac[])
QED

(* Lem 3.32 p60 l17 | deps: Def 3.30-u1, Def 3.31-u1, Def 6.24, Lem 6.25 | proof: own *)
Theorem fagt_3_32:
  (!P. gts_terminating P /\ is_locally_confluent_gts P ==>
       is_confluent_gts (P : (('v,'e) graph # ('v,'e) graph # ('v,'e) graph #
                               ('v,'v,'e,'e) gmor # ('v,'v,'e,'e) gmor) set)) /\
  (!TG P. tgts_terminating TG P /\ is_tlocally_confluent_gts TG P ==>
          is_tconfluent_gts TG P)
Proof
  conj_tac >> rpt strip_tac
  >- (rw[fagt_3_30_u1_def, gt_star_def] >>
      qspecl_then [`gt_direct P`, `\a b. ?i. iso Graphs a b i`,
        `\G1 H1. gt_direct P G1 H1 \/ ?i. iso Graphs G1 H1 i`]
        mp_tac fagt_3_32_aux_newman2 >>
      impl_tac
      >- (rpt conj_tac
          >- simp[]
          >- fs[fagt_C_1_u1_def, fagt_3_31_u1_def]
          >- metis_tac[fagt_3_32_aux_iso_sym]
          >- metis_tac[fagt_3_32_aux_iso_step]
          >- (fs[fagt_3_30_u1_local_def, gt_star_def] >> metis_tac[]))
      >- metis_tac[])
  >- (rw[fagt_3_30_u1_typed_def, tgt_star_def] >>
      qspecl_then [`tgt_direct TG P`, `\a b. ?i. iso (GraphsTG TG) a b i`,
        `\G1 H1. tgt_direct TG P G1 H1 \/ ?i. iso (GraphsTG TG) G1 H1 i`]
        mp_tac fagt_3_32_aux_newman2 >>
      impl_tac
      >- (rpt conj_tac
          >- simp[]
          >- fs[fagt_C_1_u1_def, fagt_3_31_u1_typed_def]
          >- metis_tac[fagt_3_32_aux_iso_sym]
          >- metis_tac[fagt_3_32_aux_tiso_step]
          >- (fs[fagt_3_30_u1_tlocal_def, tgt_star_def] >> metis_tac[]))
      >- metis_tac[])
QED
