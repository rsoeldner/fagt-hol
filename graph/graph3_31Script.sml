Theory graph3_31

Ancestors graph3_32 hlr6_25c1 graph3_30u2 graph3_30u1 hlr5_2 graph3_2 graph2_2 graph2_1 catA_1b catA_1

(* aux for 3.31: a direct step from G makes some production applicable to G *)
Theorem fagt_3_31_aux_direct:
  !P (G : ('v,'e) graph) H.
    gt_direct P G H ==>
    ?L K R l r m. (L,K,R,l,r) IN P /\ applicable L K R l r G m
Proof
  rw[gt_direct_def, fagt_3_2_def, fagt_3_7_def] >> metis_tac[]
QED

(* aux for 3.31: =>* only reaches well-formed graphs from a well-formed one *)
Theorem fagt_3_31_aux_wf:
  !P (G : ('v,'e) graph) H. gt_star P G H /\ wf_graph G ==> wf_graph H
Proof
  REWRITE_TAC [gt_star_def, GSYM AND_IMP_INTRO] >> gen_tac >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >> rw[] >>
  first_x_assum irule
  >- (fs[gt_direct_def, fagt_3_2_def] >>
      qpat_x_assum `is_pushout _ (_,R,_,_) _ _` mp_tac >>
      REWRITE_TAC [fagt_A_17_def] >> simp[Graphs_def]) >>
  fs[fagt_A_9_def, Graphs_def]
QED

(* aux for 3.31: a typed direct step from GG makes some production applicable to GG *)
Theorem fagt_3_31_aux_tdirect:
  !TG P GG HH.
    tgt_direct TG P GG HH ==>
    ?L tL K tK R tR l r m.
      ((L,tL),(K,tK),(R,tR),l,r) IN P /\
      tapplicable TG L tL K tK R tR l r (FST GG) (SND GG) m
Proof
  rpt gen_tac >> PairCases_on `GG` >> PairCases_on `HH` >>
  rw[tgt_direct_def, tdpo_step_def, fagt_3_7_tapplicable_def] >> metis_tac[]
QED

(* aux for 3.31: typed =>* only reaches objects from an object *)
Theorem fagt_3_31_aux_twf:
  !TG P GG HH.
    tgt_star TG P GG HH /\ GG IN (GraphsTG TG).obj ==> HH IN (GraphsTG TG).obj
Proof
  REWRITE_TAC [tgt_star_def, GSYM AND_IMP_INTRO] >> ntac 2 gen_tac >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >> rw[] >>
  first_x_assum irule
  >- (rename1 `tgt_direct TG P A B` >>
      PairCases_on `A` >> PairCases_on `B` >>
      fs[tgt_direct_def, tdpo_step_def] >> metis_tac[fagt_A_17_def]) >>
  metis_tac[fagt_A_9_def]
QED

(* aux for 3.31: iso is reflexive on objects *)
Theorem fagt_3_31_aux_iso_refl:
  !(C : ('o,'m) cat) A. is_category C /\ A IN C.obj ==> ?i. iso C A A i
Proof
  rpt strip_tac >> drule_all fagt_6_25_c1_aux_iso_refl >>
  rw[fagt_5_2_iso_def, fagt_A_9_def] >> metis_tac[]
QED

(* aux for 3.31: iso is transitive *)
Theorem fagt_3_31_aux_iso_trans:
  !(C : ('o,'m) cat) A B D i j.
    is_category C /\ iso C A B i /\ iso C B D j ==> ?k. iso C A D k
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`A`,`B`,`D`] mp_tac fagt_6_25_c1_aux_iso_trans >>
  fs[fagt_5_2_iso_def, fagt_A_9_def] >> metis_tac[]
QED

(* aux for 3.31: a path without a step from its start is an isomorphism *)
Theorem fagt_3_31_aux_path:
  !(C : ('o,'m) cat) St x y.
    is_category C /\ x IN C.obj /\
    (!a b c i. iso C a b i /\ St b c ==> St a c) /\ (!k. ~St x k) /\
    RTC (\a b. St a b \/ ?i. iso C a b i) x y ==>
    ?i. iso C x y i
Proof
  rpt strip_tac >>
  qspecl_then [`St`, `\a b. ?i. iso C a b i`] mp_tac fagt_3_32_aux_split >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qspecl_then [`x`,`y`] mp_tac) >> simp[] >>
  `!u v. RTC (\a b. ?i. iso C a b i) u v ==>
         u IN C.obj ==> ?i. iso C u v i` suffices_by metis_tac[] >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >> rw[]
  >- metis_tac[fagt_3_31_aux_iso_refl] >>
  metis_tac[fagt_3_31_aux_iso_trans, fagt_A_9_def]
QED

(* aux for 3.31: =>* from a graph with no applicable production is an isomorphism *)
Theorem fagt_3_31_aux_zero:
  !P (G : ('v,'e) graph) H X.
    wf_graph G /\ gt_terminating P G H /\ gt_star P H X ==>
    ?i. iso Graphs H X i
Proof
  rw[gt_terminating_def] >>
  `wf_graph H` by metis_tac[fagt_3_31_aux_wf] >>
  irule fagt_3_31_aux_path >> simp[fagt_2_12_c2] >>
  conj_tac >- simp[Graphs_def] >>
  qexists_tac `gt_direct P` >> fs[gt_star_def] >>
  metis_tac[fagt_3_31_aux_direct, fagt_3_32_aux_iso_step]
QED

(* aux for 3.31: typed =>* from an object with no applicable production is an isomorphism *)
Theorem fagt_3_31_aux_tzero:
  !TG P GG HH XX.
    GG IN (GraphsTG TG).obj /\ tgt_terminating TG P GG HH /\ tgt_star TG P HH XX ==>
    ?i. iso (GraphsTG TG) HH XX i
Proof
  rw[tgt_terminating_def] >>
  `HH IN (GraphsTG TG).obj` by metis_tac[fagt_3_31_aux_twf] >>
  irule fagt_3_31_aux_path >> simp[fagt_2_12_c3] >>
  qexists_tac `tgt_direct TG P` >> fs[tgt_star_def] >>
  metis_tac[fagt_3_31_aux_tdirect, fagt_3_32_aux_tiso_step]
QED

(* Lem 3.31 p59 l42 | deps: Def 3.30-u1, Def 3.30-u2, Def 3.2 | proof: book *)
Theorem fagt_3_31:
  !P. is_confluent_gts P ==> globally_deterministic P
Proof
  (* 1 *)
  rw[fagt_3_30_u2_def] >>
  (* 2 *)
  `?X. gt_star P H1 X /\ gt_star P H2 X` by
    metis_tac[fagt_3_30_u1_def, gt_terminating_def] >>
  (* 3 *)
  `(?i. iso Graphs H1 X i) /\ ?j. iso Graphs H2 X j` by
    metis_tac[fagt_3_31_aux_zero] >>
  (* 4 *)
  metis_tac[fagt_3_31_aux_iso_trans, fagt_3_32_aux_iso_sym, fagt_2_12_c2]
QED

(* Lem 3.31 p59 l42 | deps: Def 3.30-u1, Def 3.30-u2, Def 3.2 | proof: book *)
Theorem fagt_3_31_typed:
  !TG P. is_tconfluent_gts TG P ==> tglobally_deterministic TG P
Proof
  (* 1 *)
  rw[fagt_3_30_u2_typed_def] >>
  (* 2 *)
  `?XX. tgt_star TG P HH1 XX /\ tgt_star TG P HH2 XX` by
    metis_tac[fagt_3_30_u1_typed_def, tgt_terminating_def] >>
  (* 3 *)
  `(?i. iso (GraphsTG TG) HH1 XX i) /\ ?j. iso (GraphsTG TG) HH2 XX j` by
    metis_tac[fagt_3_31_aux_tzero] >>
  (* 4 *)
  metis_tac[fagt_3_31_aux_iso_trans, fagt_3_32_aux_iso_sym, fagt_2_12_c3]
QED
