Theory hlr4_21a

Ancestors hlr4_21u1 catA_40 catA_4 catA_1 agraph11_11 graph2_1 pred_set

(* aux for 4.21: the support fibres of a multiset are finite *)
Theorem fagt_4_21_aux_fin:
  fcm_multiset A w ==> FINITE {a | a IN A /\ w a <> 0 /\ P a}
Proof
  rw[fcm_multiset_def] >> irule SUBSET_FINITE >>
  qexists_tac `{x | w x <> 0}` >> simp[SUBSET_DEF]
QED

(* aux for 4.21: a nonzero pushforward value has a preimage in the support *)
Theorem fagt_4_21_aux_nz:
  fcm_multiset A w /\ ms_push A f w b <> 0 ==> ?a. a IN A /\ w a <> 0 /\ f a = b
Proof
  rpt strip_tac >> fs[ms_push_def] >>
  `FINITE {a | a IN A /\ w a <> 0 /\ f a = b}` by simp[fagt_4_21_aux_fin] >>
  gvs[SUM_IMAGE_ZERO] >> metis_tac[]
QED

(* aux for 4.21: a support point contributes to the pushforward *)
Theorem fagt_4_21_aux_pos:
  fcm_multiset A w /\ a IN A /\ w a <> 0 ==> ms_push A f w (f a) <> 0
Proof
  rpt strip_tac >> fs[ms_push_def] >>
  `FINITE {x | x IN A /\ w x <> 0 /\ f x = f a}` by simp[fagt_4_21_aux_fin] >>
  gvs[SUM_IMAGE_ZERO] >> metis_tac[]
QED

(* aux for 4.21: the pushforward is a multiset on the codomain *)
Theorem fagt_4_21_aux_mem:
  fcm_multiset A w /\ (!x. x IN A ==> f x IN B) ==> fcm_multiset B (ms_push A f w)
Proof
  rpt strip_tac >> simp[SimpR ``fcm_multiset``, fcm_multiset_def] >> conj_tac
  >- (rpt strip_tac >> CCONTR_TAC >> drule_all fagt_4_21_aux_nz >> metis_tac[])
  >> irule SUBSET_FINITE >> qexists_tac `IMAGE f {x | w x <> 0}` >>
  conj_tac >- fs[fcm_multiset_def] >>
  rw[SUBSET_DEF] >> drule_all fagt_4_21_aux_nz >> metis_tac[]
QED

(* aux for 4.21: pushforward of a multiset along a composite *)
Theorem fagt_4_21_aux_1:
  fcm_multiset A w /\ (!x. x IN A ==> f x IN B) ==>
  ms_push B g (ms_push A f w) = ms_push A (\x. g (f x)) w
Proof
  rpt strip_tac >> drule_all fagt_4_21_aux_mem >> strip_tac >>
  simp[FUN_EQ_THM] >> qx_gen_tac `d` >>
  qabbrev_tac `v = ms_push A f w` >>
  qabbrev_tac `Zd = {a | a IN A /\ w a <> 0 /\ g (f a) = d}` >>
  `ms_push A (\x. g (f x)) w d = SUM_IMAGE w Zd` by simp[ms_push_def, Abbr`Zd`] >>
  pop_assum SUBST1_TAC >>
  `ms_push B g v d = SUM_IMAGE v {b | b IN B /\ v b <> 0 /\ g b = d}` by
    simp[ms_push_def] >>
  pop_assum SUBST1_TAC >>
  `SUM_IMAGE v {b | b IN B /\ v b <> 0 /\ g b = d} =
   SUM_IMAGE (\b. SUM_IMAGE w {a | a IN Zd /\ f a = b})
     {b | b IN B /\ v b <> 0 /\ g b = d}` by
    (irule SUM_IMAGE_CONG >> rw[Abbr`v`, ms_push_def] >>
     AP_TERM_TAC >> rw[EXTENSION, Abbr`Zd`] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  irule fagt_A_40_aux_fib >>
  `FINITE Zd` by simp[Abbr`Zd`, fagt_4_21_aux_fin] >>
  `FINITE {b | b IN B /\ v b <> 0 /\ g b = d}` by simp[fagt_4_21_aux_fin] >>
  rw[Abbr`Zd`] >> metis_tac[fagt_4_21_aux_pos]
QED

(* aux for 4.21: pushforward along a map that is the identity on the carrier *)
Theorem fagt_4_21_aux_2:
  fcm_multiset A w /\ (!x. x IN A ==> f x = x) ==> ms_push A f w = w
Proof
  rw[FUN_EQ_THM, ms_push_def] >> rename1 `_ = w b` >>
  Cases_on `b IN A /\ w b <> 0`
  >- (`{a | a IN A /\ w a <> 0 /\ f a = b} = {b}` by
        (rw[EXTENSION] >> metis_tac[]) >> simp[SUM_IMAGE_SING])
  >> `{a | a IN A /\ w a <> 0 /\ f a = b} = {}` by
        (rw[EXTENSION] >> metis_tac[]) >>
  fs[SUM_IMAGE_THM, fcm_multiset_def] >> metis_tac[]
QED

(* aux for 4.21: pushforward depends only on the map on the carrier *)
Theorem fagt_4_21_aux_3:
  (!x. x IN A ==> f x = g x) ==> ms_push A f = ms_push A g
Proof
  rw[FUN_EQ_THM, ms_push_def] >> AP_TERM_TAC >> rw[EXTENSION] >> metis_tac[]
QED

(* aux for 4.21: PTNets is a category *)
Theorem fagt_4_21_aux_cat:
  is_category (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)
Proof
  rw[fagt_2_10_def, fagt_4_21_u1_cat_def]
  >- (rw[fagt_4_21_u1_ptmor_def, ptmor_id_def, restrict_def] >>
      fs[fagt_4_21_u1_def] >> rw[] >>
      CONV_TAC SYM_CONV >> irule fagt_4_21_aux_2 >> simp[] >>
      `(\p. p IN A.places ==> T) = K T` by simp[FUN_EQ_THM] >>
      metis_tac[])
  >- (fs[fagt_4_21_u1_ptmor_def, ptmor_comp_def, restrict_def] >>
      rw[] >> fs[fagt_4_21_u1_def] >>
      `ms_push A.places (\p. if p IN A.places then g.fP (f.fP p) else ARB) =
       ms_push A.places (\p. g.fP (f.fP p))` by
        (irule fagt_4_21_aux_3 >> simp[]) >>
      simp[] >> metis_tac[fagt_4_21_aux_1])
  >- (fs[fagt_4_21_u1_ptmor_def] >>
      rw[ptmor_comp_def, restrict_def, FUN_EQ_THM] >> rw[])
  >- (fs[fagt_4_21_u1_ptmor_def] >>
      rw[ptmor_comp_def, ptmor_id_def, restrict_def, FUN_EQ_THM,
         fetch "hlr4_21u1" "ptmor_component_equality"] >> rw[] >> metis_tac[])
  >> fs[fagt_4_21_u1_ptmor_def, fagt_4_21_u1_def] >>
  rw[ptmor_comp_def, ptmor_id_def, restrict_def, FUN_EQ_THM,
     fetch "hlr4_21u1" "ptmor_component_equality"] >> rw[] >> metis_tac[]
QED
