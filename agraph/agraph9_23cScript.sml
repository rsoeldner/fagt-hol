Theory agraph9_23c

Ancestors agraph9_23b agraph9_23a agraph9_22c1 agraph9_17u1 agraph8_11c4 agraph8_11c1 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_11c1 algB_8 algB_7 algB_1 pred_set list

(* aux for 9.23: the data of Fact 9.23 in AGraphs; D0 with i0 is the copy of T(X1+X2) *)
Definition f923_hyp_def:
  f923_hyp SIG Sd (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) iX1 iX2 G1 (D1 : ('a,'o,'s) alg)
           G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 <=>
    wf_sig SIG /\
    is_hom SIG (term_alg SIG X1) D1 iX1 /\
    (!s. BIJ (iX1 s) ((term_alg SIG X1).carrier s) (D1.carrier s)) /\
    is_hom SIG (term_alg SIG X2) D2 iX2 /\
    (!s. BIJ (iX2 s) ((term_alg SIG X2).carrier s) (D2.carrier s)) /\
    is_hom SIG (term_alg SIG (varsum X1 X2)) D0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (varsum X1 X2)).carrier s) (D0.carrier s)) /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D0.carrier s1) (D0.carrier s2)) /\
    is_attr_gmor SIG Sd G1 D1 G3 D3 f1 h1 /\ is_attr_gmor SIG Sd G2 D2 G3 D3 f2 h2 /\
    f923_varattr Sd X1 iX1 G1 /\ f923_varattr Sd X2 iX2 G2
End

(* aux for 9.23: d is the value of a variable of a sort in Sd *)
Definition f923_reach_def:
  f923_reach Sd (D3 : ('a,'o,'s) alg) X1 X2 v d <=>
    ?s y. s IN Sd /\ y IN varsum X1 X2 s /\ v s y = d /\ d IN D3.carrier s
End

(* aux for 9.23: values of variables lie in D^3 *)
Theorem fagt_9_23_aux_vals:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 ==>
    !s y. s IN SIG.sorts /\ y IN varsum X1 X2 s ==>
          c922_asg iX1 iX2 h1 h2 s y IN D3.carrier s
Proof
  rw[f923_hyp_def, varsum_def, fagt_8_4_mor_def] >>
  simp[c922_asg_def] >> fs[fagt_B_8_def] >>
  metis_tac[fagt_9_23_aux_tvar, fagt_B_8_def]
QED

(* aux for 9.23: attribute targets of the images of m^1, m^2 are values of variables *)
Theorem fagt_9_23_aux_reach:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 v.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 /\
    v = c922_asg iX1 iX2 h1 h2 ==>
    (!a. a IN G1.ENA ==> f923_reach Sd D3 X1 X2 v (G3.targetNA (f1.fENA a))) /\
    (!a. a IN G1.EEA ==> f923_reach Sd D3 X1 X2 v (G3.targetEA (f1.fEEA a))) /\
    (!a. a IN G2.ENA ==> f923_reach Sd D3 X1 X2 v (G3.targetNA (f2.fENA a))) /\
    (!a. a IN G2.EEA ==> f923_reach Sd D3 X1 X2 v (G3.targetEA (f2.fEEA a)))
Proof
  rpt gen_tac >> strip_tac >> fs[f923_hyp_def] >>
  fs[f923_varattr_def, fagt_8_4_mor_def] >>
  `Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
  rw[f923_reach_def] >> res_tac >> `s IN SIG.sorts` by fs[SUBSET_DEF] >>
  fs[fagt_8_1_egmor_def] >>
  FIRST [qexistsl_tac [`s`,`INL x`], qexistsl_tac [`s`,`INR x`]] >>
  simp[varsum_def, c922_asg_def] >> metis_tac[fagt_9_23_aux_tvar, fagt_B_8_def]
QED

(* aux for 9.23: the attribute target x_d of a reached value d *)
Theorem fagt_9_23_aux_tgtin:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 v d.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 /\
    f923_reach Sd D3 X1 X2 v d ==>
    ?s. s IN Sd /\ s IN SIG.sorts /\ f923_srt Sd D3 d = s /\
        f923_rep X1 X2 v s d IN varsum X1 X2 s /\ v s (f923_rep X1 X2 v s d) = d /\
        f923_tgt Sd D3 i0 X1 X2 v d = i0 s (TVar s (f923_rep X1 X2 v s d)) /\
        f923_tgt Sd D3 i0 X1 X2 v d IN D0.carrier s
Proof
  rpt gen_tac >> simp[f923_reach_def, f923_hyp_def] >> strip_tac >>
  `is_attr_graph SIG Sd G3 D3` by fs[fagt_8_4_mor_def] >>
  `s IN SIG.sorts` by fs[fagt_8_4_def, SUBSET_DEF] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D3.carrier s1) (D3.carrier s2)` by
    fs[fagt_8_4_def] >>
  `f923_srt Sd D3 d = s` by (irule fagt_9_23_aux_srt_eq >> metis_tac[]) >>
  `f923_rep X1 X2 v s d IN varsum X1 X2 s /\ v s (f923_rep X1 X2 v s d) = d` by
    (irule fagt_9_23_aux_rep >> metis_tac[]) >>
  simp[f923_tgt_def] >>
  `TVar s (f923_rep X1 X2 v s d) IN (term_alg SIG (varsum X1 X2)).carrier s` by
    simp[fagt_9_23_aux_tvar] >>
  fs[fagt_B_8_def]
QED

(* aux for 9.23: AG^0 is an attributed graph *)
Theorem fagt_9_23_aux_G0:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 v.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 /\
    v = c922_asg iX1 iX2 h1 h2 ==>
    is_attr_graph SIG Sd (f923_G0 Sd D0 D3 i0 X1 X2 v G1 G2 G3 f1 f2) D0
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_9_23_aux_reach >> strip_tac >>
  `!d. f923_reach Sd D3 X1 X2 v d ==>
       f923_tgt Sd D3 i0 X1 X2 v d IN BIGUNION (IMAGE D0.carrier Sd)` by
    (rpt strip_tac >> qpat_x_assum `v = _` SUBST_ALL_TAC >>
     drule_all fagt_9_23_aux_tgtin >> strip_tac >> simp[PULL_EXISTS] >> metis_tac[]) >>
  qpat_x_assum `f923_hyp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[f923_hyp_def, fagt_8_4_mor_def] >> strip_tac >>
  fs[fagt_8_4_def, fagt_8_1_def, fagt_8_1_egmor_def, f923_G0_def, fagt_B_8_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 9.23: e^i sends a variable x to the copy of x_d, where d is the value of x *)
Theorem fagt_9_23_aux_evar:
  !SIG Sd (X : 's -> 'x set) iX (Di : ('a,'o,'s) alg) D3 hi D0 i0
   (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) v inj s x.
    is_hom SIG (term_alg SIG X) Di iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (Di.carrier s)) /\
    is_hom SIG Di D3 hi /\ Sd SUBSET SIG.sorts /\
    (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D3.carrier s1) (D3.carrier s2)) /\
    s IN Sd /\ x IN X s /\
    (!s x. s IN SIG.sorts /\ x IN X s ==>
           inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))) ==>
    f923_eD SIG X iX Di D0 i0 X1 X2 v inj s (iX s (TVar s x)) =
    f923_tgt Sd D3 i0 X1 X2 v (hi s (iX s (TVar s x)))
Proof
  rpt strip_tac >>
  `s IN SIG.sorts` by fs[SUBSET_DEF] >>
  `inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))` by metis_tac[] >>
  `TVar s x IN (term_alg SIG X).carrier s` by simp[fagt_9_23_aux_tvar] >>
  `hi s (iX s (TVar s x)) IN D3.carrier s` by fs[fagt_B_8_def] >>
  `f923_srt Sd D3 (hi s (iX s (TVar s x))) = s` by
    (irule fagt_9_23_aux_srt_eq >> metis_tac[]) >>
  simp[f923_eD_def, f923_tgt_def] >>
  qmatch_goalsub_abbrev_tac `f923_pull _ _ _ _ _ asg` >>
  `f923_pull SIG X iX Di D0 asg s (iX s (TVar s x)) = asg s x` by
    (irule fagt_9_23_aux_pull_var >> simp[]) >>
  simp[Abbr`asg`] >> metis_tac[]
QED

(* aux for 9.23: the data part of e^i is a homomorphism *)
Theorem fagt_9_23_aux_ehom:
  !SIG (X : 's -> 'x set) iX (Di : ('a,'o,'s) alg) (D0 : ('b,'o,'s) alg) i0
   (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) v inj.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) Di iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (Di.carrier s)) /\
    is_hom SIG (term_alg SIG (varsum X1 X2)) D0 i0 /\
    (!s x. s IN SIG.sorts /\ x IN X s ==> inj x IN varsum X1 X2 s /\ v s (inj x) = v s (inj x)) ==>
    is_hom SIG Di D0 (f923_eD SIG X iX Di D0 i0 X1 X2 v inj)
Proof
  rpt strip_tac >> simp[f923_eD_def] >> irule fagt_9_23_aux_pull_hom >>
  `is_alg SIG D0` by fs[fagt_B_8_def] >> simp[] >> rpt strip_tac >>
  `f923_rep X1 X2 v s (v s (inj x)) IN varsum X1 X2 s` by
    (irule (cj 1 fagt_9_23_aux_rep) >> metis_tac[]) >>
  `TVar s (f923_rep X1 X2 v s (v s (inj x))) IN (term_alg SIG (varsum X1 X2)).carrier s` by
    simp[fagt_9_23_aux_tvar] >>
  fs[fagt_B_8_def]
QED

(* aux for 9.23: e^i is a morphism of attributed graphs into AG^0 *)
Theorem fagt_9_23_aux_e:
  !SIG Sd (X : 's -> 'x set) iX Gi (Di : ('a,'o,'s) alg) G3 D3 fi hi G0 D0 i0
   (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) v inj.
    wf_sig SIG /\
    is_hom SIG (term_alg SIG X) Di iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (Di.carrier s)) /\
    is_hom SIG (term_alg SIG (varsum X1 X2)) D0 i0 /\
    is_attr_gmor SIG Sd Gi Di G3 D3 fi hi /\ f923_varattr Sd X iX Gi /\
    is_attr_graph SIG Sd G0 D0 /\
    (!x. x IN Gi.VG ==> fi.fVG x IN G0.VG) /\ (!x. x IN Gi.EG ==> fi.fEG x IN G0.EG) /\
    (!x. x IN Gi.ENA ==> fi.fENA x IN G0.ENA) /\ (!x. x IN Gi.EEA ==> fi.fEEA x IN G0.EEA) /\
    (!e. e IN G0.EG ==> G0.sourceG e = G3.sourceG e /\ G0.targetG e = G3.targetG e) /\
    (!a. a IN G0.ENA ==> G0.sourceNA a = G3.sourceNA a /\
                         G0.targetNA a = f923_tgt Sd D3 i0 X1 X2 v (G3.targetNA a)) /\
    (!a. a IN G0.EEA ==> G0.sourceEA a = G3.sourceEA a /\
                         G0.targetEA a = f923_tgt Sd D3 i0 X1 X2 v (G3.targetEA a)) /\
    (!s x. s IN SIG.sorts /\ x IN X s ==>
           inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))) ==>
    is_attr_gmor SIG Sd Gi Di G0 D0
      (FST (f923_lift Sd Gi Di fi (f923_eD SIG X iX Di D0 i0 X1 X2 v inj)))
      (SND (f923_lift Sd Gi Di fi (f923_eD SIG X iX Di D0 i0 X1 X2 v inj)))
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd Gi Di /\ is_attr_graph SIG Sd G3 D3 /\ is_egmor Gi G3 fi /\
   is_hom SIG Di D3 hi /\ (!s x. s IN Sd /\ x IN Di.carrier s ==> fi.fVD x = hi s x)` by
    fs[fagt_8_4_mor_def] >>
  `Sd SUBSET SIG.sorts /\
   (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D3.carrier s1) (D3.carrier s2)) /\
   (!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (Di.carrier s1) (Di.carrier s2))` by
    fs[fagt_8_4_def] >>
  `!s x t. s IN Sd /\ x IN X s /\ t = iX s (TVar s x) ==>
     t IN Di.carrier s /\
     f923_eD SIG X iX Di D0 i0 X1 X2 v inj s t = f923_tgt Sd D3 i0 X1 X2 v (hi s t)` by
    (rpt gen_tac >> strip_tac >> `s IN SIG.sorts` by fs[SUBSET_DEF] >>
     `TVar s x IN (term_alg SIG X).carrier s` by simp[fagt_9_23_aux_tvar] >>
     conj_tac >- fs[fagt_B_8_def] >>
     gvs[] >> irule fagt_9_23_aux_evar >> simp[] >> metis_tac[]) >>
  irule fagt_9_23_aux_lift >> simp[] >> fs[fagt_8_1_egmor_def] >>
  rpt conj_tac >>
  TRY (irule fagt_9_23_aux_ehom >> simp[] >> metis_tac[] >> NO_TAC) >>
  rpt strip_tac >> fs[f923_varattr_def] >>
  FIRST [qpat_x_assum `!a. a IN Gi.EEA ==> ?s x. _` (qspec_then `a` mp_tac) >>
         impl_tac >- simp[],
         qpat_x_assum `!a. a IN Gi.ENA ==> ?s x. _` (qspec_then `a` mp_tac) >>
         impl_tac >- simp[]] >> strip_tac >>
  `iX s' (TVar s' x) IN Di.carrier s'` by metis_tac[] >>
  `s' = s` by metis_tac[IN_DISJOINT] >> gvs[] >> metis_tac[]
QED

(* aux for 9.23: m is a morphism of attributed graphs AG^0 -> AG^3 *)
Theorem fagt_9_23_aux_m:
  !SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 v G0.
    f923_hyp SIG Sd X1 X2 iX1 iX2 G1 D1 G2 D2 G3 D3 f1 h1 f2 h2 D0 i0 /\
    v = c922_asg iX1 iX2 h1 h2 /\
    G0 = f923_G0 Sd D0 D3 i0 X1 X2 v G1 G2 G3 f1 f2 ==>
    is_attr_gmor SIG Sd G0 D0 G3 D3
      (FST (f923_m SIG Sd X1 X2 i0 D0 D3 v G0)) (SND (f923_m SIG Sd X1 X2 i0 D0 D3 v G0))
Proof
  rpt gen_tac >> strip_tac >>
  `is_attr_graph SIG Sd G0 D0` by metis_tac[fagt_9_23_aux_G0] >>
  drule_all fagt_9_23_aux_reach >> strip_tac >>
  `!s y. s IN SIG.sorts /\ y IN varsum X1 X2 s ==> v s y IN D3.carrier s` by
    (qpat_x_assum `v = _` SUBST_ALL_TAC >> drule fagt_9_23_aux_vals >> simp[]) >>
  `!d. f923_reach Sd D3 X1 X2 v d ==>
       ?s. s IN Sd /\ f923_tgt Sd D3 i0 X1 X2 v d IN D0.carrier s /\
           f923_pull SIG (varsum X1 X2) i0 D0 D3 v s (f923_tgt Sd D3 i0 X1 X2 v d) = d` by
    (rpt strip_tac >> qpat_x_assum `v = _` SUBST_ALL_TAC >>
     drule_all fagt_9_23_aux_tgtin >> strip_tac >> qexists_tac `s` >> simp[] >>
     fs[f923_hyp_def] >>
     qmatch_goalsub_abbrev_tac `f923_pull _ _ _ _ _ vv s (i0 s (TVar s rr))` >>
     `f923_pull SIG (varsum X1 X2) i0 D0 D3 vv s (i0 s (TVar s rr)) = vv s rr` by
       (irule fagt_9_23_aux_pull_var >> simp[]) >>
     simp[]) >>
  qpat_x_assum `f923_hyp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[f923_hyp_def] >> strip_tac >>
  `is_attr_graph SIG Sd G3 D3 /\ is_egmor G1 G3 f1 /\ is_egmor G2 G3 f2` by
    fs[fagt_8_4_mor_def] >>
  `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D0.carrier s1) (D0.carrier s2)` by
    fs[fagt_8_4_def] >>
  `!d s. f923_reach Sd D3 X1 X2 v d /\ s IN Sd /\
         f923_tgt Sd D3 i0 X1 X2 v d IN D0.carrier s ==>
         f923_pull SIG (varsum X1 X2) i0 D0 D3 v s (f923_tgt Sd D3 i0 X1 X2 v d) = d` by
    (rpt strip_tac >>
     qpat_x_assum `!d. f923_reach _ _ _ _ _ d ==> ?s. _` drule >> strip_tac >>
     `s' = s` by
       (CCONTR_TAC >>
        qpat_x_assum `!s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==>
                              DISJOINT (D0.carrier s1) _` (qspecl_then [`s`,`s'`] mp_tac) >>
        simp[IN_DISJOINT] >> metis_tac[]) >>
     gvs[]) >>
  simp[f923_m_def] >> irule fagt_9_23_aux_lift >> simp[] >>
  rpt conj_tac >>
  TRY (irule fagt_9_23_aux_pull_hom >> fs[fagt_8_4_def] >> NO_TAC) >>
  `wf_egraph G1 /\ wf_egraph G2` by fs[fagt_8_4_mor_def, fagt_8_4_def] >>
  fs[f923_G0_def, fagt_8_1_egmor_def] >> rw[] >> gvs[] >>
  TRY (qmatch_goalsub_rename_tac `f923_pull _ _ _ _ _ _ ss (f923_tgt _ _ _ _ _ _ dd)` >>
       FIRST_ASSUM (fn th => mp_tac (Q.SPECL [`dd`,`ss`] th) >>
                             impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
       NO_TAC) >>
  fs[fagt_8_1_def] >> TRY (metis_tac[] >> NO_TAC) >>
  irule fagt_9_23_aux_pull_hom >> fs[fagt_8_4_def, fagt_8_4_mor_def] >> metis_tac[]
QED

(* aux for 9.23: on data, m after e^i is h^i *)
Theorem fagt_9_23_aux_dcomp:
  !SIG (X : 's -> 'x set) iX (Di : ('a,'o,'s) alg) (D0 : ('a,'o,'s) alg) D3 i0
   (X1 : 's -> 'x1 set) (X2 : 's -> 'x2 set) v inj hi.
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) Di iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (Di.carrier s)) /\
    is_hom SIG (term_alg SIG (varsum X1 X2)) D0 i0 /\
    (!s. BIJ (i0 s) ((term_alg SIG (varsum X1 X2)).carrier s) (D0.carrier s)) /\
    is_hom SIG Di D3 hi /\
    (!s y. s IN SIG.sorts /\ y IN varsum X1 X2 s ==> v s y IN D3.carrier s) /\
    (!s x. s IN SIG.sorts /\ x IN X s ==>
           inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))) ==>
    !s x. x IN Di.carrier s ==>
          f923_pull SIG (varsum X1 X2) i0 D0 D3 v s
            (f923_eD SIG X iX Di D0 i0 X1 X2 v inj s x) = hi s x
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG D3` by fs[fagt_B_8_def] >>
  qabbrev_tac `mD = f923_pull SIG (varsum X1 X2) i0 D0 D3 v` >>
  qabbrev_tac `eD = f923_eD SIG X iX Di D0 i0 X1 X2 v inj` >>
  `is_hom SIG Di D0 eD` by
    (simp[Abbr`eD`] >> irule fagt_9_23_aux_ehom >> simp[] >> metis_tac[]) >>
  `is_hom SIG D0 D3 mD` by (simp[Abbr`mD`] >> irule fagt_9_23_aux_pull_hom >> simp[]) >>
  `is_hom SIG Di D3 (\s x. if x IN Di.carrier s then mD s (eD s x) else ARB)` by
    metis_tac[fagt_B_11_c1_aux_8] >>
  `!s x. s IN SIG.sorts /\ x IN X s ==>
         mD s (eD s (iX s (TVar s x))) = hi s (iX s (TVar s x))` by
    (rpt strip_tac >>
     `inj x IN varsum X1 X2 s /\ v s (inj x) = hi s (iX s (TVar s x))` by metis_tac[] >>
     simp[Abbr`eD`, f923_eD_def] >>
     qmatch_goalsub_abbrev_tac `f923_pull _ _ _ _ _ asg` >>
     `f923_pull SIG X iX Di D0 asg s (iX s (TVar s x)) = asg s x` by
       (irule fagt_9_23_aux_pull_var >> simp[]) >>
     simp[Abbr`asg`] >>
     `f923_rep X1 X2 v s (v s (inj x)) IN varsum X1 X2 s /\
      v s (f923_rep X1 X2 v s (v s (inj x))) = v s (inj x)` by
       (irule fagt_9_23_aux_rep >> metis_tac[]) >>
     `mD s (i0 s (TVar s (f923_rep X1 X2 v s (v s (inj x))))) =
      v s (f923_rep X1 X2 v s (v s (inj x)))` by
       (qunabbrev_tac `mD` >> irule fagt_9_23_aux_pull_var >> simp[]) >>
     metis_tac[]) >>
  `(\s x. if x IN Di.carrier s then mD s (eD s x) else ARB) =
   f923_pull SIG X iX Di D3 (\s x. hi s (iX s (TVar s x)))` by
    (irule fagt_9_23_aux_pull_uniq >> simp[] >> rpt strip_tac >>
     `TVar s x IN (term_alg SIG X).carrier s` by simp[fagt_9_23_aux_tvar] >>
     `iX s (TVar s x) IN Di.carrier s` by fs[fagt_B_8_def] >> simp[]) >>
  `hi = f923_pull SIG X iX Di D3 (\s x. hi s (iX s (TVar s x)))` by
    (irule fagt_9_23_aux_pull_uniq >> simp[]) >>
  `(\s x. if x IN Di.carrier s then mD s (eD s x) else ARB) = hi` by metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `(\s x. _) = hi` (mp_tac o Q.SPECL [`s`,`x`] o REWRITE_RULE [FUN_EQ_THM]) >>
  simp[]
QED

(* aux for 9.23: composing two morphisms of attributed graphs in AGraphs *)
Theorem fagt_9_23_aux_comp:
  !SIG Sd Gi (Di : ('a,'o,'s) alg) G0 D0 G3 D3 fe eD fm mD fi hi.
    is_attr_gmor SIG Sd Gi Di G0 D0 fe eD /\ is_attr_gmor SIG Sd G0 D0 G3 D3 fm mD /\
    is_attr_gmor SIG Sd Gi Di G3 D3 fi hi /\
    (!s x. x IN Di.carrier s ==> mD s (eD s x) = hi s x) /\
    (!a. a IN Gi.VG ==> fm.fVG (fe.fVG a) = fi.fVG a) /\
    (!a. a IN Gi.EG ==> fm.fEG (fe.fEG a) = fi.fEG a) /\
    (!a. a IN Gi.ENA ==> fm.fENA (fe.fENA a) = fi.fENA a) /\
    (!a. a IN Gi.EEA ==> fm.fEEA (fe.fEEA a) = fi.fEEA a) ==>
    (AGraphs SIG Sd).comp (Gi,Di) (G0,D0) (G3,D3) (fm,mD) (fe,eD) = (fi,hi)
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd Gi Di` by fs[fagt_8_4_mor_def] >>
  fs[fagt_8_4_mor_def] >>
  simp[fagt_8_6_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >> rw[] >> gvs[] >>
  fs[fagt_8_4_def] >> gvs[] >> metis_tac[]
QED
