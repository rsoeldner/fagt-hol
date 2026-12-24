Theory catA_24

Ancestors hlr4_21b hlr4_21a hlr4_21u1 hlr4_17a catA_4 catA_1 graph2_2b graph2_2 graph2_1 pred_set

(* aux for A.24: functions supported in a finite set, bounded pointwise, are finitely many *)
Theorem fagt_A_24_aux_1:
  !S. FINITE S ==> !(M : 'a -> num).
    FINITE {w | (!x. x NOTIN S ==> w x = 0) /\ (!x. x IN S ==> w x <= M x)}
Proof
  Induct_on `FINITE` >> rpt strip_tac
  >- (`{w : 'a -> num | (!x. x NOTIN {} ==> w x = 0) /\ (!x. x IN {} ==> w x <= M x)} =
       {(\x. 0)}` by rw[EXTENSION, FUN_EQ_THM] >>
      pop_assum SUBST1_TAC >> simp[])
  >> rename1 `e INSERT s0` >> irule SUBSET_FINITE >>
  qexists_tac `IMAGE (\p. (SND p) (| e |-> FST p |))
     (count (M e + 1) CROSS
      {w | (!x. x NOTIN s0 ==> w x = 0) /\ (!x. x IN s0 ==> w x <= M x)})` >>
  conj_tac >- (irule IMAGE_FINITE >> simp[]) >>
  rw[SUBSET_DEF] >>
  qexists_tac `(x e, x (| e |-> 0 |))` >>
  simp[combinTheory.APPLY_UPDATE_THM, FUN_EQ_THM] >> rw[] >> rw[] >>
  TRY (first_x_assum (qspec_then `e` mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for A.24: multisets over a pullback of sets with two given pushforwards are finitely many *)
Theorem fagt_A_24_aux_2:
  !(PV : 'a set) (bV : 'a -> 'b) (cV : 'a -> 'c) wB wC.
    (!a1 a2. a1 IN PV /\ a2 IN PV /\ bV a1 = bV a2 /\ cV a1 = cV a2 ==> a1 = a2) /\
    FINITE {y | wB y <> 0} /\ FINITE {y | wC y <> 0} ==>
    FINITE {w | fcm_multiset PV w /\ ms_push PV bV w = wB /\ ms_push PV cV w = wC}
Proof
  rpt strip_tac >>
  qabbrev_tac `sp = {a | a IN PV /\ wB (bV a) <> 0 /\ wC (cV a) <> 0}` >>
  `FINITE sp` by
    (qspecl_then [`\a. (bV a, cV a)`, `{y | wB y <> 0} CROSS {y | wC y <> 0}`, `PV`]
       mp_tac cardinalityCoreTheory.FINITE_IMAGE_INJ_GENERAL >>
     impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
     irule SUBSET_FINITE >> first_assum (irule_at Any) >>
     simp[SUBSET_DEF, Abbr `sp`]) >>
  irule SUBSET_FINITE >>
  qexists_tac `{w | (!x. x NOTIN sp ==> w x = 0) /\ (!x. x IN sp ==> w x <= wB (bV x))}` >>
  conj_tac >- simp[fagt_A_24_aux_1] >>
  simp[SUBSET_DEF] >> qx_gen_tac `w` >> strip_tac >> rpt conj_tac >> rpt strip_tac
  >- (CCONTR_TAC >>
      `x IN PV` by metis_tac[fcm_multiset_def] >>
      qpat_x_assum `x NOTIN sp` mp_tac >> simp[Abbr `sp`] >>
      qpat_x_assum `_ = wB` (SUBST1_TAC o SYM) >>
      qpat_x_assum `_ = wC` (SUBST1_TAC o SYM) >>
      metis_tac[fagt_4_21_aux_pos])
  >> Cases_on `w x = 0` >> simp[] >>
  qpat_x_assum `_ = wB` (SUBST1_TAC o SYM) >>
  simp[ms_push_def] >> irule SUM_IMAGE_IN_LE >>
  fs[fagt_4_21_aux_fin, Abbr `sp`]
QED

(* aux for A.24: a set of triples with finite fibres over 't # 't codes into an infinite 't *)
Theorem fagt_A_24_aux_3:
  !(Q : ('t # 't # 'x) set).
    INFINITE univ(:'t) /\ (!b c. FINITE {y | (b,c,y) IN Q}) ==>
    ?code : 't # 't # 'x -> 't.
      !q1 q2. q1 IN Q /\ q2 IN Q /\ code q1 = code q2 ==> q1 = q2
Proof
  rpt strip_tac >>
  `!b c. ?n. INJ n {y | (b,c,y) IN Q} univ(:num)` by
    (rpt gen_tac >> `countable {y | (b,c,y) IN Q}` by simp[finite_countable] >>
     fs[countable_def] >> metis_tac[]) >>
  fs[SKOLEM_THM] >>
  `?pe : 't # 't -> 't. pb_inj pe` by metis_tac[pb_exists_p] >>
  `?i : num -> 't. INJ i univ(:num) univ(:'t)` by metis_tac[infinite_num_inj] >>
  qexists_tac `\(b,c,y). pe (pe (b,c), i (f b c y))` >>
  simp[pairTheory.FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  fs[pb_inj_def, INJ_DEF] >> res_tac >> fs[] >> res_tac >> fs[] >> res_tac >> fs[] >>
  metis_tac[]
QED

(* aux for A.24: transitions of the pullback: (b, c, pre, post) with pre, post over pre, post of b and c *)
Definition a24_Q_def:
  a24_Q (PV : 'p set) (bV : 'p -> 'p) (cV : 'p -> 'p) (B : ('p,'t) ptnet)
        (Cc : ('p,'t) ptnet) (f : ('p,'p,'t,'t) ptmor) (g : ('p,'p,'t,'t) ptmor) =
    {(b,c,sw,tw) | b IN B.trans /\ c IN Cc.trans /\ g.fT b = f.fT c /\
                   fcm_multiset PV sw /\ fcm_multiset PV tw /\
                   ms_push PV bV sw = B.pre b /\ ms_push PV cV sw = Cc.pre c /\
                   ms_push PV bV tw = B.post b /\ ms_push PV cV tw = Cc.post c}
End

(* aux for A.24: decoding a coded transition *)
Definition a24_dec_def:
  a24_dec (code : 't # 't # ('p -> num) # ('p -> num) -> 't) Q t =
    @q. q IN Q /\ code q = t
End

(* aux for A.24: the pullback net *)
Definition a24_net_def:
  a24_net (PV : 'p set) (code : 't # 't # ('p -> num) # ('p -> num) -> 't) Q =
    (<| places := PV ; trans := IMAGE code Q ;
        pre := (\t. FST (SND (SND (a24_dec code Q t)))) ;
        post := (\t. SND (SND (SND (a24_dec code Q t)))) |> : ('p,'t) ptnet)
End

(* aux for A.24: the projections of the pullback net *)
Definition a24_pr_def:
  a24_pr (code : 't # 't # ('p -> num) # ('p -> num) -> 't) Q (pV : 'p -> 'p) sel =
    (<| fP := pV ; fT := restrict (IMAGE code Q) (\t. sel (a24_dec code Q t)) |>
       : ('p,'p,'t,'t) ptmor)
End

(* aux for A.24: decoding inverts the code on Q *)
Theorem fagt_A_24_aux_4:
  (!q1 q2. q1 IN Q /\ q2 IN Q /\ code q1 = code q2 ==> q1 = q2) /\ q IN Q ==>
  a24_dec code Q (code q) = q
Proof
  rw[a24_dec_def] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* aux for A.24: the pullback net is a net, its projections are morphisms, the square commutes *)
Theorem fagt_A_24_aux_5:
  !(B : ('p,'t) ptnet) Cc (D : ('p,'t) ptnet) f g PV bV cV code.
    is_ptmor Cc D f /\ is_ptmor B D g /\
    (!a. a IN PV ==> bV a IN B.places /\ cV a IN Cc.places /\ g.fP (bV a) = f.fP (cV a)) /\
    (!a. a NOTIN PV ==> bV a = ARB /\ cV a = ARB) /\
    (!q1 q2. q1 IN a24_Q PV bV cV B Cc f g /\ q2 IN a24_Q PV bV cV B Cc f g /\
             code q1 = code q2 ==> q1 = q2) ==>
    wf_ptnet (a24_net PV code (a24_Q PV bV cV B Cc f g)) /\
    is_ptmor (a24_net PV code (a24_Q PV bV cV B Cc f g)) B
             (a24_pr code (a24_Q PV bV cV B Cc f g) bV FST) /\
    is_ptmor (a24_net PV code (a24_Q PV bV cV B Cc f g)) Cc
             (a24_pr code (a24_Q PV bV cV B Cc f g) cV (FST o SND)) /\
    ptmor_comp (a24_net PV code (a24_Q PV bV cV B Cc f g)) g
               (a24_pr code (a24_Q PV bV cV B Cc f g) bV FST) =
    ptmor_comp (a24_net PV code (a24_Q PV bV cV B Cc f g)) f
               (a24_pr code (a24_Q PV bV cV B Cc f g) cV (FST o SND))
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Q = a24_Q PV bV cV B Cc f g` >>
  `!q. q IN Q ==> a24_dec code Q (code q) = q` by metis_tac[fagt_A_24_aux_4] >>
  `!q. q IN Q ==>
       FST q IN B.trans /\ FST (SND q) IN Cc.trans /\ g.fT (FST q) = f.fT (FST (SND q)) /\
       fcm_multiset PV (FST (SND (SND q))) /\ fcm_multiset PV (SND (SND (SND q))) /\
       ms_push PV bV (FST (SND (SND q))) = B.pre (FST q) /\
       ms_push PV cV (FST (SND (SND q))) = Cc.pre (FST (SND q)) /\
       ms_push PV bV (SND (SND (SND q))) = B.post (FST q) /\
       ms_push PV cV (SND (SND (SND q))) = Cc.post (FST (SND q))` by
    simp[Abbr `Q`, a24_Q_def, PULL_EXISTS] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  rpt conj_tac
  >- (simp[a24_net_def, fagt_4_21_u1_def, PULL_EXISTS] >> rpt strip_tac >> res_tac >> gvs[])
  >- (simp[a24_net_def, a24_pr_def, fagt_4_21_u1_ptmor_def, restrict_def, PULL_EXISTS] >>
      rpt strip_tac >> res_tac >> gvs[] >> metis_tac[])
  >- (simp[a24_net_def, a24_pr_def, fagt_4_21_u1_ptmor_def, restrict_def, PULL_EXISTS] >>
      rpt strip_tac >> res_tac >> gvs[] >> metis_tac[])
  >> simp[cj 1 fagt_4_21_aux_52, a24_net_def, a24_pr_def, restrict_def, PULL_EXISTS] >>
  rpt strip_tac >> res_tac >> gvs[]
QED
