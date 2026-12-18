Theory catA_28c3

Ancestors catA_1 pred_set

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_0:
  !a b (p : 'a # 'b). ((a,b) = p) <=> (a = FST p /\ b = SND p)
Proof
  rpt gen_tac >> Cases_on `p` >> simp[]
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_1:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A B D1 A' B' D2 iA iB iA' iB'.
    is_coproduct C (A,B,D1) (iA,iB) /\
    is_coproduct D (A',B',D2) (iA',iB') ==>
    is_coproduct (prod_cat C D) ((A,A'),(B,B'),(D1,D2)) ((iA,iA'),(iB,iB'))
Proof
  rpt strip_tac >>
  fs[fagt_A_26_def] >>
  rw[fagt_A_4_def, pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD] >>
  fs[pred_setTheory.IN_CROSS] >>
  `?h. h IN C.hom D1 (FST X) /\ C.comp A D1 (FST X) h iA = FST f /\
       C.comp B D1 (FST X) h iB = FST g` by
    (first_assum (qspecl_then [`FST X`,`FST f`,`FST g`] mp_tac) >>
     impl_tac >- simp[] >> rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `?k. k IN D.hom D2 (SND X) /\ D.comp A' D2 (SND X) k iA' = SND f /\
       D.comp B' D2 (SND X) k iB' = SND g` by
    (first_assum (qspecl_then [`SND X`,`SND f`,`SND g`] mp_tac) >>
     impl_tac >- simp[] >> rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `!y y'. y IN C.hom D1 (FST X) /\ C.comp A D1 (FST X) y iA = FST f /\
          C.comp B D1 (FST X) y iB = FST g /\
          y' IN C.hom D1 (FST X) /\ C.comp A D1 (FST X) y' iA = FST f /\
          C.comp B D1 (FST X) y' iB = FST g ==> y = y'` by
    (first_assum (qspecl_then [`FST X`,`FST f`,`FST g`] mp_tac) >>
     impl_tac >- simp[] >> rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `!y y'. y IN D.hom D2 (SND X) /\ D.comp A' D2 (SND X) y iA' = SND f /\
          D.comp B' D2 (SND X) y iB' = SND g /\
          y' IN D.hom D2 (SND X) /\ D.comp A' D2 (SND X) y' iA' = SND f /\
          D.comp B' D2 (SND X) y' iB' = SND g ==> y = y'` by
    (first_assum (qspecl_then [`SND X`,`SND f`,`SND g`] mp_tac) >>
     impl_tac >- simp[] >> rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `(h,k)` >>
      REWRITE_TAC[pairTheory.FST, pairTheory.SND, fagt_A_28_c3_aux_0] >>
      ASM_REWRITE_TAC[])
  >- (rpt strip_tac >>
      irule (iffRL pairTheory.PAIR_FST_SND_EQ) >> conj_tac
      >- (first_assum irule >> rpt conj_tac >>
          TRY (FIRST_ASSUM ACCEPT_TAC) >> metis_tac[fagt_A_28_c3_aux_0])
      >- (first_assum irule >> rpt conj_tac >>
          TRY (FIRST_ASSUM ACCEPT_TAC) >> metis_tac[fagt_A_28_c3_aux_0]))
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_2:
  !(C : ('o,'m) cat) X P.
    P IN (slice_cat C X).obj <=> FST P IN C.obj /\ SND P IN C.hom (FST P) X
Proof
  rw[fagt_A_5_def]
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_3:
  !(C : ('o,'m) cat) X P Q M.
    M IN (slice_cat C X).hom P Q <=>
    ?m. M = (P,(m,Q)) /\ FST P IN C.obj /\ SND P IN C.hom (FST P) X /\
        FST Q IN C.obj /\ SND Q IN C.hom (FST Q) X /\
        m IN C.hom (FST P) (FST Q) /\
        C.comp (FST P) (FST Q) X (SND Q) m = SND P
Proof
  rw[fagt_A_5_def]
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_4:
  !(C : ('o,'m) cat) X P Q R N M.
    (slice_cat C X).comp P Q R N M =
    (P,(C.comp (FST P) (FST Q) (FST R) (FST (SND N)) (FST (SND M)),R))
Proof
  rw[fagt_A_5_def]
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_7:
  !(C : ('o,'m) cat) A B D1 iA iB X f g h q r m m'.
    is_category C /\ is_coproduct C (A,B,D1) (iA,iB) /\
    X IN C.obj /\ q IN C.obj /\
    f IN C.hom A X /\ g IN C.hom B X /\ h IN C.hom D1 X /\
    C.comp A D1 X h iA = f /\ C.comp B D1 X h iB = g /\
    r IN C.hom q X /\ m IN C.hom A q /\ m' IN C.hom B q /\
    C.comp A q X r m = f /\ C.comp B q X r m' = g ==>
    ?!k. k IN C.hom D1 q /\ C.comp A D1 q k iA = m /\
         C.comp B D1 q k iB = m' /\ C.comp D1 q X r k = h
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_coproduct _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  `?!k. k IN C.hom D1 q /\ C.comp A D1 q k iA = m /\ C.comp B D1 q k iB = m'` by
    (first_assum (qspecl_then [`q`,`m`,`m'`] mp_tac) >> asm_simp_tac (srw_ss()) []) >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `?!y. y IN C.hom D1 X /\ C.comp A D1 X y iA = f /\ C.comp B D1 X y iB = g` by
    (first_assum (qspecl_then [`X`,`f`,`g`] mp_tac) >> asm_simp_tac (srw_ss()) []) >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `C.comp D1 q X r k IN C.hom D1 X` by
    (qpat_assum `!A B Cc g f. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ _ ==> C.comp A B Cc g f IN C.hom A Cc`
       (qspecl_then [`D1`,`q`,`X`,`r`,`k`] mp_tac) >> asm_simp_tac (srw_ss()) []) >>
  `C.comp A D1 X (C.comp D1 q X r k) iA = C.comp A q X r (C.comp A D1 q k iA)` by
    (qpat_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
       (qspecl_then [`A`,`D1`,`q`,`X`,`iA`,`k`,`r`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `C.comp B D1 X (C.comp D1 q X r k) iB = C.comp B q X r (C.comp B D1 q k iB)` by
    (qpat_assum `!A B Cc D f g h. _ ==> C.comp A B D (C.comp B Cc D h g) f = _`
       (qspecl_then [`B`,`D1`,`q`,`X`,`iB`,`k`,`r`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `C.comp A D1 X (C.comp D1 q X r k) iA = f` by metis_tac[] >>
  `C.comp B D1 X (C.comp D1 q X r k) iB = g` by metis_tac[] >>
  `C.comp D1 q X r k = h` by metis_tac[] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- (qexists_tac `k` >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!k k'. (k IN C.hom D1 q /\ _) /\ _ ==> k = k'` irule >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
QED

(* aux for A.28-c3 *)
Theorem fagt_A_28_c3_aux_5:
  !(C : ('o,'m) cat) X A B D1 f g h iA iB.
    is_category C /\ is_coproduct C (A,B,D1) (iA,iB) /\
    X IN C.obj /\ f IN C.hom A X /\ g IN C.hom B X /\
    h IN C.hom D1 X /\ C.comp A D1 X h iA = f /\ C.comp B D1 X h iB = g ==>
    is_coproduct (slice_cat C X) ((A,f),(B,g),(D1,h))
      (((A,f),(iA,(D1,h))),((B,g),(iB,(D1,h))))
Proof
  rpt strip_tac >>
  qpat_assum `is_coproduct _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  REWRITE_TAC [fagt_A_26_def, fagt_A_28_c3_aux_2, fagt_A_28_c3_aux_3,
               fagt_A_28_c3_aux_4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qexists_tac `iA` >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC] >> NO_TAC) >>
  TRY (qexists_tac `iB` >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >> Cases_on `X'` >> fs[] >>
  mp_tac (Q.SPECL [`C`,`A`,`B`,`D1`,`iA`,`iB`,`X`,`f`,`g`,`h`,`q`,`r`,`m`,`m'`]
            fagt_A_28_c3_aux_7) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  pop_assum (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >>
  conj_tac
  >- (qexists_tac `((D1,h),k,q,r)` >> conj_tac
      >- (qexists_tac `k` >> rpt conj_tac >>
          FIRST [first_assum ACCEPT_TAC, REFL_TAC])
      >- (REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
          conj_tac >> first_assum ACCEPT_TAC))
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `h' = _` SUBST_ALL_TAC >>
      qpat_x_assum `h'' = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
      `m'' = m'''` by
        (first_assum (qspecl_then [`m''`,`m'''`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         DISCH_THEN ACCEPT_TAC) >>
      ASM_REWRITE_TAC [])
QED

(* Claim A.28-c3 p341 l33 | deps: Def A.26, Def A.4, Def A.5 | proof: own *)
Theorem fagt_A_28_c3:
  (!(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A B D1 A' B' D2 iA iB iA' iB'.
     is_coproduct C (A,B,D1) (iA,iB) /\
     is_coproduct D (A',B',D2) (iA',iB') ==>
     is_coproduct (prod_cat C D)
       ((A,A'),(B,B'),(D1,D2)) ((iA,iA'),(iB,iB'))) /\
  (!(C : ('o,'m) cat) X A B D1 f g iA iB.
     is_category C /\
     is_coproduct C (A,B,D1) (iA,iB) /\
     X IN C.obj /\ f IN C.hom A X /\ g IN C.hom B X ==>
     ?h. h IN C.hom D1 X /\
         C.comp A D1 X h iA = f /\ C.comp B D1 X h iB = g /\
         is_coproduct (slice_cat C X)
           ((A,f),(B,g),(D1,h))
           (((A,f),(iA,(D1,h))),((B,g),(iB,(D1,h)))))
Proof
  conj_tac
  >- metis_tac[fagt_A_28_c3_aux_1]
  >- (rpt strip_tac >>
      qpat_assum `is_coproduct _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
      first_assum (qspecl_then [`X`,`f`,`g`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
      qexists_tac `h` >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >>
      irule fagt_A_28_c3_aux_5 >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> metis_tac[])
QED
