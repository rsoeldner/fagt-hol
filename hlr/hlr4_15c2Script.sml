Theory hlr4_15c2

Ancestors graph2_2b hlr4_8c1 hlr4_13 hlr4_4 hlr4_1 catA_23 catA_19 catA_28c3 catA_14 catA_1b catA_1 graph2_2 pred_set pair

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_1:
  !(C : ('o,'m) cat) X.
    is_category C /\ X IN C.obj ==> is_category (slice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_5_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_2:
  !(C : ('o,'m) cat) X P Q N.
    N IN (slice_cat C X).hom P Q ==>
    N = (P,(FST (SND N),Q)) /\
    FST P IN C.obj /\ FST Q IN C.obj /\
    SND P IN C.hom (FST P) X /\ SND Q IN C.hom (FST Q) X /\
    FST (SND N) IN C.hom (FST P) (FST Q) /\
    C.comp (FST P) (FST Q) X (SND Q) (FST (SND N)) = SND P /\
    P IN (slice_cat C X).obj /\ Q IN (slice_cat C X).obj
Proof
  rpt gen_tac >>
  REWRITE_TAC [fagt_A_28_c3_aux_3, fagt_A_28_c3_aux_2] >> strip_tac >>
  asm_rewrite_tac[FST, SND]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_3:
  !(C : ('o,'m) cat) X A a B b Cc c D d f g f' g'.
    is_category C /\ X IN C.obj /\
    is_pullback (slice_cat C X) ((A,a),(B,b),(Cc,c),(D,d))
      (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
      (((A,a),(f',(B,b))), ((A,a),(g',(Cc,c)))) ==>
    is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  REWRITE_TAC [fagt_A_22_def, fagt_A_28_c3_aux_2, fagt_A_28_c3_aux_3,
               fagt_A_28_c3_aux_4, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> strip_tac >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `C.comp X' B X b h IN C.hom X' X /\
   C.comp X' Cc X c k = C.comp X' B X b h` by
    (conj_tac >- metis_tac[] >>
     qpat_x_assum `C.comp Cc D X d f = c` (SUBST1_TAC o SYM) >>
     qpat_x_assum `C.comp B D X d g = b` (SUBST1_TAC o SYM) >>
     metis_tac[]) >>
  first_x_assum (qspecl_then [`(X', C.comp X' B X b h)`,
    `((X', C.comp X' B X b h),(h,(B,b)))`,
    `((X', C.comp X' B X b h),(k,(Cc,c)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  impl_tac >- (simp_tac bool_ss [] >> asm_rewrite_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m` >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`((X', C.comp X' B X b h),(u,(A,a)))`,
    `((X', C.comp X' B X b h),(v,(A,a)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  disch_then irule >> asm_rewrite_tac[] >>
  `!w. w IN C.hom X' A ==>
       C.comp X' A X a w = C.comp X' B X b (C.comp X' A B f' w)` by
    (qpat_x_assum `C.comp A B X b f' = a` (SUBST1_TAC o SYM) >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_4:
  !(C : ('o,'m) cat) X Pa Pb Pc Pd u v u' v'.
    is_category C /\ X IN C.obj ==>
    (is_pullback (slice_cat C X) (Pa,Pb,Pc,Pd) (u,v) (u',v') <=>
     u IN (slice_cat C X).hom Pc Pd /\ v IN (slice_cat C X).hom Pb Pd /\
     u' IN (slice_cat C X).hom Pa Pb /\ v' IN (slice_cat C X).hom Pa Pc /\
     is_pullback C (FST Pa,FST Pb,FST Pc,FST Pd)
       (FST (SND u),FST (SND v)) (FST (SND u'),FST (SND v')))
Proof
  rpt gen_tac >> strip_tac >>
  map_every PairCases_on [`Pa`,`Pb`,`Pc`,`Pd`] >>
  eq_tac >> strip_tac
  >- (`u IN (slice_cat C X).hom (Pc0,Pc1) (Pd0,Pd1) /\
       v IN (slice_cat C X).hom (Pb0,Pb1) (Pd0,Pd1) /\
       u' IN (slice_cat C X).hom (Pa0,Pa1) (Pb0,Pb1) /\
       v' IN (slice_cat C X).hom (Pa0,Pa1) (Pc0,Pc1)` by
        (qpat_x_assum `is_pullback _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
         asm_rewrite_tac[]) >>
      asm_rewrite_tac[] >>
      rpt (first_x_assum (fn th => SUBST_ALL_TAC
        (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)))) >>
      REWRITE_TAC [FST, SND] >>
      irule fagt_4_15_c2_aux_3 >> asm_rewrite_tac[] >>
      first_assum (irule_at Any) >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `_ IN (slice_cat C X).hom _ _` (fn th =>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th))))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
  qspecl_then [`C`,`X`,`Pa0`,`Pb0`,`Pc0`,`Pd0`,`FST (SND u)`,`FST (SND v)`,
    `FST (SND u')`,`FST (SND v')`,`Pb1`,`Pc1`,`Pd1`] mp_tac
    fagt_A_23_aux_slice >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_5:
  !(C : ('o,'m) cat) X Pa Pb Pc Pd u v u' v' D0 s t.
    is_category C /\ X IN C.obj /\
    is_pushout C (FST Pa,FST Pb,FST Pc,D0) (FST (SND u),FST (SND v)) (t,s) ==>
    (is_pushout (slice_cat C X) (Pa,Pb,Pc,Pd) (u,v) (u',v') <=>
     u IN (slice_cat C X).hom Pa Pb /\ v IN (slice_cat C X).hom Pa Pc /\
     u' IN (slice_cat C X).hom Pc Pd /\ v' IN (slice_cat C X).hom Pb Pd /\
     is_pushout C (FST Pa,FST Pb,FST Pc,FST Pd)
       (FST (SND u),FST (SND v)) (FST (SND u'),FST (SND v')))
Proof
  rpt gen_tac >> strip_tac >>
  map_every PairCases_on [`Pa`,`Pb`,`Pc`,`Pd`] >>
  reverse eq_tac >> strip_tac
  >- (rpt (qpat_x_assum `_ IN (slice_cat C X).hom _ _` (fn th =>
        SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
        strip_assume_tac (REWRITE_RULE [FST, SND]
          (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th))))) >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      irule fagt_A_19_aux_slice_po >> asm_rewrite_tac[]) >>
  `u IN (slice_cat C X).hom (Pa0,Pa1) (Pb0,Pb1) /\
   v IN (slice_cat C X).hom (Pa0,Pa1) (Pc0,Pc1) /\
   u' IN (slice_cat C X).hom (Pc0,Pc1) (Pd0,Pd1) /\
   v' IN (slice_cat C X).hom (Pb0,Pb1) (Pd0,Pd1)` by
    (qpat_x_assum `is_pushout (slice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  rpt (qpat_x_assum `_ IN (slice_cat C X).hom _ _` (fn th =>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th))))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> REWRITE_TAC [FST, SND] >>
  qspecl_then [`C`,`X`,`Pa0`,`Pb0`,`Pc0`,`D0`,`FST (SND u)`,`FST (SND v)`,
    `s`,`t`,`Pa1`,`Pb1`,`Pc1`] mp_tac fagt_A_19_aux_slice >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `is_category (slice_cat C X)` by
    (irule fagt_4_15_c2_aux_1 >> asm_rewrite_tac[]) >>
  drule_then (qspecl_then [`(Pa0,Pa1)`,`(Pb0,Pb1)`,`(Pc0,Pc1)`,`(D0,d)`,
    `(Pd0,Pd1)`] mp_tac) (CONJUNCT1 fagt_A_18_c1) >>
  disch_then drule >> disch_then drule >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qpat_x_assum `!x x'. _` kall_tac >>
  qpat_assum `x IN _` (fn th =>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th)))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ, fagt_A_28_c3_aux_4]) >>
  `iso C D0 Pd0 (FST (SND x))` by
    (qspecl_then [`C`,`X`,`(D0,d)`,`(Pd0,Pd1)`,`FST (SND x)`] mp_tac
       (CONJUNCT1 (CONJUNCT2 fagt_A_11_c2)) >>
     REWRITE_TAC [FST, SND] >> (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (fn th => REWRITE_TAC [GSYM th]) >> asm_rewrite_tac[]) >>
  drule_then (qspecl_then [`Pa0`,`Pb0`,`Pc0`,`D0`,`Pd0`] mp_tac)
    (CONJUNCT2 fagt_A_18_c1) >>
  disch_then drule >> disch_then drule >> asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_6:
  !(C : ('o,'m) cat) X M A B Cc D m f g n A' B' Cc' D' a b c d m' f' g' n'.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M /\
    a IN (slice_cat C X).hom A' A /\ b IN (slice_cat C X).hom B' B /\
    c IN (slice_cat C X).hom Cc' Cc /\ d IN (slice_cat C X).hom D' D /\
    m' IN (slice_cat C X).hom A' B' /\ f' IN (slice_cat C X).hom A' Cc' /\
    g' IN (slice_cat C X).hom B' D' /\ n' IN (slice_cat C X).hom Cc' D' /\
    (slice_cat C X).comp A' A Cc f a = (slice_cat C X).comp A' Cc' Cc c f' /\
    (slice_cat C X).comp A' A B m a = (slice_cat C X).comp A' B' B b m' /\
    (slice_cat C X).comp A' B' D' g' m' = (slice_cat C X).comp A' Cc' D' n' f' /\
    (slice_cat C X).comp Cc' D' D d n' = (slice_cat C X).comp Cc' Cc D n c /\
    (slice_cat C X).comp B' D' D d g' = (slice_cat C X).comp B' B D g b /\
    (slice_cat C X).comp A B D g m = (slice_cat C X).comp A Cc D n f /\
    is_pullback (slice_cat C X) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (slice_cat C X) (A',B',A,B) (m,b) (m',a) /\
    g IN (slice_cat C X).hom B D /\ n IN (slice_cat C X).hom Cc D /\
    (FST (SND m) IN M \/ FST (SND f) IN M) ==>
    (FST A' IN C.obj /\ FST B' IN C.obj /\ FST Cc' IN C.obj /\
     FST D' IN C.obj /\
     FST (SND a) IN C.hom (FST A') (FST A) /\
     FST (SND b) IN C.hom (FST B') (FST B) /\
     FST (SND c) IN C.hom (FST Cc') (FST Cc) /\
     FST (SND d) IN C.hom (FST D') (FST D) /\
     FST (SND m') IN C.hom (FST A') (FST B') /\
     FST (SND f') IN C.hom (FST A') (FST Cc') /\
     FST (SND g') IN C.hom (FST B') (FST D') /\
     FST (SND n') IN C.hom (FST Cc') (FST D') /\
     C.comp (FST A') (FST A) (FST Cc) (FST (SND f)) (FST (SND a)) =
       C.comp (FST A') (FST Cc') (FST Cc) (FST (SND c)) (FST (SND f')) /\
     C.comp (FST A') (FST A) (FST B) (FST (SND m)) (FST (SND a)) =
       C.comp (FST A') (FST B') (FST B) (FST (SND b)) (FST (SND m')) /\
     C.comp (FST A') (FST B') (FST D') (FST (SND g')) (FST (SND m')) =
       C.comp (FST A') (FST Cc') (FST D') (FST (SND n')) (FST (SND f')) /\
     C.comp (FST Cc') (FST D') (FST D) (FST (SND d)) (FST (SND n')) =
       C.comp (FST Cc') (FST Cc) (FST D) (FST (SND n)) (FST (SND c)) /\
     C.comp (FST B') (FST D') (FST D) (FST (SND d)) (FST (SND g')) =
       C.comp (FST B') (FST B) (FST D) (FST (SND g)) (FST (SND b)) /\
     C.comp (FST A) (FST B) (FST D) (FST (SND g)) (FST (SND m)) =
       C.comp (FST A) (FST Cc) (FST D) (FST (SND n)) (FST (SND f)) /\
     is_pullback C (FST A',FST Cc',FST A,FST Cc)
       (FST (SND f),FST (SND c)) (FST (SND f'),FST (SND a)) /\
     is_pullback C (FST A',FST B',FST A,FST B)
       (FST (SND m),FST (SND b)) (FST (SND m'),FST (SND a))) /\
    ((is_pushout (slice_cat C X) (A',B',Cc',D') (m',f') (n',g') <=>
      is_pullback (slice_cat C X) (Cc',D',Cc,D) (n,d) (n',c) /\
      is_pullback (slice_cat C X) (B',D',B,D) (g,d) (g',b)) <=>
     (is_pushout C (FST A',FST B',FST Cc',FST D')
        (FST (SND m'),FST (SND f')) (FST (SND n'),FST (SND g')) <=>
      is_pullback C (FST Cc',FST D',FST Cc,FST D)
        (FST (SND n),FST (SND d)) (FST (SND n'),FST (SND c)) /\
      is_pullback C (FST B',FST D',FST B,FST D)
        (FST (SND g),FST (SND d)) (FST (SND g'),FST (SND b))))
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    strip_assume_tac)) >>
  qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
    RULE_ASSUM_TAC (REWRITE_RULE [fagt_A_28_c3_aux_4, PAIR_EQ,
      MATCH_MP fagt_4_15_c2_aux_4 (CONJ c x)]) >>
    REWRITE_TAC [MATCH_MP fagt_4_15_c2_aux_4 (CONJ c x)])) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  map_every (fn q => qpat_assum q
      (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2))
    [`a IN _`,`b IN _`,`c IN _`,`d IN _`,`m' IN _`,`f' IN _`,`g' IN _`,
     `n' IN _`] >>
  asm_rewrite_tac[] >>
  `FST (SND m') IN M \/ FST (SND f') IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 8 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     metis_tac[]) >>
  `?D0 t s. is_pushout C (FST A',FST B',FST Cc',D0)
     (FST (SND m'),FST (SND f')) (t,s)` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then irule >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`A'`,`B'`,`Cc'`,`D'`,`m'`,`f'`,`n'`,`g'`,`D0`,`s`,`t`]
    mp_tac fagt_4_15_c2_aux_5 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_7:
  !(C : ('o,'m) cat) X M A B Cc D m f g n.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (slice_cat C X) (A,B,Cc,D) (m,f) (n,g) /\
    (FST (SND m) IN M \/ FST (SND f) IN M) /\
    is_van_kampen_square C (FST A) (FST B) (FST Cc) (FST D)
      (FST (SND m)) (FST (SND f)) (FST (SND g)) (FST (SND n)) ==>
    is_van_kampen_square (slice_cat C X) A B Cc D m f g n
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (strip_assume_tac o REWRITE_RULE [fagt_4_1_def])))))) >>
  PURE_REWRITE_TAC [fagt_4_1_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `g IN (slice_cat C X).hom B D /\ n IN (slice_cat C X).hom Cc D` by
    (qpat_x_assum `is_pushout (slice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`,`A'`,`B'`,`Cc'`,
    `D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] mp_tac fagt_4_15_c2_aux_6 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (fn th => REWRITE_TAC [th])) >>
  first_x_assum (qspecl_then [`FST A'`,`FST B'`,`FST Cc'`,`FST D'`,
    `FST (SND a)`,`FST (SND b)`,`FST (SND c)`,`FST (SND d)`,`FST (SND m')`,
    `FST (SND f')`,`FST (SND g')`,`FST (SND n')`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_8:
  !(C : ('o,'m) cat) X M A B Cc D m f g n.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (slice_cat C X) (A,B,Cc,D) (m,f) (n,g) /\
    FST (SND m) IN M /\
    is_weak_vk_square C M (FST A) (FST B) (FST Cc) (FST D)
      (FST (SND m)) (FST (SND f)) (FST (SND g)) (FST (SND n)) ==>
    is_weak_vk_square (slice_cat C X) {N | FST (SND N) IN M} A B Cc D m f g n
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def])))))) >>
  PURE_REWRITE_TAC [fagt_4_13_wvk_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (SIMP_CONV std_ss [GSPECIFICATION])) >>
  disch_then (fn th =>
    let val cs = CONJUNCTS th in
      map_every assume_tac (List.take (cs, 20)) >>
      assume_tac (REWRITE_RULE [GSYM CONJ_ASSOC]
        (LIST_CONJ (List.drop (cs, 20)))) end) >>
  `g IN (slice_cat C X).hom B D /\ n IN (slice_cat C X).hom Cc D` by
    (qpat_x_assum `is_pushout (slice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`,`A'`,`B'`,`Cc'`,
    `D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] mp_tac fagt_4_15_c2_aux_6 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (fn th => REWRITE_TAC [th])) >>
  first_x_assum (qspecl_then [`FST A'`,`FST B'`,`FST Cc'`,`FST D'`,
    `FST (SND a)`,`FST (SND b)`,`FST (SND c)`,`FST (SND d)`,`FST (SND m')`,
    `FST (SND f')`,`FST (SND g')`,`FST (SND n')`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_9:
  !(C : ('o,'m) cat) X P Q N.
    is_category C /\ X IN C.obj /\ iso (slice_cat C X) P Q N ==>
    iso C (FST P) (FST Q) (FST (SND N))
Proof
  rpt strip_tac >>
  `N IN (slice_cat C X).hom P Q /\ P IN (slice_cat C X).obj /\
   Q IN (slice_cat C X).obj` by
    (qpat_assum `iso _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`P`,`Q`,`FST (SND N)`] mp_tac
    (CONJUNCT1 (CONJUNCT2 fagt_A_11_c2)) >>
  qpat_assum `N IN _` (fn th =>
    REWRITE_TAC [GSYM (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th))]) >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_10:
  !(C : ('o,'m) cat) X M A B Cc D m f n g.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (slice_cat C X) (A,B,Cc,D) (m,f) (n,g) /\
    (FST (SND m) IN M \/ FST (SND f) IN M) ==>
    is_pushout C (FST A,FST B,FST Cc,FST D)
      (FST (SND m),FST (SND f)) (FST (SND n),FST (SND g))
Proof
  rpt gen_tac >> strip_tac >>
  `m IN (slice_cat C X).hom A B /\ f IN (slice_cat C X).hom A Cc` by
    (qpat_assum `is_pushout _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  map_every (fn q => qpat_assum q
      (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2))
    [`m IN _`,`f IN _`] >>
  `?D0 t s. is_pushout C (FST A,FST B,FST Cc,D0)
     (FST (SND m),FST (SND f)) (t,s)` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     disch_then irule >> asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`,`D0`,`s`,`t`]
    mp_tac fagt_4_15_c2_aux_5 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn th => qpat_x_assum `is_pushout (slice_cat _ _) _ _ _`
    (strip_assume_tac o REWRITE_RULE [th])) >>
  first_assum ACCEPT_TAC
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_11:
  !(M : 'm set) (N : ('o # 'm) # 'm # 'o # 'm).
    N IN {N | FST (SND N) IN M} <=> FST (SND N) IN M
Proof
  simp[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_12:
  !(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M ==>
    is_weak_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}
Proof
  rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [fagt_4_13_def] >>
  REWRITE_TAC [fagt_4_15_c2_aux_11, fagt_A_28_c3_aux_4, FST, SND] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`C`,`X`,`A`,`B`,`f`] mp_tac fagt_A_14_aux_6 >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (fn th => REWRITE_TAC [CONJUNCT1 th]) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 1 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then irule >>
      qpat_x_assum `f IN _`
        (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2) >>
      asm_rewrite_tac[])
  >- (rpt strip_tac >>
      `iso C (FST A') (FST A) (FST (SND i)) /\
       iso C (FST B) (FST B') (FST (SND j))` by
        metis_tac[fagt_4_15_c2_aux_9] >>
      `FST A' IN C.obj /\ FST B' IN C.obj` by metis_tac[fagt_A_9_def] >>
      qpat_x_assum `f IN _`
        (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST A'`,`FST B'`,
        `FST (SND f)`,`FST (SND i)`,`FST (SND j)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt strip_tac >>
      map_every (fn q => qpat_x_assum q
          (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2))
        [`f IN _`,`g IN _`] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 3 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt strip_tac >>
      map_every (fn q => qpat_x_assum q
          (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_2))
        [`f IN _`,`g IN _`] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 4 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      map_every PairCases_on [`A`,`B`,`Cc`] >>
      map_every (fn q => qpat_x_assum q (fn th =>
          SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
          strip_assume_tac (REWRITE_RULE [FST, SND]
            (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th)))))
        [`m IN _`,`f IN _`] >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`A0`,`B0`,`Cc0`,
        `FST (SND m)`,`FST (SND f)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (qx_choosel_then [`D0`,`t`,`s`] assume_tac) >>
      qspecl_then [`C`,`X`,`A0`,`B0`,`Cc0`,`D0`,`FST (SND m)`,`FST (SND f)`,
        `s`,`t`,`A1`,`B1`,`Cc1`] mp_tac fagt_A_19_aux_slice >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      first_assum (irule_at Any))
  >- (rpt gen_tac >> strip_tac >>
      map_every PairCases_on [`B`,`Cc`,`D`] >>
      map_every (fn q => qpat_x_assum q (fn th =>
          SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_2 th)) >>
          strip_assume_tac (REWRITE_RULE [FST, SND]
            (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_2 th)))))
        [`f IN _`,`g IN _`] >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`B0`,`Cc0`,`D0`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (qx_choosel_then [`Pa`,`p`,`q`] assume_tac) >>
      qspecl_then [`C`,`X`,`Pa`,`B0`,`Cc0`,`D0`,`FST (SND f)`,`FST (SND g)`,
        `p`,`q`,`B1`,`Cc1`,`D1`] mp_tac fagt_A_23_aux_slice >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      first_assum (irule_at Any))
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`C`,`X`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
        fagt_4_15_c2_aux_10 >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 7 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,`FST D`,
        `FST (SND m)`,`FST (SND f)`,`FST (SND n)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
        REWRITE_TAC [MATCH_MP fagt_4_15_c2_aux_4 (CONJ c x)])) >>
      strip_tac >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 8 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,`FST D`,
        `FST (SND f)`,`FST (SND g)`,`FST (SND f')`,`FST (SND g')`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`C`,`X`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
        fagt_4_15_c2_aux_10 >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      irule fagt_4_15_c2_aux_8 >> asm_rewrite_tac[] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then irule >> asm_rewrite_tac[])
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_13:
  !(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj /\ is_adhesive_hlr_category C M ==>
    is_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    (irule fagt_4_8_c1_aux_13 >> first_assum ACCEPT_TAC) >>
  `is_weak_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}` by
    (irule fagt_4_15_c2_aux_12 >> asm_rewrite_tac[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  PURE_ONCE_REWRITE_TAC [fagt_4_9_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  REWRITE_TAC [fagt_4_15_c2_aux_11] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`C`,`X`,`M`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
    fagt_4_15_c2_aux_10 >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  irule fagt_4_15_c2_aux_7 >> asm_rewrite_tac[] >>
  (conj_tac >- (qexists_tac `M` >> asm_rewrite_tac[])) >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_9_def]) >>
  disch_then irule >> asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_14:
  !(C : ('o,'m) cat) X.
    is_category C /\ X IN C.obj ==> is_category (coslice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_7_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_15:
  !(C : ('o,'m) cat) X P Q N.
    N IN (coslice_cat C X).hom P Q ==>
    N = (P,(FST (SND N),Q)) /\
    FST P IN C.obj /\ FST Q IN C.obj /\
    SND P IN C.hom X (FST P) /\ SND Q IN C.hom X (FST Q) /\
    FST (SND N) IN C.hom (FST P) (FST Q) /\
    C.comp X (FST P) (FST Q) (FST (SND N)) (SND P) = SND Q /\
    P IN (coslice_cat C X).obj /\ Q IN (coslice_cat C X).obj
Proof
  rpt gen_tac >>
  REWRITE_TAC [fagt_A_19_aux_co_hom, fagt_A_19_aux_co_obj] >> strip_tac >>
  asm_rewrite_tac[FST, SND]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_16:
  !(C : ('o,'m) cat) X A a B b Cc c D d f g f' g'.
    is_category C /\ X IN C.obj /\
    is_pushout (coslice_cat C X) ((A,a),(B,b),(Cc,c),(D,d))
      (((A,a),(f,(B,b))), ((A,a),(g,(Cc,c))))
      (((Cc,c),(f',(D,d))), ((B,b),(g',(D,d)))) ==>
    is_pushout C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pushout _ _ _ _` mp_tac >>
  REWRITE_TAC [fagt_A_17_def, fagt_A_19_aux_co_obj, fagt_A_19_aux_co_hom,
               fagt_A_19_aux_co_comp, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> strip_tac >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `C.comp X B X' h b IN C.hom X X' /\
   C.comp X Cc X' k c = C.comp X B X' h b` by
    (conj_tac >- metis_tac[] >>
     qpat_x_assum `C.comp X A Cc g a = c` (SUBST1_TAC o SYM) >>
     qpat_x_assum `C.comp X A B f a = b` (SUBST1_TAC o SYM) >>
     metis_tac[]) >>
  first_x_assum (qspecl_then [`(X', C.comp X B X' h b)`,
    `((B,b),(h,(X', C.comp X B X' h b)))`,
    `((Cc,c),(k,(X', C.comp X B X' h b)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  impl_tac >- (simp_tac bool_ss [] >> asm_rewrite_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m` >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`((D,d),(u,(X', C.comp X B X' h b)))`,
    `((D,d),(v,(X', C.comp X B X' h b)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  disch_then irule >> asm_rewrite_tac[] >>
  `!w. w IN C.hom D X' ==>
       C.comp X D X' w d = C.comp X B X' (C.comp B D X' w g') b` by
    (qpat_x_assum `C.comp X B D g' b = d` (SUBST1_TAC o SYM) >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_17:
  !(C : ('o,'m) cat) X Pa Pb Pc Pd u v u' v'.
    is_category C /\ X IN C.obj ==>
    (is_pushout (coslice_cat C X) (Pa,Pb,Pc,Pd) (u,v) (u',v') <=>
     u IN (coslice_cat C X).hom Pa Pb /\ v IN (coslice_cat C X).hom Pa Pc /\
     u' IN (coslice_cat C X).hom Pc Pd /\ v' IN (coslice_cat C X).hom Pb Pd /\
     is_pushout C (FST Pa,FST Pb,FST Pc,FST Pd)
       (FST (SND u),FST (SND v)) (FST (SND u'),FST (SND v')))
Proof
  rpt gen_tac >> strip_tac >>
  map_every PairCases_on [`Pa`,`Pb`,`Pc`,`Pd`] >>
  eq_tac >> strip_tac
  >- (`u IN (coslice_cat C X).hom (Pa0,Pa1) (Pb0,Pb1) /\
       v IN (coslice_cat C X).hom (Pa0,Pa1) (Pc0,Pc1) /\
       u' IN (coslice_cat C X).hom (Pc0,Pc1) (Pd0,Pd1) /\
       v' IN (coslice_cat C X).hom (Pb0,Pb1) (Pd0,Pd1)` by
        (qpat_x_assum `is_pushout _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
         asm_rewrite_tac[]) >>
      asm_rewrite_tac[] >>
      rpt (first_x_assum (fn th => SUBST_ALL_TAC
        (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)))) >>
      REWRITE_TAC [FST, SND] >>
      irule fagt_4_15_c2_aux_16 >> asm_rewrite_tac[] >>
      first_assum (irule_at Any) >> asm_rewrite_tac[]) >>
  rpt (qpat_x_assum `_ IN (coslice_cat C X).hom _ _` (fn th =>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th))))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
  qpat_x_assum `C.comp X Pb0 Pd0 _ Pb1 = Pd1` (SUBST_ALL_TAC o SYM) >>
  irule fagt_A_19_aux_coslice_po >> asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_18:
  !(C : ('o,'m) cat) A A'' B Cc D f g f' g' d.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    iso C A'' A d ==>
    is_pullback C (A'',B,Cc,D) (f,g)
      (C.comp A'' A B f' d, C.comp A'' A Cc g' d)
Proof
  rpt strip_tac >>
  `is_category (op_cat C)` by simp[fagt_2_27_aux_1] >>
  `iso (op_cat C) A A'' d` by
    (qpat_x_assum `iso _ _ _ _` mp_tac >>
     simp[fagt_A_9_def, op_cat_def] >> metis_tac[]) >>
  `is_pushout (op_cat C) (D,B,Cc,A) (g,f) (g',f')` by
    asm_rewrite_tac[GSYM fagt_2_27_aux_2] >>
  drule_all (CONJUNCT2 fagt_A_18_c1) >>
  REWRITE_TAC [fagt_2_27_aux_2] >>
  `(op_cat C).comp Cc A A'' d g' = C.comp A'' A Cc g' d /\
   (op_cat C).comp B A A'' d f' = C.comp A'' A B f' d` by simp[op_cat_def] >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_19:
  !(C : ('o,'m) cat) X Pa Pb Pc Pd u v u' v' A0 p q.
    is_category C /\ X IN C.obj /\
    is_pullback C (A0,FST Pb,FST Pc,FST Pd) (FST (SND u),FST (SND v)) (p,q) ==>
    (is_pullback (coslice_cat C X) (Pa,Pb,Pc,Pd) (u,v) (u',v') <=>
     u IN (coslice_cat C X).hom Pc Pd /\ v IN (coslice_cat C X).hom Pb Pd /\
     u' IN (coslice_cat C X).hom Pa Pb /\ v' IN (coslice_cat C X).hom Pa Pc /\
     is_pullback C (FST Pa,FST Pb,FST Pc,FST Pd)
       (FST (SND u),FST (SND v)) (FST (SND u'),FST (SND v')))
Proof
  rpt gen_tac >> strip_tac >>
  map_every PairCases_on [`Pa`,`Pb`,`Pc`,`Pd`] >>
  reverse eq_tac >> strip_tac
  >- (rpt (qpat_x_assum `_ IN (coslice_cat C X).hom _ _` (fn th =>
        SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
        strip_assume_tac (REWRITE_RULE [FST, SND]
          (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th))))) >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      qspecl_then [`C`,`X`,`Pa0`,`Pb0`,`Pc0`,`Pd0`,`FST (SND u)`,
        `FST (SND v)`,`FST (SND u')`,`FST (SND v')`,`Pb1`,`Pc1`,`Pd1`]
        mp_tac fagt_A_23_aux_coslice >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      `a = Pa1` suffices_by (disch_then (SUBST_ALL_TAC o SYM) >>
                             first_assum ACCEPT_TAC) >>
      qpat_x_assum `is_pullback C (Pa0,_,_,_) _ _`
        (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
      first_x_assum (qspecl_then [`X`,`Pb1`,`Pc1`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (strip_assume_tac o
        CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
      first_x_assum irule >> asm_rewrite_tac[]) >>
  `u IN (coslice_cat C X).hom (Pc0,Pc1) (Pd0,Pd1) /\
   v IN (coslice_cat C X).hom (Pb0,Pb1) (Pd0,Pd1) /\
   u' IN (coslice_cat C X).hom (Pa0,Pa1) (Pb0,Pb1) /\
   v' IN (coslice_cat C X).hom (Pa0,Pa1) (Pc0,Pc1)` by
    (qpat_x_assum `is_pullback (coslice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
     asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  rpt (qpat_x_assum `_ IN (coslice_cat C X).hom _ _` (fn th =>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th))))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> REWRITE_TAC [FST, SND] >>
  qspecl_then [`C`,`X`,`A0`,`Pb0`,`Pc0`,`Pd0`,`FST (SND u)`,
    `FST (SND v)`,`p`,`q`,`Pb1`,`Pc1`,`Pd1`]
    mp_tac fagt_A_23_aux_coslice >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `is_category (coslice_cat C X)` by
    (irule fagt_4_15_c2_aux_14 >> asm_rewrite_tac[]) >>
  drule_then (qspecl_then [`(A0,a)`,`(Pa0,Pa1)`,`(Pb0,Pb1)`,`(Pc0,Pc1)`,
    `(Pd0,Pd1)`] mp_tac) (CONJUNCT1 fagt_2_27) >>
  disch_then drule >> disch_then drule >> strip_tac >>
  `d IN (coslice_cat C X).hom (Pa0,Pa1) (A0,a)` by
    (qpat_assum `iso _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
     asm_rewrite_tac[]) >>
  pop_assum (fn th =>
    assume_tac th >>
    SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
    strip_assume_tac (REWRITE_RULE [FST, SND]
      (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th)))) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ, fagt_A_19_aux_co_comp]) >>
  `iso C Pa0 A0 (FST (SND d))` by
    (qspecl_then [`C`,`X`,`(Pa0,Pa1)`,`(A0,a)`,`FST (SND d)`] mp_tac
       (CONJUNCT2 (CONJUNCT2 fagt_A_11_c2)) >>
     REWRITE_TAC [FST, SND] >> (impl_tac >- asm_rewrite_tac[]) >>
     disch_then (fn th => REWRITE_TAC [GSYM th]) >> asm_rewrite_tac[]) >>
  drule_then (qspecl_then [`A0`,`Pa0`,`Pb0`,`Pc0`,`Pd0`] mp_tac)
    fagt_4_15_c2_aux_18 >>
  disch_then drule >> disch_then drule >> asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_20:
  !(C : ('o,'m) cat) X Pa Pb Pc Pd u v u' v'.
    is_category C /\ X IN C.obj /\
    (?A0 p q. is_pullback C (A0,FST Pb,FST Pc,FST Pd)
                (FST (SND u),FST (SND v)) (p,q)) ==>
    (is_pullback (coslice_cat C X) (Pa,Pb,Pc,Pd) (u,v) (u',v') <=>
     u IN (coslice_cat C X).hom Pc Pd /\ v IN (coslice_cat C X).hom Pb Pd /\
     u' IN (coslice_cat C X).hom Pa Pb /\ v' IN (coslice_cat C X).hom Pa Pc /\
     is_pullback C (FST Pa,FST Pb,FST Pc,FST Pd)
       (FST (SND u),FST (SND v)) (FST (SND u'),FST (SND v')))
Proof
  rpt gen_tac >> strip_tac >>
  irule fagt_4_15_c2_aux_19 >> asm_rewrite_tac[] >>
  first_assum (irule_at Any)
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_21:
  !(C : ('o,'m) cat) X A B Cc D m f g n A' B' Cc' D' a b c d m' f' g' n'.
    is_category C /\ X IN C.obj /\
    (?P p q. is_pullback C (P,FST Cc',FST A,FST Cc)
               (FST (SND f),FST (SND c)) (p,q)) /\
    (?P p q. is_pullback C (P,FST B',FST A,FST B)
               (FST (SND m),FST (SND b)) (p,q)) /\
    (?P p q. is_pullback C (P,FST D',FST Cc,FST D)
               (FST (SND n),FST (SND d)) (p,q)) /\
    (?P p q. is_pullback C (P,FST D',FST B,FST D)
               (FST (SND g),FST (SND d)) (p,q)) /\
    a IN (coslice_cat C X).hom A' A /\ b IN (coslice_cat C X).hom B' B /\
    c IN (coslice_cat C X).hom Cc' Cc /\ d IN (coslice_cat C X).hom D' D /\
    m' IN (coslice_cat C X).hom A' B' /\ f' IN (coslice_cat C X).hom A' Cc' /\
    g' IN (coslice_cat C X).hom B' D' /\ n' IN (coslice_cat C X).hom Cc' D' /\
    (coslice_cat C X).comp A' A Cc f a = (coslice_cat C X).comp A' Cc' Cc c f' /\
    (coslice_cat C X).comp A' A B m a = (coslice_cat C X).comp A' B' B b m' /\
    (coslice_cat C X).comp A' B' D' g' m' =
      (coslice_cat C X).comp A' Cc' D' n' f' /\
    (coslice_cat C X).comp Cc' D' D d n' = (coslice_cat C X).comp Cc' Cc D n c /\
    (coslice_cat C X).comp B' D' D d g' = (coslice_cat C X).comp B' B D g b /\
    (coslice_cat C X).comp A B D g m = (coslice_cat C X).comp A Cc D n f /\
    is_pullback (coslice_cat C X) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (coslice_cat C X) (A',B',A,B) (m,b) (m',a) /\
    g IN (coslice_cat C X).hom B D /\ n IN (coslice_cat C X).hom Cc D ==>
    (FST A' IN C.obj /\ FST B' IN C.obj /\ FST Cc' IN C.obj /\
     FST D' IN C.obj /\
     FST (SND a) IN C.hom (FST A') (FST A) /\
     FST (SND b) IN C.hom (FST B') (FST B) /\
     FST (SND c) IN C.hom (FST Cc') (FST Cc) /\
     FST (SND d) IN C.hom (FST D') (FST D) /\
     FST (SND m') IN C.hom (FST A') (FST B') /\
     FST (SND f') IN C.hom (FST A') (FST Cc') /\
     FST (SND g') IN C.hom (FST B') (FST D') /\
     FST (SND n') IN C.hom (FST Cc') (FST D') /\
     C.comp (FST A') (FST A) (FST Cc) (FST (SND f)) (FST (SND a)) =
       C.comp (FST A') (FST Cc') (FST Cc) (FST (SND c)) (FST (SND f')) /\
     C.comp (FST A') (FST A) (FST B) (FST (SND m)) (FST (SND a)) =
       C.comp (FST A') (FST B') (FST B) (FST (SND b)) (FST (SND m')) /\
     C.comp (FST A') (FST B') (FST D') (FST (SND g')) (FST (SND m')) =
       C.comp (FST A') (FST Cc') (FST D') (FST (SND n')) (FST (SND f')) /\
     C.comp (FST Cc') (FST D') (FST D) (FST (SND d)) (FST (SND n')) =
       C.comp (FST Cc') (FST Cc) (FST D) (FST (SND n)) (FST (SND c)) /\
     C.comp (FST B') (FST D') (FST D) (FST (SND d)) (FST (SND g')) =
       C.comp (FST B') (FST B) (FST D) (FST (SND g)) (FST (SND b)) /\
     C.comp (FST A) (FST B) (FST D) (FST (SND g)) (FST (SND m)) =
       C.comp (FST A) (FST Cc) (FST D) (FST (SND n)) (FST (SND f)) /\
     is_pullback C (FST A',FST Cc',FST A,FST Cc)
       (FST (SND f),FST (SND c)) (FST (SND f'),FST (SND a)) /\
     is_pullback C (FST A',FST B',FST A,FST B)
       (FST (SND m),FST (SND b)) (FST (SND m'),FST (SND a))) /\
    ((is_pushout (coslice_cat C X) (A',B',Cc',D') (m',f') (n',g') <=>
      is_pullback (coslice_cat C X) (Cc',D',Cc,D) (n,d) (n',c) /\
      is_pullback (coslice_cat C X) (B',D',B,D) (g,d) (g',b)) <=>
     (is_pushout C (FST A',FST B',FST Cc',FST D')
        (FST (SND m'),FST (SND f')) (FST (SND n'),FST (SND g')) <=>
      is_pullback C (FST Cc',FST D',FST Cc,FST D)
        (FST (SND n),FST (SND d)) (FST (SND n'),FST (SND c)) /\
      is_pullback C (FST B',FST D',FST B,FST D)
        (FST (SND g),FST (SND d)) (FST (SND g'),FST (SND b))))
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        strip_assume_tac)))))) >>
  qspecl_then [`C`,`X`,`A'`,`Cc'`,`A`,`Cc`,`f`,`c`,`f'`,`a`] mp_tac
    fagt_4_15_c2_aux_20 >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then assume_tac >>
  qspecl_then [`C`,`X`,`A'`,`B'`,`A`,`B`,`m`,`b`,`m'`,`a`] mp_tac
    fagt_4_15_c2_aux_20 >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then assume_tac >>
  qspecl_then [`C`,`X`,`Cc'`,`D'`,`Cc`,`D`,`n`,`d`,`n'`,`c`] mp_tac
    fagt_4_15_c2_aux_20 >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then (fn th => REWRITE_TAC [th]) >>
  qspecl_then [`C`,`X`,`B'`,`D'`,`B`,`D`,`g`,`d`,`g'`,`b`] mp_tac
    fagt_4_15_c2_aux_20 >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then (fn th => REWRITE_TAC [th]) >>
  qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
    REWRITE_TAC [MATCH_MP fagt_4_15_c2_aux_17 (CONJ c x)])) >>
  rpt (qpat_x_assum `is_pullback (coslice_cat _ _) _ _ _` mp_tac) >>
  asm_rewrite_tac[] >> rpt (disch_then strip_assume_tac) >>
  RULE_ASSUM_TAC (REWRITE_RULE [fagt_A_19_aux_co_comp, PAIR_EQ]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  map_every (fn q => qpat_assum q
      (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
    [`a IN _`,`b IN _`,`c IN _`,`d IN _`,`m' IN _`,`f' IN _`,`g' IN _`,
     `n' IN _`] >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_22:
  !(C : ('o,'m) cat) X M A B Cc D m f g n.
    is_category C /\ X IN C.obj /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    is_pushout (coslice_cat C X) (A,B,Cc,D) (m,f) (n,g) /\
    is_van_kampen_square C (FST A) (FST B) (FST Cc) (FST D)
      (FST (SND m)) (FST (SND f)) (FST (SND g)) (FST (SND n)) ==>
    is_van_kampen_square (coslice_cat C X) A B Cc D m f g n
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        (strip_assume_tac o REWRITE_RULE [fagt_4_1_def]))))) >>
  PURE_REWRITE_TAC [fagt_4_1_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `m IN (coslice_cat C X).hom A B /\ f IN (coslice_cat C X).hom A Cc /\
   g IN (coslice_cat C X).hom B D /\ n IN (coslice_cat C X).hom Cc D` by
    (qpat_x_assum `is_pushout (coslice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  map_every (fn q => qpat_assum q
      (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
    [`m IN _`,`f IN _`,`g IN _`,`n IN _`,`b IN _`,`c IN _`,`d IN _`] >>
  qspecl_then [`C`,`X`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`,`A'`,`B'`,`Cc'`,
    `D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] mp_tac fagt_4_15_c2_aux_21 >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >>
                first_x_assum irule >> asm_rewrite_tac[])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (fn th => REWRITE_TAC [th])) >>
  first_x_assum (qspecl_then [`FST A'`,`FST B'`,`FST Cc'`,`FST D'`,
    `FST (SND a)`,`FST (SND b)`,`FST (SND c)`,`FST (SND d)`,`FST (SND m')`,
    `FST (SND f')`,`FST (SND g')`,`FST (SND n')`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_23:
  !(C : ('o,'m) cat) X M A B Cc D m f g n.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M /\
    is_pushout (coslice_cat C X) (A,B,Cc,D) (m,f) (n,g) /\
    is_pushout C (FST A,FST B,FST Cc,FST D)
      (FST (SND m),FST (SND f)) (FST (SND n),FST (SND g)) /\
    is_weak_vk_square C M (FST A) (FST B) (FST Cc) (FST D)
      (FST (SND m)) (FST (SND f)) (FST (SND g)) (FST (SND n)) ==>
    is_weak_vk_square (coslice_cat C X) {N | FST (SND N) IN M} A B Cc D m f g n
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def])))))) >>
  PURE_REWRITE_TAC [fagt_4_13_wvk_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (SIMP_CONV std_ss [GSPECIFICATION])) >>
  disch_then (fn th =>
    let val cs = CONJUNCTS th in
      map_every assume_tac (List.take (cs, 20)) >>
      assume_tac (REWRITE_RULE [GSYM CONJ_ASSOC]
        (LIST_CONJ (List.drop (cs, 20)))) end) >>
  `m IN (coslice_cat C X).hom A B /\ f IN (coslice_cat C X).hom A Cc /\
   g IN (coslice_cat C X).hom B D /\ n IN (coslice_cat C X).hom Cc D` by
    (qpat_x_assum `is_pushout (coslice_cat _ _) _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     asm_rewrite_tac[]) >>
  map_every (fn q => qpat_assum q
      (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
    [`m IN _`,`f IN _`,`g IN _`,`n IN _`,`b IN _`,`c IN _`,`d IN _`] >>
  `FST (SND m) IN M /\ FST (SND n) IN M /\
   (FST (SND f) IN M \/ FST (SND c) IN M) /\
   (FST (SND g) IN M \/ FST (SND d) IN M)` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (mp_tac o el 7 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
     metis_tac[]) >>
  qpat_assum `is_weak_adhesive_hlr_category C M`
    (assume_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
  qspecl_then [`C`,`X`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`,`A'`,`B'`,`Cc'`,
    `D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] mp_tac fagt_4_15_c2_aux_21 >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >>
                first_x_assum irule >> asm_rewrite_tac[])) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (fn th => REWRITE_TAC [th])) >>
  first_x_assum (qspecl_then [`FST A'`,`FST B'`,`FST Cc'`,`FST D'`,
    `FST (SND a)`,`FST (SND b)`,`FST (SND c)`,`FST (SND d)`,`FST (SND m')`,
    `FST (SND f')`,`FST (SND g')`,`FST (SND n')`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_24:
  !(C : ('o,'m) cat) X P Q N.
    is_category C /\ X IN C.obj /\ iso (coslice_cat C X) P Q N ==>
    iso C (FST P) (FST Q) (FST (SND N))
Proof
  rpt strip_tac >>
  `N IN (coslice_cat C X).hom P Q /\ P IN (coslice_cat C X).obj /\
   Q IN (coslice_cat C X).obj` by
    (qpat_assum `iso _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
     asm_rewrite_tac[]) >>
  qspecl_then [`C`,`X`,`P`,`Q`,`FST (SND N)`] mp_tac
    (CONJUNCT2 (CONJUNCT2 fagt_A_11_c2)) >>
  qpat_assum `N IN _` (fn th =>
    REWRITE_TAC [GSYM (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th))]) >>
  asm_rewrite_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_25:
  !(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj /\ is_weak_adhesive_hlr_category C M ==>
    is_weak_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M}
Proof
  rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [fagt_4_13_def] >>
  REWRITE_TAC [fagt_4_15_c2_aux_11, fagt_A_19_aux_co_comp, FST, SND] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`C`,`X`,`A`,`B`,`f`] mp_tac fagt_A_14_aux_7 >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (irule o CONJUNCT2) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 1 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then irule >>
      qpat_x_assum `f IN _`
        (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15) >>
      asm_rewrite_tac[])
  >- (rpt strip_tac >>
      `iso C (FST A') (FST A) (FST (SND i)) /\
       iso C (FST B) (FST B') (FST (SND j))` by
        metis_tac[fagt_4_15_c2_aux_24] >>
      `FST A' IN C.obj /\ FST B' IN C.obj` by metis_tac[fagt_A_9_def] >>
      qpat_x_assum `f IN _`
        (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST A'`,`FST B'`,
        `FST (SND f)`,`FST (SND i)`,`FST (SND j)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt strip_tac >>
      map_every (fn q => qpat_x_assum q
          (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
        [`f IN _`,`g IN _`] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 3 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt strip_tac >>
      map_every (fn q => qpat_x_assum q
          (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
        [`f IN _`,`g IN _`] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 4 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      map_every PairCases_on [`A`,`B`,`Cc`] >>
      map_every (fn q => qpat_x_assum q (fn th =>
          SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
          strip_assume_tac (REWRITE_RULE [FST, SND]
            (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th)))))
        [`m IN _`,`f IN _`] >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`A0`,`B0`,`Cc0`,
        `FST (SND m)`,`FST (SND f)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (qx_choosel_then [`D0`,`t`,`s`] assume_tac) >>
      qspecl_then [`C`,`X`,`A0`,`B0`,`Cc0`,`D0`,`FST (SND m)`,`FST (SND f)`,
        `s`,`t`,`A1`,`B1`,`Cc1`] mp_tac fagt_A_19_aux_coslice >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      first_assum (irule_at Any))
  >- (rpt gen_tac >> strip_tac >>
      map_every PairCases_on [`B`,`Cc`,`D`] >>
      map_every (fn q => qpat_x_assum q (fn th =>
          SUBST_ALL_TAC (CONJUNCT1 (MATCH_MP fagt_4_15_c2_aux_15 th)) >>
          strip_assume_tac (REWRITE_RULE [FST, SND]
            (CONJUNCT2 (MATCH_MP fagt_4_15_c2_aux_15 th)))))
        [`f IN _`,`g IN _`] >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`B0`,`Cc0`,`D0`,
        `FST (SND f)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >>
      disch_then (qx_choosel_then [`Pa`,`p`,`q`] assume_tac) >>
      qspecl_then [`C`,`X`,`Pa`,`B0`,`Cc0`,`D0`,`FST (SND f)`,`FST (SND g)`,
        `p`,`q`,`B1`,`Cc1`,`D1`] mp_tac fagt_A_23_aux_coslice >>
      (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
      first_assum (irule_at Any))
  >- (rpt gen_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
        REWRITE_TAC [MATCH_MP fagt_4_15_c2_aux_17 (CONJ c x)])) >>
      strip_tac >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 7 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,`FST D`,
        `FST (SND m)`,`FST (SND f)`,`FST (SND n)`,`FST (SND g)`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      `f IN (coslice_cat C X).hom Cc D /\ g IN (coslice_cat C X).hom B D` by
        (qpat_assum `is_pullback _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
         asm_rewrite_tac[]) >>
      map_every (fn q => qpat_assum q
          (strip_assume_tac o CONJUNCT2 o MATCH_MP fagt_4_15_c2_aux_15))
        [`f IN _`,`g IN _`] >>
      qspecl_then [`C`,`X`,`A`,`B`,`Cc`,`D`,`f`,`g`,`f'`,`g'`] mp_tac
        fagt_4_15_c2_aux_20 >>
      (impl_tac >- (asm_rewrite_tac[] >>
         qpat_assum `is_weak_adhesive_hlr_category C M`
           (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
         disch_then irule >> asm_rewrite_tac[])) >>
      disch_then (fn th => qpat_x_assum `is_pullback (coslice_cat _ _) _ _ _`
        (strip_assume_tac o REWRITE_RULE [th])) >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 8 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then (qspecl_then [`FST A`,`FST B`,`FST Cc`,`FST D`,
        `FST (SND f)`,`FST (SND g)`,`FST (SND f')`,`FST (SND g')`] mp_tac) >>
      (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
        qpat_assum `is_pushout (coslice_cat _ _) _ _ _` (strip_assume_tac o
          REWRITE_RULE [MATCH_MP fagt_4_15_c2_aux_17 (CONJ c x)]))) >>
      irule fagt_4_15_c2_aux_23 >> asm_rewrite_tac[] >>
      qpat_assum `is_weak_adhesive_hlr_category C M`
        (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
      disch_then irule >> asm_rewrite_tac[])
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_26:
  !(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj /\ is_adhesive_hlr_category C M /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) ==>
    is_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M}
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    (irule fagt_4_8_c1_aux_13 >> first_assum ACCEPT_TAC) >>
  `is_weak_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M}` by
    (irule fagt_4_15_c2_aux_25 >> asm_rewrite_tac[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  PURE_ONCE_REWRITE_TAC [fagt_4_9_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  REWRITE_TAC [fagt_4_15_c2_aux_11] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (fn c => qpat_assum `X IN C.obj` (fn x =>
    qpat_assum `is_pushout (coslice_cat _ _) _ _ _` (strip_assume_tac o
      REWRITE_RULE [MATCH_MP fagt_4_15_c2_aux_17 (CONJ c x)]))) >>
  irule fagt_4_15_c2_aux_22 >> asm_rewrite_tac[] >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_9_def]) >>
  disch_then irule >> asm_rewrite_tac[]
QED

(* Thm 4.15(2) p88 l39 | deps: Def 4.9, Def 4.13, Def 4.1, Def A.5, Def A.7, Fact A.14, Fact A.19, Fact A.23 | proof: book *)
Theorem fagt_4_15_c2:
  !(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj ==>
    (is_adhesive_hlr_category C M ==>
     is_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}) /\
    (is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}) /\
    (is_adhesive_hlr_category C M /\
     (!B Cc D f g.
        B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
        f IN C.hom Cc D /\ g IN C.hom B D ==>
        ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) ==>
     is_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M}) /\
    (is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M})
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac >> strip_tac
  (* 4, 5 *)
  >- (irule fagt_4_15_c2_aux_13 >> asm_rewrite_tac[])
  >- (irule fagt_4_15_c2_aux_12 >> asm_rewrite_tac[])
  >- (irule fagt_4_15_c2_aux_26 >> asm_rewrite_tac[])
  >> irule fagt_4_15_c2_aux_25 >> asm_rewrite_tac[]
QED
