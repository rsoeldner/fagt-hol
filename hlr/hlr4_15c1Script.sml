Theory hlr4_15c1

Ancestors hlr4_8c1 hlr4_13 hlr4_4 hlr4_1 catA_23 catA_19 catA_14 catA_1b catA_1 graph2_2 pred_set pair

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_1:
  (prod_cat C D).obj = C.obj CROSS D.obj /\
  (!A1 A2 B1 B2.
     (prod_cat C D).hom (A1,A2) (B1,B2) = C.hom A1 B1 CROSS D.hom A2 B2) /\
  (!A1 A2 B1 B2 C1 C2 g f.
     (prod_cat C D).comp (A1,A2) (B1,B2) (C1,C2) g f =
     (C.comp A1 B1 C1 (FST g) (FST f), D.comp A2 B2 C2 (SND g) (SND f))) /\
  (!A1 A2. (prod_cat C D).id (A1,A2) = (C.id A1, D.id A2))
Proof
  simp[fagt_A_4_def]
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_2:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
    is_category D /\
    is_pushout (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
      ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) ==>
    is_pushout C (A1,B1,C1,D1) (f1,g1) (f1',g1')
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum (strip_assume_tac o
    SIMP_RULE std_ss [fagt_A_17_def, fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ,
                      FORALL_PROD]) >>
  `D.id D2 IN D.hom D2 D2 /\ D.comp B2 D2 D2 (D.id D2) g2' = g2' /\
   D.comp C2 D2 D2 (D.id D2) f2' = f2'` by fs[fagt_2_10_def] >>
  PURE_REWRITE_TAC[fagt_A_17_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  first_x_assum (qspecl_then [`X`,`D2`,`h`,`g2'`,`k`,`f2'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `FST x` >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`(u, D.id D2)`, `(v, D.id D2)`] mp_tac) >>
  asm_simp_tac std_ss []
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_3:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
    is_category C /\
    is_pushout (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
      ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) ==>
    is_pushout D (A2,B2,C2,D2) (f2,g2) (f2',g2')
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum (strip_assume_tac o
    SIMP_RULE std_ss [fagt_A_17_def, fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ,
                      FORALL_PROD]) >>
  `C.id D1 IN C.hom D1 D1 /\ C.comp B1 D1 D1 (C.id D1) g1' = g1' /\
   C.comp C1 D1 D1 (C.id D1) f1' = f1'` by fs[fagt_2_10_def] >>
  PURE_REWRITE_TAC[fagt_A_17_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  first_x_assum (qspecl_then [`D1`,`X`,`g1'`,`h`,`f1'`,`k`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `SND x` >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`(C.id D1, u)`, `(C.id D1, v)`] mp_tac) >>
  asm_simp_tac std_ss []
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_4:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
    is_category D /\
    is_pullback (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
      ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) ==>
    is_pullback C (A1,B1,C1,D1) (f1,g1) (f1',g1')
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum (strip_assume_tac o
    SIMP_RULE std_ss [fagt_A_22_def, fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ,
                      FORALL_PROD]) >>
  `D.id A2 IN D.hom A2 A2 /\ D.comp A2 A2 B2 f2' (D.id A2) = f2' /\
   D.comp A2 A2 C2 g2' (D.id A2) = g2'` by fs[fagt_2_10_def] >>
  PURE_REWRITE_TAC[fagt_A_22_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  first_x_assum (qspecl_then [`X`,`A2`,`h`,`f2'`,`k`,`g2'`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `FST x` >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`(u, D.id A2)`, `(v, D.id A2)`] mp_tac) >>
  asm_simp_tac std_ss []
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_5:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
    is_category C /\
    is_pullback (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
      ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) ==>
    is_pullback D (A2,B2,C2,D2) (f2,g2) (f2',g2')
Proof
  rpt gen_tac >> strip_tac >>
  pop_assum (strip_assume_tac o
    SIMP_RULE std_ss [fagt_A_22_def, fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ,
                      FORALL_PROD]) >>
  `C.id A1 IN C.hom A1 A1 /\ C.comp A1 A1 B1 f1' (C.id A1) = f1' /\
   C.comp A1 A1 C1 g1' (C.id A1) = g1'` by fs[fagt_2_10_def] >>
  PURE_REWRITE_TAC[fagt_A_22_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  first_x_assum (qspecl_then [`A1`,`X`,`f1'`,`h`,`g1'`,`k`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `SND x` >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`(C.id A1, u)`, `(C.id A1, v)`] mp_tac) >>
  asm_simp_tac std_ss []
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_6:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat).
    is_category C /\ is_category D ==>
    !A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
      (is_pushout (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
         ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) <=>
       is_pushout C (A1,B1,C1,D1) (f1,g1) (f1',g1') /\
       is_pushout D (A2,B2,C2,D2) (f2,g2) (f2',g2'))
Proof
  rpt strip_tac >> eq_tac >> strip_tac
  >- (conj_tac
      >- (irule fagt_4_15_c1_aux_2 >> metis_tac[])
      >> irule fagt_4_15_c1_aux_3 >> metis_tac[])
  >> irule fagt_A_19_aux_prod >> asm_rewrite_tac[]
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_7:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat).
    is_category C /\ is_category D ==>
    !A1 A2 B1 B2 C1 C2 D1 D2 f1 f2 g1 g2 f1' f2' g1' g2'.
      (is_pullback (prod_cat C D) ((A1,A2),(B1,B2),(C1,C2),(D1,D2))
         ((f1,f2),(g1,g2)) ((f1',f2'),(g1',g2')) <=>
       is_pullback C (A1,B1,C1,D1) (f1,g1) (f1',g1') /\
       is_pullback D (A2,B2,C2,D2) (f2,g2) (f2',g2'))
Proof
  rpt strip_tac >> eq_tac >> strip_tac
  >- (conj_tac
      >- (irule fagt_4_15_c1_aux_4 >> metis_tac[])
      >> irule fagt_4_15_c1_aux_5 >> metis_tac[])
  >> irule fagt_A_23_aux_prod >> asm_rewrite_tac[]
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_8:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) A1 A2 B1 B2 f1 f2.
    iso (prod_cat C D) (A1,A2) (B1,B2) (f1,f2) <=>
    iso C A1 B1 f1 /\ iso D A2 B2 f2
Proof
  simp[fagt_A_9_def, fagt_4_15_c1_aux_1, IN_CROSS, EXISTS_PROD] >>
  metis_tac[]
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_9:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat)
    A1 A2 B1 B2 C1 C2 D1 D2 m1 m2 f1 f2 g1 g2 n1 n2.
    is_category C /\ is_category D /\
    is_van_kampen_square C A1 B1 C1 D1 m1 f1 g1 n1 /\
    is_van_kampen_square D A2 B2 C2 D2 m2 f2 g2 n2 ==>
    is_van_kampen_square (prod_cat C D)
      (A1,A2) (B1,B2) (C1,C2) (D1,D2) (m1,m2) (f1,f2) (g1,g2) (n1,n2)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`C`,`D`] mp_tac fagt_4_15_c1_aux_6 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  qspecl_then [`C`,`D`] mp_tac fagt_4_15_c1_aux_7 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn pb => disch_then (fn po =>
  rpt (qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_1_def])) >>
  PURE_REWRITE_TAC [fagt_4_1_def] >>
  conj_tac >- asm_rewrite_tac[po] >>
  rpt gen_tac >>
  map_every PairCases_on
    [`A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] >>
  disch_then (strip_assume_tac o
    SIMP_RULE std_ss [fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ, po, pb]) >>
  first_x_assum (qspecl_then
    [`A'1`,`B'1`,`Cc'1`,`D'1`,`a1`,`b1`,`c1`,`d1`,`m'1`,`f'1`,`g'1`,`n'1`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then
    [`A'0`,`B'0`,`Cc'0`,`D'0`,`a0`,`b0`,`c0`,`d0`,`m'0`,`f'0`,`g'0`,`n'0`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn t1 => disch_then (fn t2 => REWRITE_TAC [po, pb, t1, t2])) >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]))
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_10:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) M1 M2
    A1 A2 B1 B2 C1 C2 D1 D2 m1 m2 f1 f2 g1 g2 n1 n2.
    is_category C /\ is_category D /\
    is_weak_vk_square C M1 A1 B1 C1 D1 m1 f1 g1 n1 /\
    is_weak_vk_square D M2 A2 B2 C2 D2 m2 f2 g2 n2 ==>
    is_weak_vk_square (prod_cat C D) (M1 CROSS M2)
      (A1,A2) (B1,B2) (C1,C2) (D1,D2) (m1,m2) (f1,f2) (g1,g2) (n1,n2)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`C`,`D`] mp_tac fagt_4_15_c1_aux_6 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  qspecl_then [`C`,`D`] mp_tac fagt_4_15_c1_aux_7 >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn pb => disch_then (fn po =>
  rpt (qpat_x_assum `is_weak_vk_square _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def])) >>
  PURE_REWRITE_TAC [fagt_4_13_wvk_def] >>
  conj_tac >- asm_rewrite_tac[po] >>
  rpt gen_tac >>
  map_every PairCases_on
    [`A'`,`B'`,`Cc'`,`D'`,`a`,`b`,`c`,`d`,`m'`,`f'`,`g'`,`n'`] >>
  disch_then (strip_assume_tac o
    SIMP_RULE std_ss [fagt_4_15_c1_aux_1, IN_CROSS, PAIR_EQ, po, pb]) >>
  first_x_assum (qspecl_then
    [`A'1`,`B'1`,`Cc'1`,`D'1`,`a1`,`b1`,`c1`,`d1`,`m'1`,`f'1`,`g'1`,`n'1`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  first_x_assum (qspecl_then
    [`A'0`,`B'0`,`Cc'0`,`D'0`,`a0`,`b0`,`c0`,`d0`,`m'0`,`f'0`,`g'0`,`n'0`]
    mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (fn t1 => disch_then (fn t2 => REWRITE_TAC [po, pb, t1, t2])) >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]))
QED

(* aux for 4.15-c1 *)
Theorem fagt_4_15_c1_aux_11:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) M1 M2.
    is_category C /\ is_category D /\
    is_weak_adhesive_hlr_category C M1 /\
    is_weak_adhesive_hlr_category D M2 ==>
    is_weak_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2)
Proof
  rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [fagt_4_13_def] >> rpt conj_tac
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 1 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 3 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 4 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 5 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 6 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 7 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 8 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[])
  >- (rpt (qpat_x_assum `is_weak_adhesive_hlr_category _ _`
        (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def])) >>
      ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
      rpt strip_tac >> metis_tac[fagt_4_15_c1_aux_10])
QED

(* Thm 4.15(1) p88 l36 | deps: Def 4.9, Def 4.13, Def 4.1, Def A.4, Fact A.14, Fact A.19, Fact A.23 | proof: book *)
Theorem fagt_4_15_c1:
  !(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) M1 M2.
    is_category C /\ is_category D ==>
    (is_adhesive_hlr_category C M1 /\ is_adhesive_hlr_category D M2 ==>
     is_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2)) /\
    (is_weak_adhesive_hlr_category C M1 /\
     is_weak_adhesive_hlr_category D M2 ==>
     is_weak_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2))
Proof
  rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (strip_tac >> irule fagt_4_15_c1_aux_11 >> asm_rewrite_tac[]) >>
  strip_tac >>
  (* 1, 2 *)
  `is_weak_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2)` by
    (irule fagt_4_15_c1_aux_11 >> asm_rewrite_tac[] >>
     conj_tac >> irule fagt_4_8_c1_aux_13 >> first_assum ACCEPT_TAC) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  PURE_ONCE_REWRITE_TAC [fagt_4_9_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  (* 3 *)
  rpt (qpat_x_assum `is_adhesive_hlr_category _ _`
    (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [fagt_4_9_def])) >>
  ntac 2 strip_tac >>
      qpat_assum `is_category C` (fn c => qpat_assum `is_category D` (fn d =>
        simp_tac std_ss [FORALL_PROD, EXISTS_PROD, fagt_4_15_c1_aux_1,
          IN_CROSS, PAIR_EQ, fagt_4_15_c1_aux_8,
          MATCH_MP fagt_4_15_c1_aux_6 (CONJ c d),
          MATCH_MP fagt_4_15_c1_aux_7 (CONJ c d),
          MATCH_MP fagt_A_14_aux_4 (CONJ c d)])) >>
  rpt strip_tac >> metis_tac[fagt_4_15_c1_aux_9]
QED
