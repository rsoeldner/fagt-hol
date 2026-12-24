Theory hlr4_24

Ancestors hlr4_24e hlr4_24d hlr4_24c hlr4_24b hlr4_24a hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 hlr4_26c1 hlr4_1 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

(* aux for 4.24: the weak VK property in the tagged category Spec *)
Theorem fagt_4_24_aux_48:
  !(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set)
     B Cc D m f n g.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pushout Spec (A,B,Cc,D) (m,f) (n,g) /\ strict_spec_mor A B m ==>
    is_weak_vk_square (tag_cat Spec) spec_strictM A B Cc D
      (A,(m,B)) (A,(f,Cc)) (B,(g,D)) (Cc,(n,D))
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_4_13_wvk_def, fagt_11_11_aux_6] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> simp_tac bool_ss [fagt_11_11_aux_1] >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  rpt (qpat_x_assum `_ = _` mp_tac) >>
  rpt (qpat_x_assum `is_pullback (tag_cat Spec) _ _ _` mp_tac) >>
  simp_tac (srw_ss()) [fagt_11_11_aux_1, fagt_11_11_aux_6, fagt_11_11_aux_7,
                       fagt_4_24_aux_41] >>
  rpt strip_tac >>
  irule fagt_4_24_aux_46 >> asm_rewrite_tac[] >>
  rename1 `is_pullback Spec (A',B',A,B) (m,b0) (m0,a0)` >>
  qexistsl_tac [`A`,`a0`,`f`,`m`] >> asm_rewrite_tac[] >> fs[fagt_4_24_aux_41]
QED

(* aux for 4.24: Spec with the strict morphisms is weak adhesive HLR *)
Theorem fagt_4_24_aux_47:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  is_weak_adhesive_hlr_category
    (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                      ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
    spec_strictM
Proof
  strip_tac >>
  assume_tac (UNDISCH_ALL fagt_4_24_aux_45) >>
  `is_category (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))` by
    simp[fagt_11_11_aux_3, fagt_4_24_aux_2] >>
  rewrite_tac[fagt_4_13_def] >> rpt conj_tac
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_11_11_aux_4, fagt_4_24_aux_41] >>
      metis_tac[fagt_4_24_aux_42])
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_11_11_aux_5, fagt_4_24_aux_41,
           fagt_4_24_aux_1] >>
      rpt strip_tac >> imp_res_tac (cj 2 fagt_4_24_aux_43) >>
      metis_tac[cj 1 fagt_4_24_aux_43])
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_4_24_aux_41, fagt_4_24_aux_1] >>
      metis_tac[cj 1 fagt_4_24_aux_43])
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_4_24_aux_41, fagt_4_24_aux_1] >>
      metis_tac[cj 1 fagt_4_24_aux_43])
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_4_24_aux_1] >> rpt gen_tac >>
      disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
      rename1 `is_spec_mor A B m0` >> rename1 `is_spec_mor A Cc f0` >>
      `?D n g. is_pushout Spec (A,B,Cc,D) (m0,f0) (n,g)` by
        (irule (cj 1 (UNDISCH_ALL fagt_4_24_aux_44)) >> asm_rewrite_tac[]) >>
      qexistsl_tac [`D`,`(Cc,(n,D))`,`(B,(g,D))`] >> asm_rewrite_tac[fagt_11_11_aux_6])
  >- (simp[fagt_11_11_aux_1, PULL_EXISTS, fagt_4_24_aux_1] >> rpt gen_tac >>
      disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
      rename1 `is_spec_mor Cc D f0` >> rename1 `is_spec_mor B D g0` >>
      `?A p q. is_pullback Spec (A,B,Cc,D) (f0,g0) (p,q)` by
        (irule (cj 2 (UNDISCH_ALL fagt_4_24_aux_44)) >> asm_rewrite_tac[]) >>
      qexistsl_tac [`A`,`(A,(p,B))`,`(A,(q,Cc))`] >> asm_rewrite_tac[fagt_11_11_aux_7])
  >- (rpt gen_tac >> disch_then (strip_assume_tac o CONJUNCT1) >>
      drule fagt_11_11_aux_10 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      `is_spec A /\ is_spec B /\ is_spec Cc /\ is_spec D` by
        (qpat_x_assum `is_pushout Spec _ _ _` mp_tac >>
         simp[fagt_2_16_def, fagt_4_24_aux_1]) >>
      `is_pushout Spec (A,Cc,B,D) (f0,m0) (g0,n0)` by
        metis_tac[fagt_4_26_c1, fagt_4_24_aux_2] >>
      asm_rewrite_tac[fagt_4_24_aux_41] >> metis_tac[])
  >- (rpt gen_tac >> disch_then (strip_assume_tac o CONJUNCT1) >>
      drule fagt_11_11_aux_11 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      `is_spec A /\ is_spec B /\ is_spec Cc /\ is_spec D` by
        (qpat_x_assum `is_pullback Spec _ _ _` mp_tac >>
         simp[fagt_2_22_def, fagt_4_24_aux_1]) >>
      `is_pullback Spec (A,Cc,B,D) (g0,f0) (g1,f1)` by
        metis_tac[fagt_4_26_c1, fagt_4_24_aux_2] >>
      asm_rewrite_tac[fagt_4_24_aux_41] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  drule fagt_11_11_aux_10 >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  irule fagt_4_24_aux_48 >> fs[fagt_4_24_aux_41]
QED

(* Fact 4.24 p94 l43 | deps: Def 4.24-u1, Fact 4.19, Def 4.13, Thm 4.26 | proof: book *)
Theorem fagt_4_24:
  (INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
   is_weak_adhesive_hlr_category
     (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
     spec_strictM) /\
  ~is_weak_adhesive_hlr_category
     (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
     spec_injM
Proof
  rewrite_tac[fagt_4_24_aux_6] >> ACCEPT_TAC fagt_4_24_aux_47
QED
