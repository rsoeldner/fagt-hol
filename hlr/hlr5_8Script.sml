Theory hlr5_8

Ancestors hlr5_1 hlr5_2 hlr5_6 hlr4_26 hlr4_26c23 hlr4_13 catA_1b catA_1

(* aux for 5.8 *)
Theorem fagt_5_8_aux_1:
  !(C : ('o,'m) cat) D D' H H' i K0 R k k' r g n g' n'.
    is_category C /\
    iso C D D' i /\
    C.comp K0 D D' i k = k' /\
    is_pushout C (K0,R,D,H) (r,k) (g,n) /\
    is_pushout C (K0,R,D',H') (r,k') (g',n') ==>
    ?j. iso C H H' j /\
        C.comp D H H' j g = C.comp D D' H' g' i /\
        C.comp R H H' j n = n'
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `?i_inv. i_inv IN C.hom D' D /\
           C.comp D' D D' i i_inv = C.id D' /\
           C.comp D D' D i_inv i = C.id D`
    by metis_tac[fagt_A_9_def] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (K0,R,D,H) (r,k) (g,n)`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  qpat_x_assum `is_pushout C (K0,R,D',H') (r,k') (g',n')`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  `i IN C.hom D D'` by metis_tac[fagt_A_9_def] >>
  `?j. j IN C.hom H H' /\
       C.comp R H H' j n = n' /\
       C.comp D H H' j g = C.comp D D' H' g' i`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom R X /\
                    kk IN C.hom D X /\ C.comp K0 D X kk k = C.comp K0 R X hh r ==> _`
        (qspecl_then [`H'`, `n'`, `C.comp D D' H' g' i`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `?l. l IN C.hom H' H /\
       C.comp R H' H l n' = n /\
       C.comp D' H' H l g' = C.comp D' D H g i_inv`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom R X /\
                    kk IN C.hom D' X /\ C.comp K0 D' X kk k' = C.comp K0 R X hh r ==> _`
        (qspecl_then [`H`, `n`, `C.comp D' D H g i_inv`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `C.comp H' H H' j l = C.id H'`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom R X /\
                    kk IN C.hom D' X /\ C.comp K0 D' X kk k' = C.comp K0 R X hh r ==> _`
        (qspecl_then [`H'`, `n'`, `g'`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >>
      `C.comp H' H H' j l IN C.hom H' H' /\
       C.comp R H' H' (C.comp H' H H' j l) n' = n' /\
       C.comp D' H' H' (C.comp H' H H' j l) g' = g'`
        by metis_tac[] >>
      `C.id H' IN C.hom H' H' /\
       C.comp R H' H' (C.id H') n' = n' /\
       C.comp D' H' H' (C.id H') g' = g'`
        by metis_tac[] >>
      qpat_x_assum `?!x. x IN C.hom H' H' /\ C.comp R H' H' x n' = n' /\
                     C.comp D' H' H' x g' = g'`
        (fn th =>
          assume_tac (REWRITE_RULE [EXISTS_UNIQUE_THM] th) >>
          pop_assum strip_assume_tac) >>
      metis_tac[]) >>
  `C.comp H H' H l j = C.id H`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom R X /\
                    kk IN C.hom D X /\ C.comp K0 D X kk k = C.comp K0 R X hh r ==> _`
        (qspecl_then [`H`, `n`, `g`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >>
      `C.comp H H' H l j IN C.hom H H /\
       C.comp R H H (C.comp H H' H l j) n = n /\
       C.comp D H H (C.comp H H' H l j) g = g`
        by metis_tac[] >>
      `C.id H IN C.hom H H /\
       C.comp R H H (C.id H) n = n /\
       C.comp D H H (C.id H) g = g`
        by metis_tac[] >>
      qpat_x_assum `?!x. x IN C.hom H H /\ C.comp R H H x n = n /\
                     C.comp D H H x g = g`
        (fn th =>
          assume_tac (REWRITE_RULE [EXISTS_UNIQUE_THM] th) >>
          pop_assum strip_assume_tac) >>
      metis_tac[]) >>
  qexists_tac `j` >>
  rw[fagt_A_9_def] >>
  metis_tac[]
QED

(* Fact 5.8 p105 l12 | deps: Def 5.1, Def 5.2, Def 5.6, Thm 4.26, Rem A.18, Def A.20, Def A.17, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_5_8:
  !(C : ('o,'m) cat) M L K0 R l r G m.
    is_category C /\
    is_weak_adhesive_hlr_category C M /\
    is_applicable C M (L,K0,R,l,r) G m ==>
    ?D k f H g n.
      is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g) /\
      (!D' k' f' H' g' n'.
         is_direct_trans C M (L,K0,R,l,r) (G,D',H') (m,k',n',f',g') ==>
         ?i j. iso C D D' i /\ iso C H H' j /\
               C.comp K0 D D' i k = k' /\
               C.comp D D' G f' i = f /\
               C.comp D H H' j g = C.comp D D' H' g' i /\
               C.comp R H H' j n = n')
Proof
  rpt strip_tac >>
  `?D k f. D IN C.obj /\ k IN C.hom K0 D /\ f IN C.hom D G /\
           is_pushout C (K0,L,D,G) (l,k) (f,m)`
    by metis_tac[fagt_5_6_def] >>
  pop_assum strip_assume_tac >>
  `is_production C M L K0 R l r` by metis_tac[fagt_5_6_def] >>
  `r IN M` by metis_tac[fagt_5_1_def] >>
  `?H g n. is_pushout C (K0,R,D,H) (r,k) (g,n)`
    by metis_tac[fagt_4_13_def, fagt_5_1_def, fagt_A_17_def] >>
  pop_assum strip_assume_tac >>
  `is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g)`
    by metis_tac[fagt_5_2_def, fagt_5_6_def, fagt_A_17_def] >>
  qexistsl_tac [`D`,`k`,`f`,`H`,`g`,`n`] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `l IN M /\ l IN C.hom K0 L /\ r IN C.hom K0 R`
    by metis_tac[fagt_5_1_def] >>
  `K0 IN C.obj /\ L IN C.obj /\ R IN C.obj /\ G IN C.obj /\
   D' IN C.obj /\ H' IN C.obj /\
   m IN C.hom L G /\ k' IN C.hom K0 D' /\ n' IN C.hom R H' /\
   f' IN C.hom D' G /\ g' IN C.hom D' H' /\
   is_pushout C (K0,L,D',G) (l,k') (f',m) /\
   is_pushout C (K0,R,D',H') (r,k') (g',n')`
    by metis_tac[fagt_5_2_def, fagt_5_1_def] >>
  `?i. iso C D D' i /\ C.comp K0 D D' i k = k' /\
       C.comp D D' G f' i = f`
    by (
      qspecl_then [`C`,`M`,`K0`,`L`,`D`,`D'`,`G`,`l`,`k`,`m`,`f`,`k'`,`f'`]
        mp_tac fagt_4_26_c23 >>
      impl_tac >- (rpt conj_tac >> metis_tac[fagt_5_2_def, fagt_5_1_def, fagt_A_17_def]) >>
      strip_tac >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `?j. iso C H H' j /\
       C.comp D H H' j g = C.comp D D' H' g' i /\
       C.comp R H H' j n = n'`
    by metis_tac[fagt_5_8_aux_1, fagt_5_2_def] >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`i`,`j`] >>
  metis_tac[]
QED
