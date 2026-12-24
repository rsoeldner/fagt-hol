Theory graph3_34c

Ancestors graph3_34 graph3_20 agraph11_11 hlr6_28 hlr6_26 hlr6_24 hlr6_20 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 catA_1 relation pred_set

(* aux for 3.34: productions as productions of the tagged category *)
Definition ptag_def:
  ptag P0 = {(L,Kc,R,(Kc,(l,L)),(Kc,(r,R))) | (L,Kc,R,l,r) IN P0}
End

(* aux for 3.34: transformations by double pushouts over P0, closed under isomorphism *)
Definition mstar_def:
  mstar C P0 =
    RTC (\G1 H1. (?L Kc R l r m D k f n g. (L,Kc,R,l,r) IN P0 /\
                    mono_dpo C (L,Kc,R,l,r) (G1,D,H1) (m,k,n,f,g)) \/
                 ?i. iso C G1 H1 i)
End

(* aux for 3.34: a transformation of the tagged category is one of the plain category *)
Theorem fagt_3_34_aux_12:
  !C0 M0 P G H.
    is_transformation_P C0 M0 P G H ==>
    !C P0. C0 = tag_cat C /\ M0 = tag_mono C /\ P = ptag P0 ==> mstar C P0 G H
Proof
  ho_match_mp_tac is_transformation_P_ind >> rpt strip_tac >> gvs[]
  >- (rewrite_tac[mstar_def] >> irule RTC_SINGLE >> simp_tac (srw_ss()) [] >>
      disj2_tac >>
      fs[fagt_5_2_iso_def, fagt_11_11_aux_1, fagt_A_9_def] >> gvs[] >>
      metis_tac[])
  >- (fs[ptag_def] >> gvs[] >>
      PairCases_on `d` >> drule fagt_3_20_aux_4 >> strip_tac >> gvs[] >>
      fs[fagt_3_20_aux_3] >>
      rewrite_tac[mstar_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
      qexists_tac `G'` >> conj_tac
      >- (simp_tac (srw_ss()) [] >> disj1_tac >> metis_tac[])
      >- (rewrite_tac[GSYM mstar_def] >> first_x_assum irule >> simp[ptag_def]))
QED

(* aux for 3.34: Thm 6.28 read in the plain category, for double pushouts over monomorphisms *)
Theorem fagt_3_34_aux_13:
  !(C : ('o,'m) cat) P0 E'.
    is_category C /\ is_adhesive_category C /\
    has_pair_factorization (tag_cat C) E' (tag_mono C) /\
    (!A A' f. mono C A A' f ==>
       ?B0 C0 b0 u0 c0.
         is_initial_pushout (tag_cat C) (tag_mono C) A A' (A,(f,A')) B0 C0 b0 u0 c0) /\
    (!L K R l r. (L,K,R,l,r) IN P0 ==> mono C K L l /\ mono C K R r) /\
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
       (L1,K1,R1,l1,r1) IN P0 /\ (L2,K2,R2,l2,r2) IN P0 /\
       mono_dpo C (L1,K1,R1,l1,r1) (K,D1,P1) (o1,k1,n1,f1,g1) /\
       mono_dpo C (L2,K2,R2,l2,r2) (K,D2,P2) (o2,k2,n2,f2,g2) /\
       ~(?i j. i IN C.hom L1 D2 /\ j IN C.hom L2 D1 /\
               C.comp L1 D2 K f2 i = o1 /\ C.comp L2 D1 K f1 j = o2) /\
       ((L1,(o1,K)),(L2,(o2,K))) IN E' ==>
       is_strictly_confluent_pair (tag_cat C) (tag_mono C) (ptag P0) E' (tag_mono C)
         (L1,K1,R1,(K1,(l1,L1)),(K1,(r1,R1))) (L2,K2,R2,(K2,(l2,L2)),(K2,(r2,R2)))
         (K,D1,P1) ((L1,(o1,K)),(K1,(k1,D1)),(R1,(n1,P1)),(D1,(f1,K)),(D1,(g1,P1)))
         (D2,P2) ((L2,(o2,K)),(K2,(k2,D2)),(R2,(n2,P2)),(D2,(f2,K)),(D2,(g2,P2)))) ==>
    !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 m1 k1 n1 f1 g1 D2 H2 m2 k2 n2 f2 g2.
      (L1,K1,R1,l1,r1) IN P0 /\ (L2,K2,R2,l2,r2) IN P0 /\
      mono_dpo C (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
      mono_dpo C (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) ==>
      ?X. mstar C P0 H1 X /\ mstar C P0 H2 X
Proof
  rpt gen_tac >> strip_tac >>
  `is_locally_confluent (tag_cat C) (tag_mono C) (ptag P0)` by
    (qspecl_then [`C`,`ptag P0`,`E'`] mp_tac fagt_3_34_aux_10 >>
     disch_then irule >> asm_rewrite_tac[] >> conj_tac
     >- (rpt gen_tac >> simp_tac (srw_ss()) [ptag_def] >> strip_tac >>
         asm_rewrite_tac[] >>
         qpat_x_assum `!L K R l r. (L,K,R,l,r) IN P0 ==> _` drule >>
         rpt (pop_assum kall_tac) >>
         disch_then (fn th => strip_assume_tac th >>
                              strip_assume_tac (REWRITE_RULE [fagt_A_12_def] th)) >>
         simp_tac (srw_ss()) [fagt_5_1_def, fagt_11_11_aux_1, tag_mono_def] >>
         asm_rewrite_tac[])
     >- (rpt gen_tac >> strip_tac >>
         qpat_x_assum `is_critical_pair _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
         rewrite_tac[fagt_6_20_def, fagt_5_10_u1_par_def] >> strip_tac >>
         qpat_x_assum `p1 IN ptag P0` mp_tac >>
         qpat_x_assum `p2 IN ptag P0` mp_tac >>
         simp_tac (srw_ss()) [ptag_def] >> rpt strip_tac >> gvs[] >>
         imp_res_tac fagt_3_20_aux_4 >> gvs[] >>
         qpat_x_assum `!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 K. _`
           (qspecl_then [`L'`,`Kc'`,`R'`,`l'`,`r'`,`L`,`Kc`,`R`,`l`,`r`,`K'`,`D1`,`P1`,
              `m0'`,`k0'`,`n0'`,`f0'`,`g0'`,`D2`,`P2`,`m0`,`k0`,`n0`,`f0`,`g0`] mp_tac) >>
         impl_tac
         >- (asm_rewrite_tac[] >>
             qpat_x_assum `~is_parallel_independent _ _ _ _ _ _ _ _` mp_tac >>
             qpat_x_assum `is_direct_trans _ _ _ (K',D1,P1) _` mp_tac >>
             qpat_x_assum `is_direct_trans _ _ _ (K',D2,P2) _` mp_tac >>
             rpt (pop_assum kall_tac) >>
             rewrite_tac[fagt_5_9_par_def, fagt_3_20_aux_3] >>
             ntac 3 strip_tac >> asm_rewrite_tac[] >>
             CCONTR_TAC >> qpat_x_assum `~(_ /\ _ /\ _)` mp_tac >>
             asm_rewrite_tac[] >> fs[] >>
             qexistsl_tac [`(L',(i,D2))`,`(L,(j,D1))`] >>
             simp[fagt_11_11_aux_1]) >>
         rewrite_tac[ptag_def] >> disch_then ACCEPT_TAC)) >>
  rpt strip_tac >>
  qpat_x_assum `is_locally_confluent _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_6_24_local_def]) >>
  first_x_assum (qspecl_then [`G`,`H1`,`H2`,
     `(L1,K1,R1,(K1,(l1,L1)),(K1,(r1,R1)))`,`(L2,K2,R2,(K2,(l2,L2)),(K2,(r2,R2)))`,
     `D1`,`D2`,
     `((L1,(m1,G)),(K1,(k1,D1)),(R1,(n1,H1)),(D1,(f1,G)),(D1,(g1,H1)))`,
     `((L2,(m2,G)),(K2,(k2,D2)),(R2,(n2,H2)),(D2,(f2,G)),(D2,(g2,H2)))`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[fagt_3_20_aux_3] >> simp_tac (srw_ss()) [ptag_def] >>
      asm_rewrite_tac[]) >>
  strip_tac >> qexists_tac `X` >> metis_tac[fagt_3_34_aux_12]
QED
