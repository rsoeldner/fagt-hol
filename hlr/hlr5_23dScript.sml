Theory hlr5_23d

Ancestors hlr5_23c hlr5_23b hlr5_23a hlr5_29 hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 hlr4_4 catA_1b catA_1 graph2_2 graph2_2b pred_set

(* aux for 5.23: two maps out of a pushout that agree on both legs are equal *)
Theorem fagt_5_23_aux_po_uniq:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X u v.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ X IN C.obj /\
    u IN C.hom D X /\ v IN C.hom D X /\
    C.comp B D X u g' = C.comp B D X v g' /\ C.comp Cc D X u f' = C.comp Cc D X v f' /\
    is_category C ==>
    u = v
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`X`,`C.comp B D X u g'`,`C.comp Cc D X u f'`] mp_tac) >>
  impl_tac
  >- (`C.comp B D X u g' IN C.hom B X /\ C.comp Cc D X u f' IN C.hom Cc X` by
        metis_tac[fagt_2_10_def] >>
      asm_rewrite_tac[] >>
      `C.comp A Cc X (C.comp Cc D X u f') g = C.comp A D X u (C.comp A Cc D f' g) /\
       C.comp A B X (C.comp B D X u g') f = C.comp A D X u (C.comp A B D g' f)` by
        (conj_tac >> irule fagt_5_23_aux_assoc >> asm_rewrite_tac[]) >>
      metis_tac[]) >>
  simp_tac std_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 5.23: two maps into a pullback that agree on both projections are equal *)
Theorem fagt_5_23_aux_pb_uniq:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X u v.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') /\ X IN C.obj /\
    u IN C.hom X A /\ v IN C.hom X A /\
    C.comp X A B f' u = C.comp X A B f' v /\ C.comp X A Cc g' u = C.comp X A Cc g' v /\
    is_category C ==>
    u = v
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
  first_x_assum (qspecl_then [`X`,`C.comp X A B f' u`,`C.comp X A Cc g' u`] mp_tac) >>
  impl_tac
  >- (`C.comp X A B f' u IN C.hom X B /\ C.comp X A Cc g' u IN C.hom X Cc` by
        metis_tac[fagt_2_10_def] >>
      asm_rewrite_tac[] >>
      `C.comp X Cc D f (C.comp X A Cc g' u) = C.comp X A D (C.comp A Cc D f g') u /\
       C.comp X B D g (C.comp X A B f' u) = C.comp X A D (C.comp A B D g f') u` by
        (conj_tac >> CONV_TAC SYM_CONV >> irule fagt_5_23_aux_assoc >> asm_rewrite_tac[]) >>
      metis_tac[]) >>
  simp_tac std_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 5.23: part 3, two direct transformations related to one sequence are isomorphic *)
Theorem fagt_5_23_aux_11:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r
    G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2 D m k n f g D' m' k' n' f' g'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ epi_pairs C E' /\
    is_concurrency_corr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
      D (m,k,n,f,g) /\
    is_concurrency_corr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
      D' (m',k',n',f',g') ==>
    direct_trans_iso C K0 (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_23_aux_corr_def]) >>
  qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D' _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_23_aux_corr_def]) >>
  `(e1,e2) IN E' /\ E IN C.obj /\ e1 IN C.hom R1 E /\ e2 IN C.hom L2 E /\
   R1 IN C.obj /\ L2 IN C.obj /\ L1 IN C.obj /\ R2 IN C.obj /\ K0 IN C.obj /\
   L IN C.obj /\ R IN C.obj /\ K1 IN C.obj /\ K2 IN C.obj /\
   C1 IN C.obj /\ C2 IN C.obj /\ ef1 IN C.hom C1 E /\ ef2 IN C.hom C2 E /\
   is_pushout C (K1,L1,C1,L) (l1,s1) (lC,q1) /\ is_pushout C (K2,R2,C2,R) (r2,s2) (rC,q2)` by
    fs[fagt_5_23_aux_constr_def, fagt_5_20_def, fagt_5_1_def] >>
  `jointly_epi C R1 L2 E e1 e2` by
    (fs[fagt_5_23_aux_epi_pairs_def] >> first_x_assum irule >> asm_rewrite_tac[]) >>
  `G IN C.obj /\ D1 IN C.obj /\ H1 IN C.obj /\ D2 IN C.obj /\ G' IN C.obj /\
   D IN C.obj /\ D' IN C.obj /\
   f1 IN C.hom D1 G /\ g1 IN C.hom D1 H1 /\ f2 IN C.hom D2 H1 /\ g2 IN C.hom D2 G' /\
   m IN C.hom L G /\ k IN C.hom K0 D /\ n IN C.hom R G' /\
   m' IN C.hom L G /\ k' IN C.hom K0 D' /\ n' IN C.hom R G'` by fs[fagt_5_2_def] >>
  `h' = h` by
    (qpat_x_assum `jointly_epi _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_16_def]) >>
     first_x_assum irule >> qexists_tac `H1` >> asm_rewrite_tac[]) >>
  qpat_x_assum `h' = h` SUBST_ALL_TAC >>
  `g1 IN M /\ f2 IN M` by metis_tac[fagt_5_23_aux_dt_M] >>
  `mono C D1 H1 g1 /\ mono C D2 H1 f2` by
    (qpat_assum `is_weak_adhesive_hlr_category C M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >> metis_tac[]) >>
  `C.comp C1 D1 H1 g1 c1 = C.comp C1 E H1 h ef1 /\ C.comp C1 D1 H1 g1 c1' = C.comp C1 E H1 h ef1 /\
   C.comp C2 D2 H1 f2 c2 = C.comp C2 E H1 h ef2 /\ C.comp C2 D2 H1 f2 c2' = C.comp C2 E H1 h ef2` by
    fs[fagt_2_16_def] >>
  `c1' = c1 /\ c2' = c2` by
    (qpat_x_assum `mono C D1 H1 g1` (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
     qpat_x_assum `mono C D2 H1 f2` (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
     conj_tac
     >- (qpat_x_assum `!A f g. _ ==> f = g` kall_tac >> first_x_assum irule >>
         qexists_tac `C1` >> asm_rewrite_tac[])
     >> first_x_assum irule >> qexists_tac `C2` >> asm_rewrite_tac[]) >>
  qpat_x_assum `c1' = c1` SUBST_ALL_TAC >> qpat_x_assum `c2' = c2` SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [fagt_5_23_aux_trans_iso_def] >>
  conj_tac
  >- (irule fagt_5_23_aux_po_uniq >>
      qexistsl_tac [`K1`,`L1`,`C`,`C1`,`L`,`G`,`l1`,`lC`,`s1`,`q1`] >> asm_rewrite_tac[]) >>
  conj_tac
  >- (irule fagt_5_23_aux_po_uniq >>
      qexistsl_tac [`K2`,`R2`,`C`,`C2`,`R`,`G'`,`r2`,`rC`,`s2`,`q2`] >> asm_rewrite_tac[]) >>
  `?i. iso C D D' i /\ C.comp D D' D1 d1' i = d1 /\ C.comp D D' D2 d2' i = d2` by
    (irule (CONJUNCT1 fagt_2_27) >> asm_rewrite_tac[] >> metis_tac[]) >>
  `i IN C.hom D D'` by fs[fagt_A_9_def] >>
  qexists_tac `i` >> asm_rewrite_tac[] >>
  `C.comp K0 D D1 (C.comp D D' D1 d1' i) k = C.comp K0 D' D1 d1' (C.comp K0 D D' i k) /\
   C.comp K0 D D2 (C.comp D D' D2 d2' i) k = C.comp K0 D' D2 d2' (C.comp K0 D D' i k) /\
   C.comp D D' G (C.comp D' D1 G f1 d1') i = C.comp D D1 G f1 (C.comp D D' D1 d1' i) /\
   C.comp D D' G' (C.comp D' D2 G' g2 d2') i = C.comp D D2 G' g2 (C.comp D D' D2 d2' i)` by
    (rpt conj_tac >> irule fagt_5_23_aux_assoc >> asm_rewrite_tac[]) >>
  rpt conj_tac
  >- (irule fagt_5_23_aux_pb_uniq >>
      qexistsl_tac [`D'`,`D1`,`C`,`D2`,`H1`,`K0`,`f2`,`d1'`,`g1`,`d2'`] >>
      asm_rewrite_tac[] >> rfs[] >> metis_tac[fagt_2_10_def])
  >- (rfs[])
  >> rfs[]
QED
