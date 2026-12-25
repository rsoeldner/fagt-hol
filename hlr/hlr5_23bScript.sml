Theory hlr5_23b

Ancestors hlr5_23a hlr5_29 hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 hlr4_4 catA_1b catA_1 graph2_2 graph2_2b pred_set

(* aux for 5.23: associativity with the hom-set facts as separate premises *)
Theorem fagt_5_23_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\ f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj ==>
    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rw[fagt_2_10_def]
QED

(* aux for 5.23: a pushout stays one after precomposing an iso at the span corner *)
Theorem fagt_5_23_aux_po_iso:
  !(C : ('o,'m) cat) A A' B Cc D f g f' g' i.
    is_category C /\ is_pushout C (A',B,Cc,D) (f,g) (f',g') /\ iso C A A' i ==>
    is_pushout C (A,B,Cc,D) (C.comp A A' B f i, C.comp A A' Cc g i) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  `?j. A IN C.obj /\ A' IN C.obj /\ i IN C.hom A A' /\ j IN C.hom A' A /\
       C.comp A' A A' i j = C.id A' /\ C.comp A A' A j i = C.id A` by
    (fs[fagt_A_9_def] >> metis_tac[]) >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `!X u v. X IN C.obj /\ u IN C.hom A' X /\ v IN C.hom A' X /\
           C.comp A A' X u i = C.comp A A' X v i ==> u = v` by
    (rpt strip_tac >>
     `C.comp A' A X (C.comp A A' X u i) j = C.comp A' A' X u (C.comp A' A A' i j) /\
      C.comp A' A X (C.comp A A' X v i) j = C.comp A' A' X v (C.comp A' A A' i j)` by
       metis_tac[] >>
     metis_tac[]) >>
  `C.comp A Cc D f' (C.comp A A' Cc g i) = C.comp A A' D (C.comp A' Cc D f' g) i /\
   C.comp A B D g' (C.comp A A' B f i) = C.comp A A' D (C.comp A' B D g' f) i` by
    metis_tac[] >>
  PURE_REWRITE_TAC [fagt_2_16_def] >> asm_rewrite_tac[] >>
  `C.comp A A' B f i IN C.hom A B /\ C.comp A A' Cc g i IN C.hom A Cc` by metis_tac[] >>
  asm_rewrite_tac[] >>
  rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
  first_x_assum irule >> qexists_tac `X` >>
  `C.comp A' Cc X k g IN C.hom A' X /\ C.comp A' B X h f IN C.hom A' X` by metis_tac[] >>
  asm_rewrite_tac[] >>
  `C.comp A A' X (C.comp A' Cc X k g) i = C.comp A Cc X k (C.comp A A' Cc g i) /\
   C.comp A A' X (C.comp A' B X h f) i = C.comp A B X h (C.comp A A' B f i)` by metis_tac[] >>
  asm_rewrite_tac[]
QED

(* aux for 5.23: pushout (8) moves from the sequence's own pushout (1) to the fixed one *)
Theorem fagt_5_23_aux_7:
  !(C : ('o,'m) cat) M K1 R1 C1 C1' E D1 H1 r1 s1 s1' ef1 ef1' e1 c1' g1 h k1.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ r1 IN M /\
    is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1) /\
    is_pushout C (K1,R1,C1',E) (r1,s1') (ef1',e1) /\
    c1' IN C.hom C1' D1 /\ C.comp K1 C1' D1 c1' s1' = k1 /\
    is_pushout C (C1',E,D1,H1) (ef1',c1') (g1,h) ==>
    ?c1. c1 IN C.hom C1 D1 /\ C.comp K1 C1 D1 c1 s1 = k1 /\
         is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h)
Proof
  rpt gen_tac >> strip_tac >>
  `K1 IN C.obj /\ R1 IN C.obj /\ C1 IN C.obj /\ C1' IN C.obj /\ E IN C.obj /\ D1 IN C.obj /\
   r1 IN C.hom K1 R1 /\ s1 IN C.hom K1 C1 /\ s1' IN C.hom K1 C1' /\ ef1 IN C.hom C1 E /\
   ef1' IN C.hom C1' E /\ e1 IN C.hom R1 E` by fs[fagt_2_16_def] >>
  qspecl_then [`C`,`M`,`K1`,`R1`,`C1`,`C1'`,`E`,`r1`,`s1`,`e1`,`ef1`,`s1'`,`ef1'`]
    mp_tac (el 4 (CONJUNCTS fagt_4_26)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `i IN C.hom C1 C1'` by fs[fagt_A_9_def] >>
  qexists_tac `C.comp C1 C1' D1 c1' i` >> rpt conj_tac
  >- metis_tac[fagt_2_10_def]
  >- (`C.comp K1 C1 D1 (C.comp C1 C1' D1 c1' i) s1 =
       C.comp K1 C1' D1 c1' (C.comp K1 C1 C1' i s1)` by metis_tac[fagt_2_10_def] >>
      metis_tac[])
  >> drule_all fagt_5_23_aux_po_iso >> asm_rewrite_tac[]
QED

(* aux for 5.23: an E-related sequence has its h, c1, c2 over the fixed pushouts (1), (2) *)
Theorem fagt_5_23_aux_8:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r
    G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r) /\
    is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    ?c1 c2 h.
      h IN C.hom E H1 /\ C.comp R1 E H1 h e1 = n1 /\ C.comp L2 E H1 h e2 = m2 /\
      c1 IN C.hom C1 D1 /\ c2 IN C.hom C2 D2 /\
      C.comp K1 C1 D1 c1 s1 = k1 /\ C.comp K2 C2 D2 c2 s2 = k2 /\
      is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h) /\
      is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_E_related _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_21_related_def]) >>
  qpat_x_assum `is_E_concurrent_constr _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_23_aux_constr_def, fagt_5_20_def, fagt_5_1_def]) >>
  `?c1'. c1' IN C.hom C1 D1 /\ C.comp K1 C1 D1 c1' s1 = k1 /\
         is_pushout C (C1,E,D1,H1) (ef1,c1') (g1,h)` by
    (irule fagt_5_23_aux_7 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `is_pushout C (K2,C2,L2,E) (s2,l2) (e2,ef2)` by metis_tac[fagt_4_26_c1] >>
  `?c2'. c2' IN C.hom C2 D2 /\ C.comp K2 C2 D2 c2' s2 = k2 /\
         is_pushout C (C2,E,D2,H1) (ef2,c2') (f2,h)` by
    (irule fagt_5_23_aux_7 >> asm_rewrite_tac[] >> metis_tac[fagt_4_26_c1]) >>
  qexistsl_tac [`c1'`,`c2'`,`h`] >> asm_rewrite_tac[]
QED

(* aux for 5.23: synthesis, the direct transformation via p1 *_E p2 built from an E-related sequence *)
Theorem fagt_5_23_aux_9:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r
    G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r) /\
    is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    ?D m k n f g.
      is_direct_trans C M (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) /\
      is_concurrency_corr C M E'
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
        (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
        D (m,k,n,f,g)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_5_23_aux_8 >> strip_tac >>
  `ef1 IN M /\ ef2 IN M /\ kk1 IN M /\ kk2 IN M` by metis_tac[fagt_5_23_aux_4] >>
  `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
   is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2,G') (m2,k2,n2,f2,g2)` by
    fs[fagt_5_21_related_def] >>
  `g1 IN M /\ f2 IN M` by metis_tac[fagt_5_23_aux_dt_M] >>
  qpat_assum `is_E_concurrent_constr _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_23_aux_constr_def]) >>
  qpat_assum `is_direct_trans _ _ (L1,_,_,_,_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_def, fagt_5_1_def]) >>
  qpat_assum `is_direct_trans _ _ (L2,_,_,_,_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_def, fagt_5_1_def]) >>
  (* (10) and (11) *)
  `?m. m IN C.hom L G /\ C.comp L1 L G m q1 = m1 /\
       C.comp C1 L G m lC = C.comp C1 D1 G f1 c1 /\
       is_pushout C (C1,L,D1,G) (lC,c1) (f1,m)` by
    (irule fagt_5_23_aux_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `?n. n IN C.hom R G' /\ C.comp R2 R G' n q2 = n2 /\
       C.comp C2 R G' n rC = C.comp C2 D2 G' g2 c2 /\
       is_pushout C (C2,R,D2,G') (rC,c2) (g2,n)` by
    (irule fagt_5_23_aux_3 >> asm_rewrite_tac[] >> metis_tac[]) >>
  (* pullback (12) *)
  `?D d1 d2. is_pullback C (D,D1,D2,H1) (f2,g1) (d1,d2)` by
    (irule fagt_5_29_aux_pb_ex >> asm_rewrite_tac[] >> qexists_tac `M` >> asm_rewrite_tac[]) >>
  `D IN C.obj /\ d1 IN C.hom D D1 /\ d2 IN C.hom D D2` by fs[fagt_2_22_def] >>
  `C.comp C1 D1 H1 g1 c1 = C.comp C1 E H1 h ef1 /\
   C.comp C2 D2 H1 f2 c2 = C.comp C2 E H1 h ef2 /\
   C.comp K0 C1 E ef1 kk1 = C.comp K0 C2 E ef2 kk2` by fs[fagt_2_16_def, fagt_2_22_def] >>
  `?k. k IN C.hom K0 D /\ C.comp K0 D D1 d1 k = C.comp K0 C1 D1 c1 kk1 /\
       C.comp K0 D D2 d2 k = C.comp K0 C2 D2 c2 kk2` by
    (qpat_assum `is_pullback C (D,D1,D2,H1) _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_22_def]) >>
     first_x_assum (qspecl_then [`K0`,`C.comp K0 C1 D1 c1 kk1`,`C.comp K0 C2 D2 c2 kk2`] mp_tac) >>
     impl_tac
     >- (asm_rewrite_tac[] >> rpt conj_tac >- metis_tac[fagt_2_10_def] >- metis_tac[fagt_2_10_def] >>
         `C.comp K0 D2 H1 f2 (C.comp K0 C2 D2 c2 kk2) = C.comp K0 C2 H1 (C.comp C2 D2 H1 f2 c2) kk2 /\
          C.comp K0 D1 H1 g1 (C.comp K0 C1 D1 c1 kk1) = C.comp K0 C1 H1 (C.comp C1 D1 H1 g1 c1) kk1 /\
          C.comp K0 C2 H1 (C.comp C2 E H1 h ef2) kk2 = C.comp K0 E H1 h (C.comp K0 C2 E ef2 kk2) /\
          C.comp K0 C1 H1 (C.comp C1 E H1 h ef1) kk1 = C.comp K0 E H1 h (C.comp K0 C1 E ef1 kk1)` by
           (`K0 IN C.obj /\ C1 IN C.obj /\ C2 IN C.obj /\ E IN C.obj /\ H1 IN C.obj /\
             D1 IN C.obj /\ D2 IN C.obj /\ h IN C.hom E H1` by fs[fagt_2_16_def] >>
            rpt conj_tac >>
            (irule fagt_5_23_aux_assoc ORELSE (CONV_TAC SYM_CONV >> irule fagt_5_23_aux_assoc)) >>
            asm_rewrite_tac[]) >>
         asm_rewrite_tac[]) >>
     simp_tac std_ss [EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  (* the cube *)
  `is_pushout C (K0,C1,D,D1) (kk1,k) (d1,c1) /\ is_pushout C (K0,C2,D,D2) (kk2,k) (d2,c2)` by
    (irule fagt_5_23_aux_5 >> asm_rewrite_tac[] >> metis_tac[]) >>
  (* gluing (13)+(10) and (14)+(11) *)
  `is_pushout C (K0,L,D,G) (l,k) (C.comp D D1 G f1 d1, m)` by
    (qpat_x_assum `l = _` SUBST1_TAC >> irule (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `is_pushout C (K0,R,D,G') (r,k) (C.comp D D2 G' g2 d2, n)` by
    (qpat_x_assum `r = _` SUBST1_TAC >> irule (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `is_direct_trans C M (L,K0,R,l,r) (G,D,G') (m,k,n,C.comp D D1 G f1 d1,C.comp D D2 G' g2 d2)` by
    (PURE_REWRITE_TAC [fagt_5_2_def] >> asm_rewrite_tac[] >> fs[fagt_2_16_def]) >>
  qexistsl_tac [`D`,`m`,`k`,`n`,`C.comp D D1 G f1 d1`,`C.comp D D2 G' g2 d2`] >>
  asm_rewrite_tac[fagt_5_23_aux_corr_def] >>
  qexistsl_tac [`c1`,`c2`,`h`,`d1`,`d2`] >> asm_rewrite_tac[]
QED
