Theory hlr5_23c

Ancestors hlr5_23b hlr5_23a hlr5_29 hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 hlr4_4 catA_1b catA_1 graph2_2 graph2_2b pred_set

(* aux for 5.23: pushouts along M exist *)
Theorem fagt_5_23_aux_po_ex:
  !(C : ('o,'m) cat) M A B Cc m f.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    m IN C.hom A B /\ f IN C.hom A Cc /\ (m IN M \/ f IN M) ==>
    ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  metis_tac[]
QED

(* aux for 5.23: the map a pushout induces *)
Theorem fagt_5_23_aux_ind:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X h k.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    X IN C.obj /\ h IN C.hom B X /\ k IN C.hom Cc X /\
    C.comp A Cc X k g = C.comp A B X h f ==>
    ?x. x IN C.hom D X /\ C.comp B D X x g' = h /\ C.comp Cc D X x f' = k
Proof
  rw[fagt_2_16_def] >> first_x_assum drule_all >>
  simp_tac std_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 5.23: gluing two pushouts along the side f' *)
Theorem fagt_5_23_aux_vcomp:
  !(C : ('o,'m) cat) A B Cc D X Y f g f' g' x y u.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    is_pushout C (Cc,D,X,Y) (f',x) (y,u) ==>
    is_pushout C (A,B,X,Y) (f, C.comp A Cc X x g) (y, C.comp B D Y u g')
Proof
  rpt strip_tac >>
  `is_pushout C (A,Cc,B,D) (g,f) (g',f')` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (Cc,X,D,Y) (x,f') (u,y)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (A,X,B,Y) (C.comp A Cc X x g, f) (C.comp B D Y u g', y)` by
    (irule (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[fagt_4_26_c1]
QED

(* aux for 5.23: analysis, the E-related sequence built from a direct transformation via p1 *_E p2 *)
Theorem fagt_5_23_aux_10:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r G D G' m k n f g.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r) /\
    is_direct_trans C M (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) ==>
    ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
      is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
      is_concurrency_corr C M E'
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
        (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
        D (m,k,n,f,g)
Proof
  rpt gen_tac >> strip_tac >>
  `ef1 IN M /\ ef2 IN M /\ kk1 IN M /\ kk2 IN M` by metis_tac[fagt_5_23_aux_4] >>
  qpat_assum `is_E_concurrent_constr _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_23_aux_constr_def]) >>
  `is_production C M L1 K1 R1 l1 r1 /\ is_production C M L2 K2 R2 l2 r2 /\
   E IN C.obj /\ e1 IN C.hom R1 E /\ e2 IN C.hom L2 E` by fs[fagt_5_20_def] >>
  `L1 IN C.obj /\ K1 IN C.obj /\ R1 IN C.obj /\ L2 IN C.obj /\ K2 IN C.obj /\ R2 IN C.obj /\
   l1 IN C.hom K1 L1 /\ r1 IN C.hom K1 R1 /\ l2 IN C.hom K2 L2 /\ r2 IN C.hom K2 R2` by
    fs[fagt_5_1_def] >>
  qpat_assum `is_direct_trans _ _ (L,_,_,_,_) _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_def, fagt_5_1_def]) >>
  `C.comp K0 D G f k = C.comp K0 L G m l /\ C.comp K0 D G' g k = C.comp K0 R G' n r` by
    fs[fagt_2_16_def] >>
  `C.comp K0 C1 E ef1 kk1 = C.comp K0 C2 E ef2 kk2` by fs[fagt_2_22_def] >>
  (* (13), (14), (8) *)
  `?D1 d1 c1. is_pushout C (K0,C1,D,D1) (kk1,k) (d1,c1)` by
    (irule fagt_5_23_aux_po_ex >> asm_rewrite_tac[] >> metis_tac[]) >>
  `?D2 d2 c2. is_pushout C (K0,C2,D,D2) (kk2,k) (d2,c2)` by
    (irule fagt_5_23_aux_po_ex >> asm_rewrite_tac[] >> metis_tac[]) >>
  `D1 IN C.obj /\ d1 IN C.hom D D1 /\ c1 IN C.hom C1 D1 /\
   C.comp K0 D D1 d1 k = C.comp K0 C1 D1 c1 kk1 /\
   D2 IN C.obj /\ d2 IN C.hom D D2 /\ c2 IN C.hom C2 D2 /\
   C.comp K0 D D2 d2 k = C.comp K0 C2 D2 c2 kk2` by fs[fagt_2_16_def] >>
  `?H1 g1 h. is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h)` by
    (irule fagt_5_23_aux_po_ex >> asm_rewrite_tac[] >> metis_tac[]) >>
  `H1 IN C.obj /\ g1 IN C.hom D1 H1 /\ h IN C.hom E H1 /\
   C.comp C1 D1 H1 g1 c1 = C.comp C1 E H1 h ef1` by fs[fagt_2_16_def] >>
  `!A B Cc D f g h. f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D /\
                    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj ==>
                    C.comp A B D (C.comp B Cc D h g) f = C.comp A Cc D h (C.comp A B Cc g f)` by
    metis_tac[fagt_5_23_aux_assoc] >>
  `!A B Cc f g. f IN C.hom A B /\ g IN C.hom B Cc /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj ==>
                C.comp A B Cc g f IN C.hom A Cc` by metis_tac[fagt_2_10_def] >>
  (* induced f1, g2, f2 *)
  `?f1. f1 IN C.hom D1 G /\ C.comp C1 D1 G f1 c1 = C.comp C1 L G m lC /\
        C.comp D D1 G f1 d1 = f` by
    (qspecl_then [`C`,`K0`,`C1`,`D`,`D1`,`kk1`,`k`,`d1`,`c1`,`G`,`C.comp C1 L G m lC`,`f`]
       mp_tac fagt_5_23_aux_ind >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> metis_tac[]) >>
  `?g2. g2 IN C.hom D2 G' /\ C.comp C2 D2 G' g2 c2 = C.comp C2 R G' n rC /\
        C.comp D D2 G' g2 d2 = g` by
    (qspecl_then [`C`,`K0`,`C2`,`D`,`D2`,`kk2`,`k`,`d2`,`c2`,`G'`,`C.comp C2 R G' n rC`,`g`]
       mp_tac fagt_5_23_aux_ind >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> metis_tac[]) >>
  `?f2. f2 IN C.hom D2 H1 /\ C.comp C2 D2 H1 f2 c2 = C.comp C2 E H1 h ef2 /\
        C.comp D D2 H1 f2 d2 = C.comp D D1 H1 g1 d1` by
    (qspecl_then [`C`,`K0`,`C2`,`D`,`D2`,`kk2`,`k`,`d2`,`c2`,`H1`,`C.comp C2 E H1 h ef2`,
                  `C.comp D D1 H1 g1 d1`] mp_tac fagt_5_23_aux_ind >>
     impl_tac
     >- (asm_rewrite_tac[] >> rpt conj_tac >- metis_tac[] >- metis_tac[] >>
         `C.comp K0 D H1 (C.comp D D1 H1 g1 d1) k = C.comp K0 D1 H1 g1 (C.comp K0 D D1 d1 k) /\
          C.comp K0 C2 H1 (C.comp C2 E H1 h ef2) kk2 = C.comp K0 E H1 h (C.comp K0 C2 E ef2 kk2) /\
          C.comp K0 C1 H1 (C.comp C1 D1 H1 g1 c1) kk1 = C.comp K0 D1 H1 g1 (C.comp K0 C1 D1 c1 kk1) /\
          C.comp K0 C1 H1 (C.comp C1 E H1 h ef1) kk1 = C.comp K0 E H1 h (C.comp K0 C1 E ef1 kk1)` by
           (rpt conj_tac >> first_x_assum irule >> asm_rewrite_tac[]) >>
         metis_tac[]) >>
     metis_tac[]) >>
  (* (10), (11) by decomposition *)
  `is_pushout C (C1,L,D1,G) (lC,c1) (f1,m)` by
    (irule (CONJUNCT2 fagt_A_21) >> asm_rewrite_tac[] >> qexistsl_tac [`K0`,`D`,`kk1`,`d1`,`k`] >>
     asm_rewrite_tac[] >> qpat_x_assum `l = _` (SUBST_ALL_TAC o SYM) >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `is_pushout C (C2,R,D2,G') (rC,c2) (g2,n)` by
    (irule (CONJUNCT2 fagt_A_21) >> asm_rewrite_tac[] >> qexistsl_tac [`K0`,`D`,`kk2`,`d2`,`k`] >>
     asm_rewrite_tac[] >> qpat_x_assum `r = _` (SUBST_ALL_TAC o SYM) >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  (* (9) by composition and decomposition *)
  `is_pushout C (K0,E,D,H1) (C.comp K0 C1 E ef1 kk1, k) (C.comp D D1 H1 g1 d1, h)` by
    (irule (CONJUNCT1 fagt_A_21) >> asm_rewrite_tac[] >> qexists_tac `c1` >> asm_rewrite_tac[]) >>
  `is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h)` by
    (irule (CONJUNCT2 fagt_A_21) >> asm_rewrite_tac[] >> qexistsl_tac [`K0`,`D`,`kk2`,`d2`,`k`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `g1 IN M /\ f2 IN M` by metis_tac[fagt_5_29_aux_po_M1] >>
  (* the two steps *)
  `is_pushout C (K1,L1,D1,G) (l1, C.comp K1 C1 D1 c1 s1) (f1, C.comp L1 L G m q1)` by
    (irule fagt_5_23_aux_vcomp >> asm_rewrite_tac[] >> qexists_tac `lC` >> asm_rewrite_tac[]) >>
  `is_pushout C (K1,R1,D1,H1) (r1, C.comp K1 C1 D1 c1 s1) (g1, C.comp R1 E H1 h e1)` by
    (irule fagt_5_23_aux_vcomp >> asm_rewrite_tac[] >> qexists_tac `ef1` >> asm_rewrite_tac[]) >>
  `is_pushout C (K2,L2,D2,H1) (l2, C.comp K2 C2 D2 c2 s2) (f2, C.comp L2 E H1 h e2)` by
    (irule fagt_5_23_aux_vcomp >> asm_rewrite_tac[] >> qexists_tac `ef2` >> asm_rewrite_tac[]) >>
  `is_pushout C (K2,R2,D2,G') (r2, C.comp K2 C2 D2 c2 s2) (g2, C.comp R2 R G' n q2)` by
    (irule fagt_5_23_aux_vcomp >> asm_rewrite_tac[] >> qexists_tac `rC` >> asm_rewrite_tac[]) >>
  `is_pullback C (D,D1,D2,H1) (f2,g1) (d1,d2)` by
    (irule fagt_5_23_aux_6 >> asm_rewrite_tac[] >>
     qexistsl_tac [`C1`,`C2`,`E`,`K0`,`M`,`c1`,`c2`,`ef1`,`ef2`,`h`,`k`,`kk1`,`kk2`] >>
     asm_rewrite_tac[]) >>
  `is_concurrency_corr C M E'
     (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
     (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
     (G,D1,H1) (C.comp L1 L G m q1, C.comp K1 C1 D1 c1 s1, C.comp R1 E H1 h e1, f1, g1)
     (D2,G') (C.comp L2 E H1 h e2, C.comp K2 C2 D2 c2 s2, C.comp R2 R G' n q2, f2, g2)
     D (m,k,n,f,g)` by
    (`is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
        (C.comp L1 L G m q1, C.comp K1 C1 D1 c1 s1, C.comp R1 E H1 h e1, f1, g1)` by
       (PURE_REWRITE_TAC [fagt_5_2_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
     `is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2,G')
        (C.comp L2 E H1 h e2, C.comp K2 C2 D2 c2 s2, C.comp R2 R G' n q2, f2, g2)` by
       (PURE_REWRITE_TAC [fagt_5_2_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
     PURE_REWRITE_TAC [fagt_5_23_aux_corr_def] >> asm_rewrite_tac[] >>
     qexistsl_tac [`c1`,`c2`,`h`,`d1`,`d2`] >> asm_rewrite_tac[]) >>
  drule fagt_5_23_aux_2 >> strip_tac >> metis_tac[]
QED
