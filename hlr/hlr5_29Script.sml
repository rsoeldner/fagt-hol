Theory hlr5_29

Ancestors hlr5_1 hlr5_2 hlr5_20 hlr5_21 hlr5_25 hlr5_27 hlr4_26c1 hlr4_1 hlr4_4 hlr4_13 catA_1b catA_1 pred_set

(* aux for 5.29 *)
Theorem fagt_5_29_aux_vk_weakvk:
  !(C : ('o,'m) cat) M A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_weak_vk_square C M A B Cc D m f g n
Proof
  rw[fagt_4_13_wvk_def, fagt_4_1_def] >> metis_tac[]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_adh_weak:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==> is_weak_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  PURE_REWRITE_TAC [fagt_4_13_def] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  metis_tac[fagt_5_29_aux_vk_weakvk]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_po_M1:
  !(C : ('o,'m) cat) M A B Cc D m f n g.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  metis_tac[]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_pb_ex:
  !(C : ('o,'m) cat) M B Cc D f g.
    is_weak_adhesive_hlr_category C M /\
    B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom Cc D /\ g IN C.hom B D /\ (f IN M \/ g IN M) ==>
    ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  metis_tac[]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_comp_hom:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_po_trans:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout C (A,Cc,B,D) (g,f) (g',f')
Proof
  metis_tac[fagt_4_26_c1]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_pair_factor:
  !(C : ('o,'m) cat) E' Mp A1 A2 Cc f1 f2.
    has_pair_factorization C E' Mp /\
    A1 IN C.obj /\ A2 IN C.obj /\ Cc IN C.obj /\
    f1 IN C.hom A1 Cc /\ f2 IN C.hom A2 Cc ==>
    ?K e1 e2 m.
      K IN C.obj /\ e1 IN C.hom A1 K /\ e2 IN C.hom A2 K /\
      m IN C.hom K Cc /\ (e1,e2) IN E' /\ m IN Mp /\
      C.comp A1 K Cc m e1 = f1 /\ C.comp A2 K Cc m e2 = f2
Proof
  rpt strip_tac >>
  qpat_x_assum `has_pair_factorization C E' Mp`
    (strip_assume_tac o REWRITE_RULE [fagt_5_25_def]) >>
  metis_tac[]
QED

(* aux for 5.29 *)
Theorem fagt_5_29_aux_prop_pushouts:
  !(C : ('o,'m) cat) M Mp A B Cc D E F k l r s u v w.
    has_M_Mprime_po_pb_decomp C M Mp /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    D IN C.obj /\ E IN C.obj /\ F IN C.obj /\
    k IN C.hom A B /\ l IN C.hom A Cc /\
    r IN C.hom B E /\ s IN C.hom B D /\
    u IN C.hom Cc D /\ v IN C.hom E F /\ w IN C.hom D F /\
    C.comp A B D s k = C.comp A Cc D u l /\
    C.comp B E F v r = C.comp B D F w s /\
    l IN M /\ w IN Mp /\
    is_pushout C (A,E,Cc,F) (C.comp A B E r k, l)
      (C.comp Cc D F w u, v) /\
    is_pullback C (B,E,D,F) (w,v) (r,s) ==>
    is_pushout C (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout C (B,E,D,F) (r,s) (w,v)
Proof
  rpt strip_tac >>
  qpat_x_assum `has_M_Mprime_po_pb_decomp C M Mp`
    (strip_assume_tac o REWRITE_RULE [fagt_5_27_def]) >>
  metis_tac[]
QED

(* Fact 5.29 p123 l30 | deps: Def 5.25, Def 5.27, Def 5.20, Def 5.21, Def 5.1, Def 5.2, Def 4.9, Def 4.13, Def A.22, Def A.20 | proof: book *)
Theorem fagt_5_29:
  !(C : ('o,'m) cat) M E' Mp
    L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
    G D1 H1 D2 G'
    m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\
    (is_adhesive_hlr_category C M \/
     is_weak_adhesive_hlr_category C M) /\
    has_pair_factorization C E' Mp /\
    has_M_Mprime_po_pb_decomp C M Mp /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
      (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2,G')
      (m2,k2,n2,f2,g2) ==>
    ?E e1 e2.
      is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        E e1 e2 /\
      is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        E e1 e2 (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G')
        (m2,k2,n2,f2,g2)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `is_weak_adhesive_hlr_category C M`
    by metis_tac[fagt_5_29_aux_adh_weak] >>
  `is_production C M L1 K1 R1 l1 r1 /\
   is_production C M L2 K2 R2 l2 r2 /\
   L1 IN C.obj /\ K1 IN C.obj /\ R1 IN C.obj /\
   L2 IN C.obj /\ K2 IN C.obj /\ R2 IN C.obj /\
   G IN C.obj /\ D1 IN C.obj /\ H1 IN C.obj /\ D2 IN C.obj /\ G' IN C.obj /\
   l1 IN C.hom K1 L1 /\ r1 IN C.hom K1 R1 /\ l1 IN M /\ r1 IN M /\
   l2 IN C.hom K2 L2 /\ r2 IN C.hom K2 R2 /\ l2 IN M /\ r2 IN M /\
   m1 IN C.hom L1 G /\ k1 IN C.hom K1 D1 /\ n1 IN C.hom R1 H1 /\
   f1 IN C.hom D1 G /\ g1 IN C.hom D1 H1 /\
   m2 IN C.hom L2 H1 /\ k2 IN C.hom K2 D2 /\ n2 IN C.hom R2 G' /\
   f2 IN C.hom D2 H1 /\ g2 IN C.hom D2 G' /\
   is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
   is_pushout C (K1,R1,D1,H1) (r1,k1) (g1,n1) /\
   is_pushout C (K2,L2,D2,H1) (l2,k2) (f2,m2) /\
   is_pushout C (K2,R2,D2,G') (r2,k2) (g2,n2)`
    by metis_tac[fagt_5_2_def, fagt_5_1_def] >>
  pop_assum strip_assume_tac >>
  `?E e1 e2 h. E IN C.obj /\ e1 IN C.hom R1 E /\ e2 IN C.hom L2 E /\
      h IN C.hom E H1 /\ (e1,e2) IN E' /\ h IN Mp /\
      C.comp R1 E H1 h e1 = n1 /\ C.comp L2 E H1 h e2 = m2`
    by (
      qspecl_then [`C`,`E'`,`Mp`,`R1`,`L2`,`H1`,`n1`,`m2`]
        mp_tac fagt_5_29_aux_pair_factor >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >>
      pop_assum strip_assume_tac >>
      qexistsl_tac [`K'`,`e1`,`e2`,`m`] >>
      rpt conj_tac >> fs[]) >>
  pop_assum strip_assume_tac >>
  `C.comp K1 D1 H1 g1 k1 = C.comp K1 R1 H1 n1 r1`
    by metis_tac[fagt_A_17_def] >>
  `C.comp K2 D2 H1 f2 k2 = C.comp K2 L2 H1 m2 l2`
    by metis_tac[fagt_A_17_def] >>
  `g1 IN M /\ f2 IN M`
    by metis_tac[fagt_5_29_aux_po_M1] >>
  `?C1 c1 ef1. is_pullback C (C1,D1,E,H1) (h,g1) (c1,ef1)`
    by metis_tac[fagt_5_29_aux_pb_ex] >>
  pop_assum strip_assume_tac >>
  `?C2 c2 ef2. is_pullback C (C2,D2,E,H1) (h,f2) (c2,ef2)`
    by metis_tac[fagt_5_29_aux_pb_ex] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pullback C (C1,D1,E,H1) (h,g1) (c1,ef1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  qpat_x_assum `is_pullback C (C2,D2,E,H1) (h,f2) (c2,ef2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  `C.comp K1 R1 E e1 r1 IN C.hom K1 E`
    by metis_tac[fagt_5_29_aux_comp_hom] >>
  `C.comp K2 L2 E e2 l2 IN C.hom K2 E`
    by metis_tac[fagt_5_29_aux_comp_hom] >>
  `C.comp K1 E H1 h (C.comp K1 R1 E e1 r1) =
      C.comp K1 R1 H1 (C.comp R1 E H1 h e1) r1`
    by (
      `C.comp K1 R1 H1 (C.comp R1 E H1 h e1) r1 =
          C.comp K1 E H1 h (C.comp K1 R1 E e1 r1)` by
        (irule fagt_5_29_aux_assoc >> rpt conj_tac >> fs[]) >>
      qpat_assum `C.comp K1 R1 H1 (C.comp R1 E H1 h e1) r1 =
          C.comp K1 E H1 h (C.comp K1 R1 E e1 r1)`
        (fn th => ACCEPT_TAC (SYM th))) >>
  `C.comp K1 E H1 h (C.comp K1 R1 E e1 r1) =
      C.comp K1 D1 H1 g1 k1`
    by (
      qpat_assum `C.comp K1 E H1 h (C.comp K1 R1 E e1 r1) =
          C.comp K1 R1 H1 (C.comp R1 E H1 h e1) r1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp R1 E H1 h e1 = n1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp K1 D1 H1 g1 k1 =
          C.comp K1 R1 H1 n1 r1`
        (fn th => REWRITE_TAC [SYM th])) >>
  `C.comp K2 L2 E e2 l2 IN C.hom K2 E`
    by metis_tac[] >>
  `C.comp K2 E H1 h (C.comp K2 L2 E e2 l2) =
      C.comp K2 L2 H1 (C.comp L2 E H1 h e2) l2`
    by (
      `C.comp K2 L2 H1 (C.comp L2 E H1 h e2) l2 =
          C.comp K2 E H1 h (C.comp K2 L2 E e2 l2)` by
        (irule fagt_5_29_aux_assoc >> rpt conj_tac >> fs[]) >>
      qpat_assum `C.comp K2 L2 H1 (C.comp L2 E H1 h e2) l2 =
          C.comp K2 E H1 h (C.comp K2 L2 E e2 l2)`
        (fn th => ACCEPT_TAC (SYM th))) >>
  `C.comp K2 E H1 h (C.comp K2 L2 E e2 l2) =
      C.comp K2 D2 H1 f2 k2`
    by (
      qpat_assum `C.comp K2 E H1 h (C.comp K2 L2 E e2 l2) =
          C.comp K2 L2 H1 (C.comp L2 E H1 h e2) l2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp L2 E H1 h e2 = m2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp K2 D2 H1 f2 k2 =
          C.comp K2 L2 H1 m2 l2`
        (fn th => REWRITE_TAC [SYM th])) >>
  `?s1. s1 IN C.hom K1 C1 /\
      C.comp K1 C1 D1 c1 s1 = k1 /\
      C.comp K1 C1 E ef1 s1 = C.comp K1 R1 E e1 r1`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom X D1 /\
          kk IN C.hom X E /\
          C.comp X E H1 h kk = C.comp X D1 H1 g1 hh ==> _`
        (qspecl_then [`K1`, `k1`, `C.comp K1 R1 E e1 r1`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `?s2. s2 IN C.hom K2 C2 /\
      C.comp K2 C2 D2 c2 s2 = k2 /\
      C.comp K2 C2 E ef2 s2 = C.comp K2 L2 E e2 l2`
    by (
      qpat_assum `!X hh kk. X IN C.obj /\ hh IN C.hom X D2 /\
          kk IN C.hom X E /\
          C.comp X E H1 h kk = C.comp X D2 H1 f2 hh ==> _`
        (qspecl_then [`K2`, `k2`, `C.comp K2 L2 E e2 l2`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K1,D1,R1,H1) (k1,r1) (n1,g1)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_pushout C (K2,D2,L2,H1) (k2,l2) (m2,f2)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_pushout C (K1,D1,R1,H1)
      (C.comp K1 C1 D1 c1 s1, r1)
      (C.comp R1 E H1 h e1, g1)`
    by (
      qpat_assum `C.comp K1 C1 D1 c1 s1 = k1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp R1 E H1 h e1 = n1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `is_pushout C (K1,D1,R1,H1) (k1,r1) (n1,g1)`
        (fn th => ACCEPT_TAC th)) >>
  `is_pushout C (K2,D2,L2,H1)
      (C.comp K2 C2 D2 c2 s2, l2)
      (C.comp L2 E H1 h e2, f2)`
    by (
      qpat_assum `C.comp K2 C2 D2 c2 s2 = k2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp L2 E H1 h e2 = m2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `is_pushout C (K2,D2,L2,H1) (k2,l2) (m2,f2)`
        (fn th => ACCEPT_TAC th)) >>
  `is_pushout C (K1,C1,R1,E) (s1,r1) (e1,ef1) /\
   is_pushout C (C1,D1,E,H1) (c1,ef1) (h,g1)`
    by (
      qspecl_then [`C`,`M`,`Mp`,`K1`,`C1`,`R1`,`E`,`D1`,`H1`,
                    `s1`,`r1`,`c1`,`ef1`,`e1`,`g1`,`h`]
        mp_tac fagt_5_29_aux_prop_pushouts >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      disch_then ACCEPT_TAC) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K2,C2,L2,E) (s2,l2) (e2,ef2) /\
   is_pushout C (C2,D2,E,H1) (c2,ef2) (h,f2)`
    by (
      qspecl_then [`C`,`M`,`Mp`,`K2`,`C2`,`L2`,`E`,`D2`,`H1`,
                    `s2`,`l2`,`c2`,`ef2`,`e2`,`f2`,`h`]
        mp_tac fagt_5_29_aux_prop_pushouts >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      disch_then ACCEPT_TAC) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_pushout C (K2,L2,C2,E) (l2,s2) (ef2,e2)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h)`
    by (irule fagt_5_29_aux_po_trans >>
        rpt conj_tac >> fs[]) >>
  `is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2`
    by (
      PURE_REWRITE_TAC [fagt_5_20_def] >>
      rpt conj_tac
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- fs[]
      >- (qexistsl_tac [`C1`,`s1`,`ef1`] >> fs[])
      >- (qexistsl_tac [`C2`,`s2`,`ef2`] >> fs[])) >>
  `is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      E e1 e2 (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G')
      (m2,k2,n2,f2,g2)`
    by (
      PURE_REWRITE_TAC [fagt_5_21_related_def] >>
      rpt conj_tac
      >- fs[]
      >- fs[]
      >- fs[]
      >- (qexistsl_tac
            [`C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`c1`,`c2`,`h`] >>
          rpt conj_tac >> fs[])) >>
  qexistsl_tac [`E`,`e1`,`e2`] >>
  rpt conj_tac >> fs[]
QED
