Theory hlr5_23a

Ancestors hlr5_29 hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_26 hlr4_26c1 hlr4_13 hlr4_4 catA_1b catA_1 graph2_2 graph2_2b pred_set

(* aux for 5.23 *)
Definition fagt_5_23_aux_constr_def:
  is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2)
      (L,K,R,l,r) <=>
    is_E_dependency C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 /\
    C1 IN C.obj /\ C2 IN C.obj /\
    s1 IN C.hom K1 C1 /\ ef1 IN C.hom C1 E /\
    s2 IN C.hom K2 C2 /\ ef2 IN C.hom C2 E /\
    is_pushout C (K1,R1,C1,E) (r1,s1) (ef1,e1) /\
    is_pushout C (K2,L2,C2,E) (l2,s2) (ef2,e2) /\
    L IN C.obj /\ K IN C.obj /\ R IN C.obj /\
    lC IN C.hom C1 L /\ q1 IN C.hom L1 L /\
    rC IN C.hom C2 R /\ q2 IN C.hom R2 R /\
    is_pushout C (K1,L1,C1,L) (l1,s1) (lC,q1) /\
    is_pushout C (K2,R2,C2,R) (r2,s2) (rC,q2) /\
    kk1 IN C.hom K C1 /\ kk2 IN C.hom K C2 /\
    is_pullback C (K,C1,C2,E) (ef2,ef1) (kk1,kk2) /\
    l = C.comp K C1 L lC kk1 /\
    r = C.comp K C2 R rC kk2 /\
    is_production C M L K R l r
End

(* aux for 5.23 *)
Theorem fagt_5_23_aux_1:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2 L K R l r.
    is_E_concurrent_production C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 (L,K,R,l,r) <=>
    ?C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2.
      is_E_concurrent_constr C M E'
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
Proof
  rw[fagt_5_21_def, fagt_5_23_aux_constr_def] >> metis_tac[]
QED

(* aux for 5.23 *)
Definition fagt_5_23_aux_corr_def:
  is_concurrency_corr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2)
      (L,K,R,l,r)
      (G,D1,H1) (m1,k1,n1,f1,g1)
      (D2,G') (m2,k2,n2,f2,g2)
      D (m,k,n,f,g) <=>
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) /\
    is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
    is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2,G') (m2,k2,n2,f2,g2) /\
    is_direct_trans C M (L,K,R,l,r) (G,D,G') (m,k,n,f,g) /\
    ?c1 c2 h d1 d2.
      h IN C.hom E H1 /\
      C.comp R1 E H1 h e1 = n1 /\
      C.comp L2 E H1 h e2 = m2 /\
      c1 IN C.hom C1 D1 /\ c2 IN C.hom C2 D2 /\
      C.comp K1 C1 D1 c1 s1 = k1 /\
      C.comp K2 C2 D2 c2 s2 = k2 /\
      is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h) /\
      is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h) /\
      C.comp L1 L G m q1 = m1 /\
      C.comp C1 L G m lC = C.comp C1 D1 G f1 c1 /\
      C.comp R2 R G' n q2 = n2 /\
      C.comp C2 R G' n rC = C.comp C2 D2 G' g2 c2 /\
      d1 IN C.hom D D1 /\ d2 IN C.hom D D2 /\
      is_pullback C (D,D1,D2,H1) (f2,g1) (d1,d2) /\
      C.comp K D D1 d1 k = C.comp K C1 D1 c1 kk1 /\
      C.comp K D D2 d2 k = C.comp K C2 D2 c2 kk2 /\
      f = C.comp D D1 G f1 d1 /\
      g = C.comp D D2 G' g2 d2
End

(* aux for 5.23 *)
Theorem fagt_5_23_aux_2:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r
    G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2 D m k n f g.
    is_concurrency_corr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
      D (m,k,n,f,g) ==>
    is_E_concurrent_production C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2 (L,K,R,l,r) /\
    is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
    is_direct_trans C M (L,K,R,l,r) (G,D,G') (m,k,n,f,g)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_5_23_aux_corr_def] >>
  conj_tac >- metis_tac[fagt_5_23_aux_1] >>
  fs[fagt_5_23_aux_constr_def] >>
  simp[fagt_5_21_related_def] >>
  qexistsl_tac [`C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`c1`,`c2`,`h`] >>
  simp[]
QED

(* aux for 5.23 *)
Definition fagt_5_23_aux_trans_iso_def:
  direct_trans_iso C K (G,D,H) (m,k,n,f,g) D' (m',k',n',f',g') <=>
    m' = m /\ n' = n /\
    ?i. iso C D D' i /\
        C.comp K D D' i k = k' /\
        C.comp D D' G f' i = f /\
        C.comp D D' H g' i = g
End

(* aux for 5.23 *)
Definition fagt_5_23_aux_seq_iso_def:
  E_related_seq_iso C (K1,R1) (L2,K2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
      (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2') <=>
    m1' = m1 /\ n2' = n2 /\
    ?i1 iH i2.
      iso C D1 D1' i1 /\ iso C H1 H1' iH /\ iso C D2 D2' i2 /\
      C.comp K1 D1 D1' i1 k1 = k1' /\
      C.comp R1 H1 H1' iH n1 = n1' /\
      C.comp L2 H1 H1' iH m2 = m2' /\
      C.comp K2 D2 D2' i2 k2 = k2' /\
      C.comp D1 D1' G f1' i1 = f1 /\
      C.comp D1 D1' H1' g1' i1 = C.comp D1 H1 H1' iH g1 /\
      C.comp D2 D2' H1' f2' i2 = C.comp D2 H1 H1' iH f2 /\
      C.comp D2 D2' G' g2' i2 = g2
End

(* aux for 5.23 *)
Definition fagt_5_23_aux_epi_pairs_def:
  epi_pairs C E' <=>
    !A1 A2 B a b.
      A1 IN C.obj /\ A2 IN C.obj /\ B IN C.obj /\
      a IN C.hom A1 B /\ b IN C.hom A2 B /\ (a,b) IN E' ==>
      jointly_epi C A1 A2 B a b
End

(* aux for 5.23: pushout (3) induces L -> G, and the square (10) of C1 -> L, C1 -> D1 is a pushout *)
Theorem fagt_5_23_aux_3:
  !(C : ('o,'m) cat) K1 L1 C1 L D1 G l1 s1 lC q1 c1 f1 m1.
    is_category C /\
    is_pushout C (K1,L1,C1,L) (l1,s1) (lC,q1) /\
    c1 IN C.hom C1 D1 /\
    is_pushout C (K1,L1,D1,G) (l1,C.comp K1 C1 D1 c1 s1) (f1,m1) ==>
    ?u. u IN C.hom L G /\ C.comp L1 L G u q1 = m1 /\
        C.comp C1 L G u lC = C.comp C1 D1 G f1 c1 /\
        is_pushout C (C1,L,D1,G) (lC,c1) (f1,u)
Proof
  rpt strip_tac >>
  `K1 IN C.obj /\ L1 IN C.obj /\ C1 IN C.obj /\ L IN C.obj /\ D1 IN C.obj /\
   G IN C.obj /\ l1 IN C.hom K1 L1 /\ s1 IN C.hom K1 C1 /\ lC IN C.hom C1 L /\
   q1 IN C.hom L1 L /\ f1 IN C.hom D1 G /\ m1 IN C.hom L1 G /\
   C.comp K1 C1 L lC s1 = C.comp K1 L1 L q1 l1 /\
   C.comp K1 D1 G f1 (C.comp K1 C1 D1 c1 s1) = C.comp K1 L1 G m1 l1` by
    fs[fagt_2_16_def] >>
  `C.comp C1 D1 G f1 c1 IN C.hom C1 G` by metis_tac[fagt_2_10_def] >>
  `C.comp K1 C1 G (C.comp C1 D1 G f1 c1) s1 = C.comp K1 L1 G m1 l1` by
    metis_tac[fagt_2_10_def] >>
  qpat_assum `is_pushout C (K1,L1,C1,L) _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_16_def]) >>
  first_x_assum (qspecl_then [`G`,`m1`,`C.comp C1 D1 G f1 c1`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  simp_tac std_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qexists_tac `x` >> asm_rewrite_tac[] >>
  (* decomposition, Lem A.21 part 2, on the transposed squares *)
  `is_pushout C (K1,C1,L1,L) (s1,l1) (q1,lC)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K1,D1,L1,G) (C.comp K1 C1 D1 c1 s1,l1) (m1,f1)` by
    metis_tac[fagt_4_26_c1] >>
  `is_pushout C (C1,D1,L,G) (c1,lC) (x,f1)` by
    (qspecl_then [`C`,`K1`,`C1`,`L1`,`L`,`D1`,`G`,`s1`,`l1`,`q1`,`lC`,`c1`,`x`,`f1`]
       mp_tac (CONJUNCT2 fagt_A_21) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     simp_tac std_ss []) >>
  `!A B Cc D f g f' g'. is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
                        is_pushout C (A,Cc,B,D) (g,f) (g',f')` by
    metis_tac[fagt_4_26_c1] >>
  first_x_assum irule >> first_assum ACCEPT_TAC
QED

(* aux for 5.23: pullbacks preserve M along both legs *)
Theorem fagt_5_23_aux_pb_M:
  !(C : ('o,'m) cat) M A B Cc D f g f' g'.
    is_weak_adhesive_hlr_category C M /\
    is_pullback C (A,B,Cc,D) (f,g) (f',g') ==>
    (f IN M ==> f' IN M) /\ (g IN M ==> g' IN M)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  metis_tac[]
QED

(* aux for 5.23: the maps of the fixed diagram of p1 *_E p2 that lie in M *)
Theorem fagt_5_23_aux_4:
  !(C : ('o,'m) cat) M E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r.
    is_weak_adhesive_hlr_category C M /\
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) ==>
    ef1 IN M /\ ef2 IN M /\ kk1 IN M /\ kk2 IN M
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_5_23_aux_constr_def, fagt_5_20_def, fagt_5_1_def] >>
  `ef1 IN M /\ ef2 IN M` by metis_tac[fagt_5_29_aux_po_M1] >>
  metis_tac[fagt_5_23_aux_pb_M]
QED

(* aux for 5.23: in a direct transformation, g lies in M, and so does f *)
Theorem fagt_5_23_aux_dt_M:
  !(C : ('o,'m) cat) M L K R l r G D H m k n f g.
    is_weak_adhesive_hlr_category C M /\
    is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) ==>
    f IN M /\ g IN M
Proof
  rw[fagt_5_2_def, fagt_5_1_def] >> metis_tac[fagt_5_29_aux_po_M1]
QED

(* aux for 5.23: synthesis cube; pullback (12) makes the two faces through k pushouts *)
Theorem fagt_5_23_aux_5:
  !(C : ('o,'m) cat) M K0 C1 C2 E D D1 D2 H1 kk1 kk2 ef1 ef2 c1 c2 h d1 d2 g1 f2 k.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pullback C (K0,C1,C2,E) (ef2,ef1) (kk1,kk2) /\ ef1 IN M /\ ef2 IN M /\
    is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h) /\
    is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h) /\
    g1 IN M /\ f2 IN M /\
    is_pullback C (D,D1,D2,H1) (f2,g1) (d1,d2) /\ k IN C.hom K0 D /\
    C.comp K0 D D1 d1 k = C.comp K0 C1 D1 c1 kk1 /\
    C.comp K0 D D2 d2 k = C.comp K0 C2 D2 c2 kk2 ==>
    is_pushout C (K0,C1,D,D1) (kk1,k) (d1,c1) /\
    is_pushout C (K0,C2,D,D2) (kk2,k) (d2,c2)
Proof
  rpt gen_tac >> strip_tac >>
  `kk1 IN M /\ kk2 IN M /\ d1 IN M /\ d2 IN M` by metis_tac[fagt_5_23_aux_pb_M] >>
  qspecl_then [`C`,`M`,`D`,`D1`,`D2`,`H1`,`K0`,`C1`,`C2`,`E`,`d1`,`d2`,`f2`,`g1`,
               `kk1`,`kk2`,`ef2`,`ef1`,`k`,`c1`,`c2`,`h`]
    mp_tac (el 3 (CONJUNCTS fagt_4_26)) >>
  impl_tac
  >- (fs[fagt_2_16_def, fagt_2_22_def] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 5.23: analysis cube; pushouts (13), (14) make the square (12) a pullback *)
Theorem fagt_5_23_aux_6:
  !(C : ('o,'m) cat) M K0 C1 C2 E D D1 D2 H1 kk1 kk2 ef1 ef2 c1 c2 h d1 d2 g1 f2 k.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pullback C (K0,C1,C2,E) (ef2,ef1) (kk1,kk2) /\ ef1 IN M /\ ef2 IN M /\
    is_pushout C (C1,E,D1,H1) (ef1,c1) (g1,h) /\
    is_pushout C (C2,E,D2,H1) (ef2,c2) (f2,h) /\
    g1 IN M /\ f2 IN M /\
    is_pushout C (K0,C1,D,D1) (kk1,k) (d1,c1) /\
    is_pushout C (K0,C2,D,D2) (kk2,k) (d2,c2) /\
    C.comp D D1 H1 g1 d1 = C.comp D D2 H1 f2 d2 ==>
    is_pullback C (D,D1,D2,H1) (f2,g1) (d1,d2)
Proof
  rpt gen_tac >> strip_tac >>
  `kk1 IN M /\ kk2 IN M` by metis_tac[fagt_5_23_aux_pb_M] >>
  `d1 IN M /\ d2 IN M` by metis_tac[fagt_5_29_aux_po_M1] >>
  qspecl_then [`C`,`M`,`D`,`D1`,`D2`,`H1`,`K0`,`C1`,`C2`,`E`,`d1`,`d2`,`f2`,`g1`,
               `kk1`,`kk2`,`ef2`,`ef1`,`k`,`c1`,`c2`,`h`]
    mp_tac (el 3 (CONJUNCTS fagt_4_26)) >>
  impl_tac
  >- (fs[fagt_2_16_def, fagt_2_22_def] >> metis_tac[]) >>
  metis_tac[]
QED
