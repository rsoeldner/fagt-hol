Theory hlr5_23

Ancestors hlr5_23d hlr5_23c hlr5_23b hlr5_23a hlr5_29 hlr5_21 hlr5_20 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* Thm 5.23 p119 l27 | deps: Def 5.1, Def 5.2, Def 5.4, Def 5.20, Def 5.21, Thm 4.26, Lem A.21, Def A.16, Def A.17, Def A.22, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_5_23:
  !(C : ('o,'m) cat) M P E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
    C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r.
    is_category C /\ is_ahs C M P /\
    (L1,K1,R1,l1,r1) IN P /\ (L2,K2,R2,l2,r2) IN P /\
    is_E_concurrent_constr C M E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) ==>
    (* 1: synthesis *)
    (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
       is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
       ?D m k n f g.
         is_direct_trans C M (L,K,R,l,r) (G,D,G') (m,k,n,f,g) /\
         is_concurrency_corr C M E'
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g)) /\
    (* 2: analysis *)
    (!G D G' m k n f g.
       is_direct_trans C M (L,K,R,l,r) (G,D,G') (m,k,n,f,g) ==>
       ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
         is_E_related C M E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
         is_concurrency_corr C M E'
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g)) /\
    (* 3: bijective correspondence *)
    (epi_pairs C E' ==>
     (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2
       D m k n f g D' m' k' n' f' g'.
        is_concurrency_corr C M E'
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
          (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
          (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
          D (m,k,n,f,g) /\
        is_concurrency_corr C M E'
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
          (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
          (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
          D' (m',k',n',f',g') ==>
        direct_trans_iso C K (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')) /\
     (!G D G' m k n f g
       D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2
       D1' H1' m1' k1' n1' f1' g1' D2' m2' k2' n2' f2' g2'.
        is_concurrency_corr C M E'
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
          (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
          (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
          D (m,k,n,f,g) /\
        is_concurrency_corr C M E'
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
          (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
          (G,D1',H1') (m1',k1',n1',f1',g1') (D2',G') (m2',k2',n2',f2',g2')
          D (m,k,n,f,g) ==>
        E_related_seq_iso C (K1,R1) (L2,K2)
          (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
          (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2')))
Proof
  rpt gen_tac >> strip_tac >>
  `is_weak_adhesive_hlr_category C M` by
    (fs[fagt_5_4_ahs_def] >> metis_tac[fagt_5_29_aux_adh_weak]) >>
  rpt conj_tac
  >- (rpt strip_tac >> drule_all fagt_5_23_aux_9 >> metis_tac[])
  >- (rpt strip_tac >> drule_all fagt_5_23_aux_10 >> strip_tac >>
      drule fagt_5_23_aux_2 >> metis_tac[])
  >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D' _` (fn t2 =>
      qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D _` (fn t1 =>
      qpat_assum `epi_pairs C E'` (fn t3 =>
      qpat_assum `is_weak_adhesive_hlr_category C M` (fn t4 =>
      qpat_assum `is_category C` (fn t5 =>
        ACCEPT_TAC (MATCH_MP fagt_5_23_aux_11 (LIST_CONJ [t5,t4,t3,t1,t2]))))))))
  >> rpt strip_tac >>
  qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ (G,D1',H1') _ _ _ _ _` (fn t2 =>
  qpat_x_assum `is_concurrency_corr _ _ _ _ _ _ _ _ _ _ _ (G,D1,H1) _ _ _ _ _` (fn t1 =>
  qpat_assum `is_weak_adhesive_hlr_category C M` (fn t4 =>
  qpat_assum `is_category C` (fn t5 =>
    ACCEPT_TAC (MATCH_MP fagt_5_23_aux_12 (LIST_CONJ [t5,t4,t1,t2]))))))
QED
