Theory agraph9_26

Ancestors agraph9_25 agraph9_24 agraph9_5c1 agraph9_19u1 agraph11_11 agraph11_5 agraph11_3 agraph9_4 agraph9_1 hlr5_23 hlr5_21 hlr5_20 hlr5_4 catA_1b catA_1 pred_set

(* Thm 9.26 p203 l21 | deps: Thm 11.14, Thm 11.11, Thm 5.23, Def 5.20, Def 5.21, Def 9.24, Def 9.25, Def 9.1, Def 9.2, Def 9.4, Def A.16 | proof: book *)
Theorem fagt_9_26:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) P.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_gts DSIG Sd zc TG P ==>
    !E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
      C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r.
      (L1,K1,R1,l1,r1) IN (c95_prods DSIG Sd zc TG P) /\ (L2,K2,R2,l2,r2) IN (c95_prods DSIG Sd zc TG P) /\
      is_E_concurrent_constr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) ==>
      (* 1: synthesis *)
      (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
         is_E_related_AGraphs_ATG DSIG Sd zc TG E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
         ?D m k n f g.
           is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) (L,K,R,l,r) (G,D,G') (m,k,n,f,g) /\
           is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 2: analysis *)
      (!G D G' m k n f g.
         is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) (L,K,R,l,r) (G,D,G') (m,k,n,f,g) ==>
         ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
           is_E_related_AGraphs_ATG DSIG Sd zc TG E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
           is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 3: bijective correspondence *)
      (epi_pairs (AGraphs_ATG DSIG Sd zc TG) E' ==>
       (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2
         D m k n f g D' m' k' n' f' g'.
          is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
            (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
            (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
            D (m,k,n,f,g) /\
          is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
            (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
            (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
            D' (m',k',n',f',g') ==>
          direct_trans_iso (AGraphs_ATG DSIG Sd zc TG) K (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')) /\
       (!G D G' m k n f g
         D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2
         D1' H1' m1' k1' n1' f1' g1' D2' m2' k2' n2' f2' g2'.
          is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
            (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
            (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
            D (m,k,n,f,g) /\
          is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) E'
            (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
            (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
            (G,D1',H1') (m1',k1',n1',f1',g1') (D2',G') (m2',k2',n2',f2',g2')
            D (m,k,n,f,g) ==>
          E_related_seq_iso (AGraphs_ATG DSIG Sd zc TG) (K1,R1) (L2,K2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
            (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2')))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_ahs (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P)` by
    (mp_tac (Q.SPECL [`DSIG`,`Sd`,`zc`,`TG`,`P`] fagt_9_5_c1) >>
     asm_rewrite_tac[] >> strip_tac) >>
  REWRITE_TAC [fagt_9_25_related_def] >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`ag919_M DSIG Sd zc TG`,`c95_prods DSIG Sd zc TG P`] mp_tac fagt_5_23 >>
  disch_then irule >> asm_rewrite_tac[]
QED
