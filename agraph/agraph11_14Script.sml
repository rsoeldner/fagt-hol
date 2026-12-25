Theory agraph11_14

Ancestors agraph11_17 agraph11_16 agraph11_15 agraph11_11 agraph11_5 agraph11_3 agraph9_5c1 agraph9_19u1 agraph9_4 agraph9_1 agraph8_10 agraph8_8 hlr6_28 hlr6_24 hlr6_22 hlr6_19u1 hlr6_16 hlr6_14 hlr6_12 hlr6_6u1 hlr6_4 hlr6_1 hlr5_29 hlr5_27 hlr5_25 hlr5_23 hlr5_18 hlr5_16 hlr5_14 hlr5_12 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set list

(* Thm 11.14 p232 l31 | deps: Thm 5.12, Thm 5.18, Thm 5.23, Fact 5.29, Thm 6.14, Thm 6.16, Lem 6.22, Thm 6.28, Thm 11.11, Lem 11.15, Lem 11.16, Lem 11.17, Thm 11.3, Def 9.4 | proof: book *)
Theorem fagt_11_14:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) P.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_gts DSIG Sd zc TG P ==>
    (((!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 H2
         m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
           is_parallel_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
           ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
             is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L2,K2,R2,l2,r2)
               (H1,D2',G') (m2',k2',n2',f2',g2') /\
             is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1)
               (H2,D1',G') (m1',k1',n1',f1',g1') /\
             is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') /\
             is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
               (G,D2,H2) (m2,k2,n2,f2,g2) (D1',G') (m1',k1',n1',f1',g1')) /\
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2' G'
         m1 k1 n1 f1 g1 m2' k2' n2' f2' g2'.
           is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') ==>
           ?H2 D2 D1' m1' k1' n1' f1' g1' m2 k2 n2 f2 g2.
             is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L2,K2,R2,l2,r2)
               (G,D2,H2) (m2,k2,n2,f2,g2) /\
             is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1)
               (H2,D1',G') (m1',k1',n1',f1',g1') /\
             is_parallel_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)))) /\
    ((?io : 'o -> 's. !x y. x IN sig_ops DSIG /\ y IN sig_ops DSIG /\
                            io x = io y ==> x = y) ==>
    (
    (* 1: synthesis *)
        (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
           m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
           is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
           (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
              is_parallel_production (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
           (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
              is_parallel_production (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
              ?D m k n d e.
                is_parallel_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                  (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
                  (m,k,n,d,e) /\
                par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                  (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
        (* 2: analysis *)
        (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
           iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
           is_parallel_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
           (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
              is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
              par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
           (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
              is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
                (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
              par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
                (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
        (* 3: bijective correspondence *)
        (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
           iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
           m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
           is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
           is_parallel_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
           par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
             (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
           is_parallel_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
             (m',k',n',d',e') /\
           par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
             (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
           m' = m /\ n' = n /\
           ?i j. iso (AGraphs_ATG DSIG Sd zc TG) D D' i /\ iso (AGraphs_ATG DSIG Sd zc TG) G' G' j /\
                 (AGraphs_ATG DSIG Sd zc TG).comp K0 D D' i k = k' /\ (AGraphs_ATG DSIG Sd zc TG).comp D D' G d' i = d /\
                 (AGraphs_ATG DSIG Sd zc TG).comp D G' G' j e = (AGraphs_ATG DSIG Sd zc TG).comp D D' G' e' i /\
                 (AGraphs_ATG DSIG Sd zc TG).comp R G' G' j n = n) /\
        (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
           D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
           E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
           is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
           par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
             (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
           is_sequential_independent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
             (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
           par_seq_corr (AGraphs_ATG DSIG Sd zc TG) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
             (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
           ?a b c e.
             iso (AGraphs_ATG DSIG Sd zc TG) D1 E1 a /\ iso (AGraphs_ATG DSIG Sd zc TG) H1 J1 b /\ iso (AGraphs_ATG DSIG Sd zc TG) D2 E2 c /\ iso (AGraphs_ATG DSIG Sd zc TG) G' G' e /\
             m1' = m1 /\
             (AGraphs_ATG DSIG Sd zc TG).comp K1 D1 E1 a k1 = k1' /\ (AGraphs_ATG DSIG Sd zc TG).comp D1 E1 G f1' a = f1 /\
             (AGraphs_ATG DSIG Sd zc TG).comp D1 H1 J1 b g1 = (AGraphs_ATG DSIG Sd zc TG).comp D1 E1 J1 g1' a /\
             (AGraphs_ATG DSIG Sd zc TG).comp R1 H1 J1 b n1 = n1' /\
             (AGraphs_ATG DSIG Sd zc TG).comp L2 H1 J1 b m2 = m2' /\
             (AGraphs_ATG DSIG Sd zc TG).comp K2 D2 E2 c k2 = k2' /\
             (AGraphs_ATG DSIG Sd zc TG).comp D2 E2 J1 f2' c = (AGraphs_ATG DSIG Sd zc TG).comp D2 H1 J1 b f2 /\
             (AGraphs_ATG DSIG Sd zc TG).comp D2 G' G' e g2 = (AGraphs_ATG DSIG Sd zc TG).comp D2 E2 G' g2' c /\
             (AGraphs_ATG DSIG Sd zc TG).comp R2 G' G' e n2 = n2'))) /\
    (!E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
        C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r.
        (L1,K1,R1,l1,r1) IN (c95_prods DSIG Sd zc TG P) /\ (L2,K2,R2,l2,r2) IN (c95_prods DSIG Sd zc TG P) /\
        is_E_concurrent_constr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
          (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) ==>
        (* 1: synthesis *)
        (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
           is_E_related (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
           ?D m k n f g.
             is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L,K,R,l,r) (G,D,G') (m,k,n,f,g) /\
             is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
               (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
               (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
               D (m,k,n,f,g)) /\
        (* 2: analysis *)
        (!G D G' m k n f g.
           is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L,K,R,l,r) (G,D,G') (m,k,n,f,g) ==>
           ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
             is_E_related (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
             is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
               (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
               (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
               D (m,k,n,f,g)) /\
        (* 3: bijective correspondence *)
        (epi_pairs (AGraphs_ATG DSIG Sd zc TG) E' ==>
         (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2
           D m k n f g D' m' k' n' f' g'.
            is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
              (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
              (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
              (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
              D (m,k,n,f,g) /\
            is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
              (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
              (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
              (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
              D' (m',k',n',f',g') ==>
            direct_trans_iso (AGraphs_ATG DSIG Sd zc TG) K (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')) /\
         (!G D G' m k n f g
           D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2
           D1' H1' m1' k1' n1' f1' g1' D2' m2' k2' n2' f2' g2'.
            is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
              (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
              (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
              (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
              D (m,k,n,f,g) /\
            is_concurrency_corr (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E'
              (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
              (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r)
              (G,D1',H1') (m1',k1',n1',f1',g1') (D2',G') (m2',k2',n2',f2',g2')
              D (m,k,n,f,g) ==>
            E_related_seq_iso (AGraphs_ATG DSIG Sd zc TG) (K1,R1) (L2,K2)
              (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
              (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2')))) /\
    (!E' Mp
        L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
        G D1 H1 D2 G'
        m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
        has_pair_factorization (AGraphs_ATG DSIG Sd zc TG) E' Mp /\
        has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp /\
        is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L1,K1,R1,l1,r1) (G,D1,H1)
          (m1,k1,n1,f1,g1) /\
        is_direct_trans (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (L2,K2,R2,l2,r2) (H1,D2,G')
          (m2,k2,n2,f2,g2) ==>
        ?E e1 e2.
          is_E_dependency (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            E e1 e2 /\
          is_E_related (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            E e1 e2 (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G')
            (m2,k2,n2,f2,g2)) /\
    (!ts G0 D Gn d0 dn G0' k0.
        is_consistent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) ts G0 D Gn d0 dn G0' k0 ==>
        ?Gn' kn. is_extension_diagram (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (MAP FST ts) G0 G0' k0 Gn Gn' kn) /\
    (!M' ts G0 D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
        po_closed_along_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) M' /\ pb_closed_along_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) M' /\
        is_extension_over (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) ts G0 D Gn d0 dn G0' k0 Gn' kn /\
        is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) G0 G0' k0 B Cc b0 u c0 /\ k0 IN M' ==>
        derived_span (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) ts G0 D Gn d0 dn /\
        is_extension_diagram (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (MAP FST ts) G0 G0' k0 Gn Gn' kn /\
        is_consistent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) ts G0 D Gn d0 dn G0' k0 /\
        ?b D' h l' r' c cn.
          b IN (AGraphs_ATG DSIG Sd zc TG).hom B D /\ b IN (agraphs_atg_M DSIG Sd zc TG) /\ (AGraphs_ATG DSIG Sd zc TG).comp B D G0 d0 b = b0 /\
          is_pushout (AGraphs_ATG DSIG Sd zc TG) (D,G0,D',G0') (d0,h) (l',k0) /\
          is_pushout (AGraphs_ATG DSIG Sd zc TG) (D,Gn,D',Gn') (dn,h) (r',kn) /\
          h IN M' /\ kn IN M' /\
          is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) D D' h B Cc b u c /\
          is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Gn Gn' kn B Cc ((AGraphs_ATG DSIG Sd zc TG).comp B D Gn dn b) u cn) /\
    (!E' M'
        L1 K1 R1 l1 r1 L2 K2 R2 l2 r2
        G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
        has_pair_factorization (AGraphs_ATG DSIG Sd zc TG) E' M' /\
        has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) M' /\
        is_parallel_dependent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)
          (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
          (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
        ?K0 o1 o2 m N1 P1 N2 P2 t1 u1 v1 w1 z1 t2 u2 v2 w2 z2.
          is_parallel_dependent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)
            (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (K0,N1,P1) (o1,t1,u1,v1,w1)
            (N2,P2) (o2,t2,u2,v2,w2) /\
          (o1,o2) IN E' /\
          m IN (AGraphs_ATG DSIG Sd zc TG).hom K0 G /\ m IN M' /\
          (AGraphs_ATG DSIG Sd zc TG).comp L1 K0 G m o1 = m1 /\
          (AGraphs_ATG DSIG Sd zc TG).comp L2 K0 G m o2 = m2 /\
          is_extension_diagram (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) [(L1,K1,R1,l1,r1)] K0 G m P1 H1 z1 /\
          is_extension_diagram (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) [(L2,K2,R2,l2,r2)] K0 G m P2 H2 z2) /\
    (!E' M'.
        has_pair_factorization (AGraphs_ATG DSIG Sd zc TG) E' M' /\
        mprime_closed_along_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) M' /\
        has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) M' /\
        (!p1 p2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
           p1 IN (c95_prods DSIG Sd zc TG P) /\ p2 IN (c95_prods DSIG Sd zc TG P) /\
           is_critical_pair (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P) E' M' p1 p2 (K,D1,P1)
             (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) ==>
           is_strictly_confluent_pair (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P) E' M' p1 p2 (K,D1,P1)
             (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2)) ==>
        is_locally_confluent (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P))
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)` by
    metis_tac[fagt_5_12_aux_adh_weak] >>
  `is_ahs (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P)` by
    (mp_tac (Q.SPECL [`DSIG`,`Sd`,`zc`,`TG`,`P`] fagt_9_5_c1) >>
     asm_rewrite_tac[fagt_11_5_ag_def] >> strip_tac) >>
  `!A A' f. A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ A' IN (AGraphs_ATG DSIG Sd zc TG).obj /\ f IN (AGraphs_ATG DSIG Sd zc TG).hom A A' ==>
            ?B Cc b u c. is_initial_pushout (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) A A' f B Cc b u c` by
    (rpt strip_tac >> irule (CONJUNCT2 fagt_11_17) >> asm_rewrite_tac[]) >>
  conj_tac
  (* 1 *)
  >- (conj_tac
      >- (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`] mp_tac (CONJUNCT1 fagt_5_12) >> asm_rewrite_tac[])
      >> (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`] mp_tac (CONJUNCT2 fagt_5_12) >> asm_rewrite_tac[])) >>
  conj_tac
  (* 2 *)
  >- (strip_tac >>
      `has_M_compatible_coproducts (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG)` by
        (irule (CONJUNCT2 fagt_11_15) >> asm_rewrite_tac[] >> metis_tac[]) >>
      (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`] mp_tac fagt_5_18 >> asm_rewrite_tac[])) >>
  conj_tac
  (* 3 *)
  >- (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`,`c95_prods DSIG Sd zc TG P`] mp_tac fagt_5_23 >> asm_rewrite_tac[]) >>
  conj_tac
  (* 4 *)
  >- (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`] mp_tac fagt_5_29 >> asm_rewrite_tac[]) >>
  conj_tac
  (* 5 *)
  >- (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`] mp_tac fagt_6_14 >> asm_rewrite_tac[]) >>
  conj_tac
  (* 6 *)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`,`M'`,`ts`,`G0`,`D`,`Gn`,`d0`,`dn`,`G0'`,`k0`,`Gn'`,`kn`,
                   `B`,`Cc`,`b0`,`u`,`c0`] mp_tac fagt_6_16 >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      disch_then ACCEPT_TAC) >>
  conj_tac
  (* 7 *)
  >- (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`,`c95_prods DSIG Sd zc TG P`] mp_tac fagt_6_22 >> asm_rewrite_tac[]) >>
  (* 8 *)
  rpt gen_tac >> strip_tac >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`,`c95_prods DSIG Sd zc TG P`,`E'`,`M'`] mp_tac fagt_6_28 >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
