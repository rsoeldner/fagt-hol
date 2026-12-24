Theory graph3_24

Ancestors hlr4_18 agraph11_11 hlr5_18 hlr5_15c1 hlr4_16 hlr4_11c1 graph3_22 graph3_2 graph3_1 graph2_2 graph2_1 pred_set

(* aux for 3.24: (tag Graphs, injective) is adhesive HLR with M-compatible coproducts *)
Theorem fagt_3_24_aux_1:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category
    (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M /\
  has_M_compatible_coproducts
    (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M
Proof
  simp[fagt_4_18_aux_G, fagt_5_15_c1]
QED

(* aux for 3.24: (tag GraphsTG, injective) is adhesive HLR with M-compatible coproducts *)
Theorem fagt_3_24_aux_2:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('e,'v) graph). wf_graph TG ==>
    is_adhesive_hlr_category
      (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) /\
    has_M_compatible_coproducts
      (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG)
Proof
  simp[fagt_4_18_aux_TG, fagt_5_15_c1]
QED

(* over tag_cat C (ENCODING difference 10) *)
(* Thm 3.24 p53 l3 | deps: Def 3.1, Def 3.2, Def 3.4, Def 3.15, Def 3.22, Thm 3.20, Thm 4.6, Def 5.14, Def 5.16, Thm 5.18 | proof: book *)
Theorem fagt_3_24:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
    (* 1: synthesis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
          (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
          (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
             ?D m k n d e.
               is_parallel_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                 (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
                 (m,k,n,d,e) /\
               par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                 (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
       (* 2: analysis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
          is_parallel_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
          (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
             par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
               (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
          (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
               (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
             par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
               (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
       (* 3: bijective correspondence *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
          is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          is_parallel_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
          par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_parallel_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
            (m',k',n',d',e') /\
          par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
          m' = m /\ n' = n /\
          ?i j. iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) D D' i /\ iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) G' G' j /\
                (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp K0 D D' i k = k' /\ (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D D' G d' i = d /\
                (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D G' G' j e = (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D D' G' e' i /\
                (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp R G' G' j n = n) /\
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
          D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
          E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
          is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_sequential_independent (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
          par_seq_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
          ?a b c e.
            iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) D1 E1 a /\ iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) H1 J1 b /\ iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) D2 E2 c /\ iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) G' G' e /\
            m1' = m1 /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp K1 D1 E1 a k1 = k1' /\ (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D1 E1 G f1' a = f1 /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D1 H1 J1 b g1 = (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D1 E1 J1 g1' a /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp R1 H1 J1 b n1 = n1' /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp L2 H1 J1 b m2 = m2' /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp K2 D2 E2 c k2 = k2' /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D2 E2 J1 f2' c = (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D2 H1 J1 b f2 /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D2 G' G' e g2 = (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp D2 E2 G' g2' c /\
            (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)).comp R2 G' G' e n2 = n2')
   ) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph). wf_graph TG ==>
    (* 1: synthesis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
          (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
          (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
             ?D m k n d e.
               is_parallel_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                 (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
                 (m,k,n,d,e) /\
               par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                 (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
       (* 2: analysis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
          is_parallel_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
          (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
             par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
               (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
          (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
               (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
             par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
               (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
       (* 3: bijective correspondence *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
          is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          is_parallel_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
          par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_parallel_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
            (m',k',n',d',e') /\
          par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
          m' = m /\ n' = n /\
          ?i j. iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) D D' i /\ iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) G' G' j /\
                (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp K0 D D' i k = k' /\ (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D D' G d' i = d /\
                (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D G' G' j e = (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D D' G' e' i /\
                (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp R G' G' j n = n) /\
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
          D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
          E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
          is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_sequential_independent (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
          par_seq_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
          ?a b c e.
            iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) D1 E1 a /\ iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) H1 J1 b /\ iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) D2 E2 c /\ iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) G' G' e /\
            m1' = m1 /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp K1 D1 E1 a k1 = k1' /\ (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D1 E1 G f1' a = f1 /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D1 H1 J1 b g1 = (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D1 E1 J1 g1' a /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp R1 H1 J1 b n1 = n1' /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp L2 H1 J1 b m2 = m2' /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp K2 D2 E2 c k2 = k2' /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D2 E2 J1 f2' c = (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D2 H1 J1 b f2 /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D2 G' G' e g2 = (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp D2 E2 G' g2' c /\
            (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)).comp R2 G' G' e n2 = n2')
   )
Proof
  conj_tac
  >- (strip_tac >> match_mp_tac fagt_5_18 >>
      simp[fagt_11_11_aux_3, fagt_2_12_c2, fagt_3_24_aux_1])
  >> strip_tac >> gen_tac >> strip_tac >> match_mp_tac fagt_5_18 >>
  simp[fagt_11_11_aux_3, fagt_2_12_c3, fagt_3_24_aux_2]
QED
