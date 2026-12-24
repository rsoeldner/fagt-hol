Theory graph3_24

Ancestors hlr5_18 hlr5_15c1 hlr4_16 hlr4_11c1 graph3_22 graph3_2 graph3_1 graph2_2 graph2_1 pred_set

(* aux for 3.24: (Graphs, M) is an adhesive HLR category with M-compatible coproducts *)
Theorem fagt_3_24_aux_1:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !M. (!A B f. wf_graph A /\ wf_graph B /\ is_gmor A B f ==>
               (f IN M <=> gmor_inj A B f)) ==>
      is_adhesive_hlr_category
        (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M /\
      has_M_compatible_coproducts
        (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M
Proof
  strip_tac >> gen_tac >> strip_tac >>
  strip_assume_tac (UNDISCH (CONJUNCT1 fagt_4_16)) >>
  `is_category (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)` by
    MATCH_ACCEPT_TAC fagt_2_12_c2 >>
  conj_tac
  >- (irule fagt_4_11_c1 >> simp[] >> rpt strip_tac >>
      `wf_graph A /\ wf_graph B /\ is_gmor A B f` by fs[Graphs_def] >>
      metis_tac[])
  >- (mp_tac (CONJUNCT1 (CONJUNCT2 fagt_5_15_c1)) >> impl_tac >- simp[] >>
      disch_then (qspec_then `M` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> simp[])
QED

(* aux for 3.24: (GraphsTG, M) is an adhesive HLR category with M-compatible coproducts *)
Theorem fagt_3_24_aux_2:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('e,'v) graph) M.
    wf_graph TG /\
    (!A tA B tB f. wf_graph A /\ is_typed_graph TG A tA /\
                   wf_graph B /\ is_typed_graph TG B tB /\
                   is_typed_gmor TG A tA B tB f ==>
                   (f IN M <=> gmor_inj A B f)) ==>
    is_adhesive_hlr_category
      (GraphsTG TG : (('e,'e,'v,'v) gmor,
                      ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M /\
    has_M_compatible_coproducts
      (GraphsTG TG : (('e,'e,'v,'v) gmor,
                      ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  strip_assume_tac (UNDISCH (CONJUNCT2 fagt_4_16)) >>
  first_x_assum (qspec_then `TG` strip_assume_tac) >> gvs[] >>
  `is_category (GraphsTG TG : (('e,'e,'v,'v) gmor,
                               ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)` by
    MATCH_ACCEPT_TAC fagt_2_12_c3 >>
  conj_tac
  >- (irule fagt_4_11_c1 >> simp[] >> rpt gen_tac >>
      Cases_on `A` >> Cases_on `B` >> rw[GraphsTG_def] >> metis_tac[])
  >- (mp_tac (CONJUNCT2 (CONJUNCT2 fagt_5_15_c1)) >> impl_tac >- simp[] >>
      disch_then (qspecl_then [`TG`,`M`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp[])
QED

(* Thm 3.24 p53 l3 | deps: Def 3.1, Def 3.2, Def 3.4, Def 3.15, Def 3.22, Thm 3.20, Thm 4.6, Def 5.14, Def 5.16, Thm 5.18 | proof: book *)
Theorem fagt_3_24:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !M. (!A B f. wf_graph A /\ wf_graph B /\ is_gmor A B f ==>
                (f IN M <=> gmor_inj A B f)) ==>
    (* 1: synthesis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
          (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
          (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
             ?D m k n d e.
               is_parallel_direct_trans (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                 (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
                 (m,k,n,d,e) /\
               par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                 (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
       (* 2: analysis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
          is_parallel_direct_trans (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
          (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
             par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
               (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
          (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
               (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
             par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
               (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
       (* 3: bijective correspondence *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
          is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          is_parallel_direct_trans (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
          par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_parallel_direct_trans (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
            (m',k',n',d',e') /\
          par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
          m' = m /\ n' = n /\
          ?i j. iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) D D' i /\ iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) G' G' j /\
                (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp K0 D D' i k = k' /\ (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D D' G d' i = d /\
                (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D G' G' j e = (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D D' G' e' i /\
                (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp R G' G' j n = n) /\
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
          D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
          E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
          is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_sequential_independent (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
          par_seq_corr (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
          ?a b c e.
            iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) D1 E1 a /\ iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) H1 J1 b /\ iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) D2 E2 c /\ iso (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat) G' G' e /\
            m1' = m1 /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp K1 D1 E1 a k1 = k1' /\ (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D1 E1 G f1' a = f1 /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D1 H1 J1 b g1 = (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D1 E1 J1 g1' a /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp R1 H1 J1 b n1 = n1' /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp L2 H1 J1 b m2 = m2' /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp K2 D2 E2 c k2 = k2' /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D2 E2 J1 f2' c = (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D2 H1 J1 b f2 /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D2 G' G' e g2 = (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp D2 E2 G' g2' c /\
            (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat).comp R2 G' G' e n2 = n2')
   ) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph) M.
     wf_graph TG /\
     (!A tA B tB f. wf_graph A /\ is_typed_graph TG A tA /\
                    wf_graph B /\ is_typed_graph TG B tB /\
                    is_typed_gmor TG A tA B tB f ==>
                    (f IN M <=> gmor_inj A B f)) ==>
    (* 1: synthesis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
          (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
          (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
             is_parallel_production (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
             ?D m k n d e.
               is_parallel_direct_trans (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
                 (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
                 (m,k,n,d,e) /\
               par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
                 (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
       (* 2: analysis *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
          is_parallel_direct_trans (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
          (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
               (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
             par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
               (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
          (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
             is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
               (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
             par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
               (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
       (* 3: bijective correspondence *)
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
          iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
          m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
          is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          is_parallel_direct_trans (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
          par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_parallel_direct_trans (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
            (m',k',n',d',e') /\
          par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
          m' = m /\ n' = n /\
          ?i j. iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) D D' i /\ iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) G' G' j /\
                (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp K0 D D' i k = k' /\ (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D D' G d' i = d /\
                (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D G' G' j e = (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D D' G' e' i /\
                (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp R G' G' j n = n) /\
       (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
          D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
          E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
          is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
          is_sequential_independent (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
          par_seq_corr (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
          ?a b c e.
            iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) D1 E1 a /\ iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) H1 J1 b /\ iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) D2 E2 c /\ iso (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat) G' G' e /\
            m1' = m1 /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp K1 D1 E1 a k1 = k1' /\ (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D1 E1 G f1' a = f1 /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D1 H1 J1 b g1 = (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D1 E1 J1 g1' a /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp R1 H1 J1 b n1 = n1' /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp L2 H1 J1 b m2 = m2' /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp K2 D2 E2 c k2 = k2' /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D2 E2 J1 f2' c = (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D2 H1 J1 b f2 /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D2 G' G' e g2 = (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp D2 E2 G' g2' c /\
            (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat).comp R2 G' G' e n2 = n2')
   )
Proof
  conj_tac
  >- (strip_tac >> gen_tac >> strip_tac >>
      drule_all fagt_3_24_aux_1 >> strip_tac >>
      mp_tac (ISPECL [``(Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)``, ``(M : ('e,'e,'v,'v) gmor set)``] fagt_5_18) >>
      impl_tac >- (simp[] >> MATCH_ACCEPT_TAC fagt_2_12_c2) >>
      simp[])
  >- (strip_tac >> rpt gen_tac >> strip_tac >>
      mp_tac (UNDISCH fagt_3_24_aux_2) >>
      disch_then (qspecl_then [`TG`,`M`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      mp_tac (ISPECL [``(GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)``, ``(M : ('e,'e,'v,'v) gmor set)``] fagt_5_18) >>
      impl_tac >- (simp[] >> MATCH_ACCEPT_TAC fagt_2_12_c3) >>
      simp[])
QED
