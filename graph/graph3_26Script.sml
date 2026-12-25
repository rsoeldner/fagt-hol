Theory graph3_26

Ancestors graph3_25u1 graph3_33u1 graph3_33 hlr5_23 hlr5_23a hlr5_21 hlr5_20 hlr5_4 hlr4_18 agraph11_11 graph2_2 graph2_1 catA_1 pred_set

(* aux for 3.26 *)
Theorem fagt_3_26_aux_1:
  epi_pairs (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) gcrit_E
Proof
  simp[fagt_5_23_aux_epi_pairs_def, gcrit_E_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[fagt_A_16_def, fagt_11_11_aux_1] >>
  rpt strip_tac >> gvs[Graphs_def] >>
  irule fagt_3_33_aux_6 >> metis_tac[]
QED

(* aux for 3.26 *)
Theorem fagt_3_26_aux_2:
  !TG. epi_pairs (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) tgcrit_E
Proof
  simp[fagt_5_23_aux_epi_pairs_def, tgcrit_E_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[fagt_A_16_def, fagt_11_11_aux_1] >>
  rpt strip_tac >> gvs[GraphsTG_def, fagt_2_6_mor_def, tgjs_def] >>
  irule fagt_3_33_aux_6 >> metis_tac[]
QED

(* over tag_cat C (ENCODING difference 10) *)
(* Thm 3.26 p54 l44 | deps: Constr 3.25-u1, Def 3.1, Def 3.2, Thm 4.6, Def 5.20, Def 5.21, Thm 5.23 | proof: book *)
Theorem fagt_3_26:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
    !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
      C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r.
      is_E_concurrent_constr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r) ==>
      (* 1: synthesis *)
      (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
         g_E_related (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
         ?D m k n f g.
           is_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) /\
           is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 2: analysis *)
      (!G D G' m k n f g.
         is_direct_trans (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) ==>
         ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
           g_E_related (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
           is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 3: bijective correspondence *)
      (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2
        D m k n f g D' m' k' n' f' g'.
         is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g) /\
         is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D' (m',k',n',f',g') ==>
         direct_trans_iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) K0 (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')) /\
      (!G D G' m k n f g
        D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2
        D1' H1' m1' k1' n1' f1' g1' D2' m2' k2' n2' f2' g2'.
         is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g) /\
         is_concurrency_corr (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M gcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1',H1') (m1',k1',n1',f1',g1') (D2',G') (m2',k2',n2',f2',g2')
           D (m,k,n,f,g) ==>
         E_related_seq_iso (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) (K1,R1) (L2,K2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2'))) /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('e,'v) graph). wf_graph TG ==>
    !L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2
      C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K0 R l r.
      is_E_concurrent_constr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
        (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
        (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r) ==>
      (* 1: synthesis *)
      (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
         tg_E_related TG (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
         ?D m k n f g.
           is_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) /\
           is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 2: analysis *)
      (!G D G' m k n f g.
         is_direct_trans (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) (L,K0,R,l,r) (G,D,G') (m,k,n,f,g) ==>
         ?D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2.
           tg_E_related TG (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
           is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
             (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
             (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
             (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
             D (m,k,n,f,g)) /\
      (* 3: bijective correspondence *)
      (!G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2
        D m k n f g D' m' k' n' f' g'.
         is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g) /\
         is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D' (m',k',n',f',g') ==>
         direct_trans_iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) K0 (G,D,G') (m,k,n,f,g) D' (m',k',n',f',g')) /\
      (!G D G' m k n f g
        D1 H1 m1 k1 n1 f1 g1 D2 m2 k2 n2 f2 g2
        D1' H1' m1' k1' n1' f1' g1' D2' m2' k2' n2' f2' g2'.
         is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           D (m,k,n,f,g) /\
         is_concurrency_corr (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) tgcrit_E
           (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
           (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K0,R,l,r)
           (G,D1',H1') (m1',k1',n1',f1',g1') (D2',G') (m2',k2',n2',f2',g2')
           D (m,k,n,f,g) ==>
         E_related_seq_iso (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (K1,R1) (L2,K2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2)
           (D1',H1') (m1',k1',n1',f1',g1') D2' (m2',k2',n2',f2',g2')))
Proof
  conj_tac >> rpt (disch_tac ORELSE gen_tac)
  >- (`is_category (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat))` by metis_tac[fagt_11_11_aux_3, fagt_2_12_c2] >>
      `is_ahs (tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat)) trg_M {(L1,K1,R1,l1,r1); (L2,K2,R2,l2,r2)}` by
        (simp[fagt_5_4_ahs_def, fagt_4_18_aux_G] >>
         fs[fagt_5_23_aux_constr_def, fagt_5_20_def] >> rw[] >> fs[]) >>
      REWRITE_TAC [fagt_3_25_u1_related_def] >>
      qspecl_then [`(tag_cat (Graphs : (('e,'e,'v,'v) gmor, ('e,'v) graph) cat))`,`trg_M`,`{(L1,K1,R1,l1,r1); (L2,K2,R2,l2,r2)}`] mp_tac fagt_5_23 >>
      disch_then (qspecl_then [`gcrit_E`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`E`,`e1`,`e2`,`C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`kk1`,`kk2`,`lC`,`rC`,`q1`,`q2`,`L`,`K0`,`R`,`l`,`r`] mp_tac) >>
      impl_tac >- simp[] >>
  disch_then (strip_assume_tac o SIMP_RULE std_ss [fagt_3_26_aux_1]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC)
  >> `is_category (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat))` by metis_tac[fagt_11_11_aux_3, fagt_2_12_c3] >>
  `is_ahs (tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat)) (trgtg_M TG) {(L1,K1,R1,l1,r1); (L2,K2,R2,l2,r2)}` by
    (simp[fagt_5_4_ahs_def, fagt_4_18_aux_TG] >>
     fs[fagt_5_23_aux_constr_def, fagt_5_20_def] >> rw[] >> fs[]) >>
  REWRITE_TAC [fagt_3_25_u1_trelated_def] >>
  qspecl_then [`(tag_cat (GraphsTG TG : (('e,'e,'v,'v) gmor, ('e,'v) graph # ('e,'e,'v,'v) gmor) cat))`,`trgtg_M TG`,`{(L1,K1,R1,l1,r1); (L2,K2,R2,l2,r2)}`] mp_tac fagt_5_23 >>
  disch_then (qspecl_then [`tgcrit_E`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`E`,`e1`,`e2`,`C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`kk1`,`kk2`,`lC`,`rC`,`q1`,`q2`,`L`,`K0`,`R`,`l`,`r`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o SIMP_RULE std_ss [fagt_3_26_aux_2]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
