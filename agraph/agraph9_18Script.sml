Theory agraph9_18

Ancestors agraph11_15 agraph11_11 agraph11_5 agraph11_3 agraph10_14 agraph9_16 agraph9_12 agraph9_2 agraph9_1 agraph4_11c8 agraph8_10 agraph8_8 hlr5_18 hlr5_16 hlr5_14 hlr5_9 hlr5_2 hlr5_1 hlr4_4 catA_1b catA_1 pred_set

(* aux for 9.18: a typed attributed production as a production of AGraphs_ATG *)
Definition atg_prod_def:
  atg_prod (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) =
    (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
     (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
End

(* aux for 9.18: AGraphs_ATG with its class M is an adhesive HLR category with M-compatible coproducts *)
Theorem fagt_9_18_aux_adh:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph).
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (?io : 'o -> 's. !x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    is_category (AGraphs_ATG SIG Sd zc TG) /\
    is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) /\
    has_M_compatible_coproducts (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
Proof
  rpt strip_tac
  >- metis_tac[fagt_11_3_aux_cat]
  >- (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[])
  >> irule (CONJUNCT2 fagt_11_15) >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 9.18: sequential independence of typed attributed steps is that of AGraphs_ATG *)
Theorem fagt_9_18_aux_seq:
  !SIG Sd zc TG Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 G' n2 g2.
    attr_seq_indep SIG Sd zc TG
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,G',n2,g2) ==>
    is_sequential_independent (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1))
      (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
      (G,D1,H1) ((((GL1,Alg1),tL1),(m1,G)),k1,(((GR1,Alg1),tR1),(n1,H1)),f1,g1)
      (D2,G') ((((GL2,Alg2),tL2),(m2,H1)),k2,(((GR2,Alg2),tR2),(n2,G')),f2,g2)
Proof
  rw[fagt_9_12_seq_def, fagt_5_9_def, atg_prod_def, fagt_11_11_aux_33] >>
  imp_res_tac fagt_10_14_aux_step >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 9.18: and back, with the matches read off their tags *)
Theorem fagt_9_18_aux_seq_back:
  !SIG Sd zc TG Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2
    G m1 D1 k1 f1 H1 n1 g1 m2 D2 k2 f2 G' n2 g2.
    is_typed_attr_production SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
    is_typed_attr_production SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 /\
    is_sequential_independent (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1))
      (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    attr_seq_indep SIG Sd zc TG
      (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
      G (FST (SND m1),D1,k1,f1,H1,FST (SND n1),g1) (FST (SND m2),D2,k2,f2,G',FST (SND n2),g2) /\
    m1 = (((GL1,Alg1),tL1),(FST (SND m1),G)) /\ n1 = (((GR1,Alg1),tR1),(FST (SND n1),H1)) /\
    m2 = (((GL2,Alg2),tL2),(FST (SND m2),H1)) /\ n2 = (((GR2,Alg2),tR2),(FST (SND n2),G'))
Proof
  rpt gen_tac >>
  REWRITE_TAC [fagt_5_9_def, atg_prod_def, fagt_11_11_aux_33] >> strip_tac >>
  imp_res_tac fagt_10_14_aux_back >>
  `m1 = (((GL1,Alg1),tL1),(FST (SND m1),G)) /\ n1 = (((GR1,Alg1),tR1),(FST (SND n1),H1)) /\
   m2 = (((GL2,Alg2),tL2),(FST (SND m2),H1)) /\ n2 = (((GR2,Alg2),tR2),(FST (SND n2),G'))` by
    (fs[fagt_5_2_def] >> metis_tac[fagt_10_14_aux_tag]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  REWRITE_TAC [fagt_9_12_seq_def] >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`i`,`j`] >>
  qpat_x_assum `n1 = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `m2 = _` (SUBST1_TAC o SYM) >>
  asm_rewrite_tac[]
QED

(* Thm 9.18 p193 l37 | deps: Def 9.2, Def 9.12, Def 9.16, 9.17-u1, Thm 11.14, Thm 5.18, Thm 11.11, Lem 11.15, Thm 3.24 | proof: book *)
Theorem fagt_9_18:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph)
    Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (?io : 'o -> 's. !x y. x IN sig_ops SIG /\ y IN sig_ops SIG /\ io x = io y ==> x = y) /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_production SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1 /\
    is_typed_attr_production SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2 ==>
    (* 1: synthesis *)
    (!G D1 H1 D2 G' m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       attr_seq_indep SIG Sd zc TG (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,G',n2,g2) ==>
       (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
          is_parallel_attr_production SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
       (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
          is_parallel_attr_production SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
          ?D m k n d e.
            is_parallel_attr_direct_trans SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
            par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m,n) (D1,H1,D2) ((((GL1,Alg1),tL1),(m1,G)),(((GR1,Alg1),tR1),(n1,H1)),f1,g1) ((((GL2,Alg2),tL2),(m2,H1)),(((GR2,Alg2),tR2),(n2,G')),f2,g2))) /\
    (* 2: analysis *)
    (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
       is_parallel_attr_direct_trans SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
       (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          attr_seq_indep SIG Sd zc TG (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,G',n2,g2) /\
          par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m,n) (D1,H1,D2) ((((GL1,Alg1),tL1),(m1,G)),(((GR1,Alg1),tR1),(n1,H1)),f1,g1) ((((GL2,Alg2),tL2),(m2,H1)),(((GR2,Alg2),tR2),(n2,G')),f2,g2)) /\
       (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          attr_seq_indep SIG Sd zc TG (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2) (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)
          G (m2,D2,k2,f2,H2,n2,g2) (m1,D1,k1,f1,G',n1,g1) /\
          par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL2,Alg2),tL2),((GL1,Alg1),tL1),L) (iL2,iL1) (((GR2,Alg2),tR2),((GR1,Alg1),tR1),R) (iR2,iR1) (G,G')
          (m,n) (D2,H2,D1) ((((GL2,Alg2),tL2),(m2,G)),(((GR2,Alg2),tR2),(n2,H2)),f2,g2) ((((GL1,Alg1),tL1),(m1,H2)),(((GR1,Alg1),tR1),(n1,G')),f1,g1))) /\
    (* 3: bijective correspondence *)
    (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
      m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
       attr_seq_indep SIG Sd zc TG (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,G',n2,g2) /\
       is_parallel_attr_direct_trans SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
       par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m,n) (D1,H1,D2) ((((GL1,Alg1),tL1),(m1,G)),(((GR1,Alg1),tR1),(n1,H1)),f1,g1) ((((GL2,Alg2),tL2),(m2,H1)),(((GR2,Alg2),tR2),(n2,G')),f2,g2) /\
       is_parallel_attr_direct_trans SIG Sd zc TG (atg_prod (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1)) (atg_prod (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2))
          (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G' (m',k',n',d',e') /\
       par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m',n') (D1,H1,D2) ((((GL1,Alg1),tL1),(m1,G)),(((GR1,Alg1),tR1),(n1,H1)),f1,g1) ((((GL2,Alg2),tL2),(m2,H1)),(((GR2,Alg2),tR2),(n2,G')),f2,g2) ==>
       m' = m /\ n' = n /\
       ?i j. iso (AGraphs_ATG SIG Sd zc TG) D D' i /\ iso (AGraphs_ATG SIG Sd zc TG) G' G' j /\
             (AGraphs_ATG SIG Sd zc TG).comp K0 D D' i k = k' /\ (AGraphs_ATG SIG Sd zc TG).comp D D' G d' i = d /\
             (AGraphs_ATG SIG Sd zc TG).comp D G' G' j e = (AGraphs_ATG SIG Sd zc TG).comp D D' G' e' i /\
             (AGraphs_ATG SIG Sd zc TG).comp R G' G' j n = n) /\
    (!L R iL1 iL2 iR1 iR2 G G' m n D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
      E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       attr_seq_indep SIG Sd zc TG (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          G (m1,D1,k1,f1,H1,n1,g1) (m2,D2,k2,f2,G',n2,g2) /\
       par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m,n) (D1,H1,D2) ((((GL1,Alg1),tL1),(m1,G)),(((GR1,Alg1),tR1),(n1,H1)),f1,g1) ((((GL2,Alg2),tL2),(m2,H1)),(((GR2,Alg2),tR2),(n2,G')),f2,g2) /\
       attr_seq_indep SIG Sd zc TG (Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1) (Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2)
          G (m1',E1,k1',f1',J1,n1',g1') (m2',E2,k2',f2',G',n2',g2') /\
       par_seq_corr (AGraphs_ATG SIG Sd zc TG) (((GL1,Alg1),tL1),((GL2,Alg2),tL2),L) (iL1,iL2) (((GR1,Alg1),tR1),((GR2,Alg2),tR2),R) (iR1,iR2) (G,G')
          (m,n) (E1,J1,E2) ((((GL1,Alg1),tL1),(m1',G)),(((GR1,Alg1),tR1),(n1',J1)),f1',g1') ((((GL2,Alg2),tL2),(m2',J1)),(((GR2,Alg2),tR2),(n2',G')),f2',g2') ==>
       ?a b c e.
         iso (AGraphs_ATG SIG Sd zc TG) D1 E1 a /\ iso (AGraphs_ATG SIG Sd zc TG) H1 J1 b /\ iso (AGraphs_ATG SIG Sd zc TG) D2 E2 c /\ iso (AGraphs_ATG SIG Sd zc TG) G' G' e /\
         m1' = m1 /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GK1,Alg1),tK1) D1 E1 a k1 = k1' /\ (AGraphs_ATG SIG Sd zc TG).comp D1 E1 G f1' a = f1 /\
         (AGraphs_ATG SIG Sd zc TG).comp D1 H1 J1 b g1 = (AGraphs_ATG SIG Sd zc TG).comp D1 E1 J1 g1' a /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GR1,Alg1),tR1) H1 J1 b (((GR1,Alg1),tR1),(n1,H1)) = (((GR1,Alg1),tR1),(n1',J1)) /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GL2,Alg2),tL2) H1 J1 b (((GL2,Alg2),tL2),(m2,H1)) = (((GL2,Alg2),tL2),(m2',J1)) /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GK2,Alg2),tK2) D2 E2 c k2 = k2' /\
         (AGraphs_ATG SIG Sd zc TG).comp D2 E2 J1 f2' c = (AGraphs_ATG SIG Sd zc TG).comp D2 H1 J1 b f2 /\
         (AGraphs_ATG SIG Sd zc TG).comp D2 G' G' e g2 = (AGraphs_ATG SIG Sd zc TG).comp D2 E2 G' g2' c /\
         (AGraphs_ATG SIG Sd zc TG).comp ((GR2,Alg2),tR2) G' G' e (((GR2,Alg2),tR2),(n2,G')) = (((GR2,Alg2),tR2),(n2',G')))
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG) /\
   is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) /\
   has_M_compatible_coproducts (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule fagt_9_18_aux_adh >> asm_rewrite_tac[] >> metis_tac[]) >>
  REWRITE_TAC [fagt_9_16_def, fagt_9_16_trans_def, atg_prod_def] >>
  rpt conj_tac
  (* 1 *)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`] mp_tac fagt_5_18 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then (assume_tac o CONJUNCT1) >>
      drule (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq) >> strip_tac >>
      first_x_assum (drule_then ACCEPT_TAC))
  (* 2 *)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`] mp_tac fagt_5_18 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then (assume_tac o CONJUNCT1 o CONJUNCT2) >>
      first_x_assum drule >> strip_tac >> conj_tac
      >- (qpat_x_assum `is_sequential_independent _ _ _ _ (G,_,H2) _ _ _` kall_tac >>
          drule_all (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq_back) >> strip_tac >>
          qexistsl_tac [`H1`,`D1`,`D2`,`FST (SND m1)`,`k1`,`FST (SND n1)`,`f1`,`g1`,
                        `FST (SND m2)`,`k2`,`FST (SND n2)`,`f2`,`g2`] >>
          rpt (qpat_x_assum `_ = (_,FST (SND _),_)` (assume_tac o GSYM)) >>
          asm_rewrite_tac[])
      >> qpat_x_assum `is_sequential_independent _ _ _ _ (G,_,H1) _ _ _` kall_tac >>
      drule_all (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq_back) >> strip_tac >>
      qexistsl_tac [`H2`,`D1'`,`D2'`,`FST (SND m1')`,`k1'`,`FST (SND n1')`,`f1'`,`g1'`,
                    `FST (SND m2')`,`k2'`,`FST (SND n2')`,`f2'`,`g2'`] >>
      rpt (qpat_x_assum `_ = (_,FST (SND _),_)` (assume_tac o GSYM)) >>
      asm_rewrite_tac[])
  (* 3: from the sequence to the parallel transformation *)
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`] mp_tac fagt_5_18 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) >>
      drule (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq) >> strip_tac >>
      first_x_assum (drule_all_then ACCEPT_TAC))
  (* 3: from the parallel transformation to the sequence *)
  >> rpt gen_tac >> strip_tac >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`] mp_tac fagt_5_18 >>
      impl_tac >- asm_rewrite_tac[] >> disch_then (assume_tac o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) >>
  first_x_assum (qspecl_then [`((GL1,Alg1),tL1)`,`((GK1,Alg1),tK1)`,`((GR1,Alg1),tR1)`,`(((GK1,Alg1),tK1),(l1,((GL1,Alg1),tL1)))`,`(((GK1,Alg1),tK1),(r1,((GR1,Alg1),tR1)))`,`((GL2,Alg2),tL2)`,`((GK2,Alg2),tK2)`,`((GR2,Alg2),tR2)`,`(((GK2,Alg2),tK2),(l2,((GL2,Alg2),tL2)))`,`(((GK2,Alg2),tK2),(r2,((GR2,Alg2),tR2)))`,`L`,`R`,`iL1`,`iL2`,`iR1`,`iR2`,`G`,`G'`,`m`,`n`,`D1`,`H1`,`D2`,`(((GL1,Alg1),tL1),(m1,G))`,`k1`,`(((GR1,Alg1),tR1),(n1,H1))`,`f1`,`g1`,`(((GL2,Alg2),tL2),(m2,H1))`,`k2`,`(((GR2,Alg2),tR2),(n2,G'))`,`f2`,`g2`,`E1`,`J1`,`E2`,`(((GL1,Alg1),tL1),(m1',G))`,`k1'`,`(((GR1,Alg1),tR1),(n1',J1))`,`f1'`,`g1'`,`(((GL2,Alg2),tL2),(m2',J1))`,`k2'`,`(((GR2,Alg2),tR2),(n2',G'))`,`f2'`,`g2'`] mp_tac) >>
  impl_tac
  >- (conj_tac >- (irule (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq) >> first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- (irule (REWRITE_RULE [atg_prod_def] fagt_9_18_aux_seq) >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  strip_tac >> qexistsl_tac [`a`,`b`,`c`,`e`] >> fs[]
QED
