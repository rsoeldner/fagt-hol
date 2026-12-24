Theory graph3_20

Ancestors hlr5_12 hlr5_9 hlr5_2 hlr5_1 hlr4_16 hlr4_11c1 hlr4_4 agraph11_11 graph3_18 graph3_16u1 graph3_3 graph3_2 graph3_1 graph2_2 graph2_1 catA_1

(* aux for 3.20: the tagged monomorphisms of C *)
Definition tag_mono_def:
  tag_mono C = {h | ?A f B. h = (A,(f,B)) /\ mono C A B f}
End

(* aux for 3.20: a double pushout over a span of monomorphisms *)
Definition mono_dpo_def:
  mono_dpo C (L,K,R,l,r) (G,D,H) (m,k,n,f,g) <=>
    mono C K L l /\ mono C K R r /\
    is_pushout C (K,L,D,G) (l,k) (f,m) /\
    is_pushout C (K,R,D,H) (r,k) (g,n)
End

(* aux for 3.20: the tagged category of an adhesive category is adhesive *)
Theorem fagt_3_20_aux_1:
  !C. is_adhesive_category C ==> is_adhesive_category (tag_cat C)
Proof
  gen_tac >> rewrite_tac[fagt_4_5_def] >> strip_tac >> rpt conj_tac
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      gvs[fagt_11_11_aux_4] >>
      `?D n g. is_pushout C (A,B,Cc,D) (f',f'') (n,g)` by metis_tac[] >>
      qexistsl_tac [`D`,`(Cc,(n,D))`,`(B,(g,D))`] >> simp[fagt_11_11_aux_6])
  >- (rpt gen_tac >> simp[fagt_11_11_aux_1] >> strip_tac >> gvs[] >>
      `?A m f. is_pullback C (A,B,Cc,D) (f',f'') (m,f)` by metis_tac[] >>
      qexistsl_tac [`A`,`(A,(m,B))`,`(A,(f,Cc))`] >> simp[fagt_11_11_aux_7])
  >> rpt gen_tac >> strip_tac >> drule fagt_11_11_aux_10 >> strip_tac >>
  gvs[fagt_11_11_aux_4] >> irule fagt_11_11_aux_8 >> metis_tac[]
QED

(* aux for 3.20: with its monomorphisms it is an adhesive HLR category *)
Theorem fagt_3_20_aux_2:
  !C. is_category C /\ is_adhesive_category C ==>
      is_adhesive_hlr_category (tag_cat C) (tag_mono C)
Proof
  rpt strip_tac >> irule fagt_4_11_c1 >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, tag_mono_def, fagt_11_11_aux_4]
QED

(* aux for 3.20: a direct transformation of the tagged category *)
Theorem fagt_3_20_aux_3:
  !C L K R l r G D H m k n f g.
    is_direct_trans (tag_cat C) (tag_mono C) (L,K,R,(K,(l,L)),(K,(r,R)))
      (G,D,H) ((L,(m,G)),(K,(k,D)),(R,(n,H)),(D,(f,G)),(D,(g,H))) <=>
    mono_dpo C (L,K,R,l,r) (G,D,H) (m,k,n,f,g)
Proof
  rpt gen_tac >>
  simp[mono_dpo_def, fagt_5_2_def, fagt_5_1_def, fagt_11_11_aux_6,
       fagt_11_11_aux_1, tag_mono_def] >>
  eq_tac >> strip_tac >> asm_rewrite_tac[] >>
  fs[fagt_2_16_def, fagt_A_12_def]
QED

(* aux for 3.20: its morphisms are tagged *)
Theorem fagt_3_20_aux_4:
  !C M L K R l r G D H m k n f g.
    is_direct_trans (tag_cat C) M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) ==>
    ?m0 k0 n0 f0 g0. m = (L,(m0,G)) /\ k = (K,(k0,D)) /\ n = (R,(n0,H)) /\
                     f = (D,(f0,G)) /\ g = (D,(g0,H))
Proof
  simp[fagt_5_2_def, fagt_11_11_aux_1] >> rpt strip_tac >> gvs[]
QED

(* aux for 3.20: Thm 5.12 for double pushouts over monomorphisms *)
Theorem fagt_3_20_aux_5:
  !C. is_category C /\ is_adhesive_category C ==>
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 H2
      m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 i j.
       mono_dpo C (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
       mono_dpo C (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
       i IN C.hom L1 D2 /\ j IN C.hom L2 D1 /\
       C.comp L1 D2 G f2 i = m1 /\ C.comp L2 D1 G f1 j = m2 ==>
       ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
         mono_dpo C (L2,K2,R2,l2,r2) (H1,D2',G') (m2',k2',n2',f2',g2') /\
         mono_dpo C (L1,K1,R1,l1,r1) (H2,D1',G') (m1',k1',n1',f1',g1') /\
         (?i j. i IN C.hom R1 D2' /\ j IN C.hom L2 D1 /\
                C.comp R1 D2' H1 f2' i = n1 /\ C.comp L2 D1 H1 g1 j = m2') /\
         (?i j. i IN C.hom R2 D1' /\ j IN C.hom L1 D2 /\
                C.comp R2 D1' H2 f1' i = n2 /\ C.comp L1 D2 H2 g2 j = m1')) /\
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2' G'
      m1 k1 n1 f1 g1 m2' k2' n2' f2' g2' i j.
       mono_dpo C (L1,K1,R1,l1,r1) (G,D1,H1) (m1,k1,n1,f1,g1) /\
       mono_dpo C (L2,K2,R2,l2,r2) (H1,D2',G') (m2',k2',n2',f2',g2') /\
       i IN C.hom R1 D2' /\ j IN C.hom L2 D1 /\
       C.comp R1 D2' H1 f2' i = n1 /\ C.comp L2 D1 H1 g1 j = m2' ==>
       ?H2 D2 D1' m1' k1' n1' f1' g1' m2 k2 n2 f2 g2.
         mono_dpo C (L2,K2,R2,l2,r2) (G,D2,H2) (m2,k2,n2,f2,g2) /\
         mono_dpo C (L1,K1,R1,l1,r1) (H2,D1',G') (m1',k1',n1',f1',g1') /\
         (?i j. i IN C.hom L1 D2 /\ j IN C.hom L2 D1 /\
                C.comp L1 D2 G f2 i = m1 /\ C.comp L2 D1 G f1 j = m2))
Proof
  gen_tac >> strip_tac >>
  `is_category (tag_cat C) /\
   is_adhesive_hlr_category (tag_cat C) (tag_mono C)`
    by simp[fagt_11_11_aux_3, fagt_3_20_aux_2] >>
  conj_tac >> rpt strip_tac
  >- (qspecl_then [`tag_cat C`,`tag_mono C`,`L1`,`K1`,`R1`,`(K1,(l1,L1))`,
        `(K1,(r1,R1))`,`L2`,`K2`,`R2`,`(K2,(l2,L2))`,`(K2,(r2,R2))`,
        `G`,`D1`,`H1`,`D2`,`H2`,
        `(L1,(m1,G))`,`(K1,(k1,D1))`,`(R1,(n1,H1))`,`(D1,(f1,G))`,`(D1,(g1,H1))`,
        `(L2,(m2,G))`,`(K2,(k2,D2))`,`(R2,(n2,H2))`,`(D2,(f2,G))`,`(D2,(g2,H2))`]
        mp_tac (CONJUNCT1 fagt_5_12) >>
      impl_tac
      >- (asm_rewrite_tac[fagt_5_9_par_def, fagt_3_20_aux_3] >>
          simp[fagt_11_11_aux_1, PULL_EXISTS] >> metis_tac[]) >>
      rewrite_tac[fagt_5_9_def] >> strip_tac >>
      imp_res_tac fagt_3_20_aux_4 >> gvs[fagt_3_20_aux_3] >>
      gvs[fagt_11_11_aux_1] >> metis_tac[])
  >> qspecl_then [`tag_cat C`,`tag_mono C`,`L1`,`K1`,`R1`,`(K1,(l1,L1))`,
        `(K1,(r1,R1))`,`L2`,`K2`,`R2`,`(K2,(l2,L2))`,`(K2,(r2,R2))`,
        `G`,`D1`,`H1`,`D2'`,`G'`,
        `(L1,(m1,G))`,`(K1,(k1,D1))`,`(R1,(n1,H1))`,`(D1,(f1,G))`,`(D1,(g1,H1))`,
        `(L2,(m2',H1))`,`(K2,(k2',D2'))`,`(R2,(n2',G'))`,`(D2',(f2',H1))`,
        `(D2',(g2',G'))`]
        mp_tac (CONJUNCT2 fagt_5_12) >>
  impl_tac
  >- (asm_rewrite_tac[fagt_5_9_def, fagt_3_20_aux_3] >>
      simp[fagt_11_11_aux_1, PULL_EXISTS] >> metis_tac[]) >>
  rewrite_tac[fagt_5_9_par_def] >> strip_tac >>
  imp_res_tac fagt_3_20_aux_4 >> gvs[fagt_3_20_aux_3] >>
  gvs[fagt_11_11_aux_1] >> metis_tac[]
QED

(* aux for 3.20: Fact 4.16 at the types of the item *)
Theorem fagt_3_20_aux_6:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_category (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat) /\
  (!(G1 : ('v,'e) graph) G2 f.
     wf_graph G1 /\ wf_graph G2 ==>
     (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)) /\
  (!(TG : ('v,'e) graph). wf_graph TG ==>
     is_adhesive_category
       (GraphsTG TG : (('v,'v,'e,'e) gmor,
                       ('v,'e) graph # ('v,'v,'e,'e) gmor) cat) /\
     !(G1 : ('v,'e) graph) G2 type1 type2 f.
       wf_graph G1 /\ is_typed_graph TG G1 type1 /\
       wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
       (mono (GraphsTG TG) (G1,type1) (G2,type2) f <=>
        is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f))
Proof
  strip_tac >>
  mp_tac (INST_TYPE [``:'v`` |-> ``:'e``, ``:'e`` |-> ``:'v``] fagt_4_16) >>
  asm_rewrite_tac[] >> strip_tac >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >> first_assum ACCEPT_TAC
QED

(* aux for 3.20: a direct graph transformation is such a double pushout *)
Theorem fagt_3_20_aux_7:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L Kc R l r (G : ('v,'e) graph) m D k f H n g.
    dpo_step L Kc R l r G m D k f H n g <=>
    mono_dpo Graphs (L,Kc,R,l,r) (G,D,H) (m,k,n,f,g)
Proof
  strip_tac >> mp_tac fagt_3_20_aux_6 >> asm_rewrite_tac[] >> strip_tac >> rpt gen_tac >>
  rewrite_tac[fagt_3_2_def, fagt_3_1_def, mono_dpo_def] >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]
  >- (`mono Graphs Kc L l /\ mono Graphs Kc R r` suffices_by simp[] >>
      metis_tac[])
  >> `wf_graph Kc /\ wf_graph L /\ wf_graph R /\ m IN Graphs.hom L G`
       by fs[fagt_2_16_def, Graphs_def] >>
  metis_tac[]
QED

(* aux for 3.20: a direct typed graph transformation is such a double pushout *)
Theorem fagt_3_20_aux_8:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) L tL Kc tKc R tR l r (G : ('v,'e) graph) tG m D tD k f H tH n g.
    wf_graph TG ==>
    (tdpo_step TG L tL Kc tKc R tR l r G tG m D tD k f H tH n g <=>
     mono_dpo (GraphsTG TG) ((L,tL),(Kc,tKc),(R,tR),l,r) ((G,tG),(D,tD),(H,tH))
       (m,k,n,f,g))
Proof
  strip_tac >> mp_tac fagt_3_20_aux_6 >> asm_rewrite_tac[] >> strip_tac >> rpt gen_tac >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  rewrite_tac[tdpo_step_def, is_tprod_def, mono_dpo_def] >>
  eq_tac >> strip_tac >> asm_rewrite_tac[]
  >- metis_tac[]
  >> `wf_graph Kc /\ wf_graph L /\ wf_graph R /\ is_typed_graph TG Kc tKc /\
      is_typed_graph TG L tL /\ is_typed_graph TG R tR /\
      m IN (GraphsTG TG).hom (L,tL) (G,tG)`
       by fs[fagt_2_16_def, GraphsTG_def] >>
  metis_tac[]
QED

(* aux for 3.20: Def 3.15 in morphism form (Fact 3.18) *)
Theorem fagt_3_20_aux_9:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
   L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
    parallel_independent L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2 /\
    ?i j. i IN Graphs.hom L1 D2 /\ j IN Graphs.hom L2 D1 /\
          Graphs.comp L1 D2 G f2 i = m1 /\ Graphs.comp L2 D1 G f1 j = m2
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (cj 1 fagt_3_18) >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`L1`,`K1`,`R1`,`l1`,`r1`,`G`,`m1`,`D1`,`k1`,`f1`,`H1`,`n1`,`g1`,`L2`,`K2`,`R2`,`l2`,`r2`,`m2`,`D2`,`k2`,`f2`,`H2`,`n2`,`g2`] mp_tac) >>
  rewrite_tac[fagt_3_15_def] >> strip_tac >> eq_tac >> strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 3.20: Def 3.15 in morphism form (Fact 3.18) *)
Theorem fagt_3_20_aux_10:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
   L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
    sequential_independent L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 <=>
    dpo_step L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1 /\
    dpo_step L2 K2 R2 l2 r2 H1 m2 D2 k2 f2 H2 n2 g2 /\
    ?i j. i IN Graphs.hom R1 D2 /\ j IN Graphs.hom L2 D1 /\
          Graphs.comp R1 D2 H1 f2 i = n1 /\ Graphs.comp L2 D1 H1 g1 j = m2
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (cj 2 fagt_3_18) >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`L1`,`K1`,`R1`,`l1`,`r1`,`G`,`m1`,`D1`,`k1`,`f1`,`H1`,`n1`,`g1`,`L2`,`K2`,`R2`,`l2`,`r2`,`m2`,`D2`,`k2`,`f2`,`H2`,`n2`,`g2`] mp_tac) >>
  rewrite_tac[fagt_3_15_sequential_def] >> strip_tac >> eq_tac >> strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 3.20: Def 3.15 in morphism form (Fact 3.18) *)
Theorem fagt_3_20_aux_11:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
   H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
    wf_graph TG ==>
    (tparallel_independent TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
     tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
     tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
     ?i j. i IN (GraphsTG TG).hom (L1,tL1) (D2,tD2) /\
           j IN (GraphsTG TG).hom (L2,tL2) (D1,tD1) /\
           (GraphsTG TG).comp (L1,tL1) (D2,tD2) (G,tG) f2 i = m1 /\
           (GraphsTG TG).comp (L2,tL2) (D1,tD1) (G,tG) f1 j = m2)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (cj 3 (INST_TYPE [alpha |-> ``:'v``, beta |-> ``:'e``, gamma |-> ``:'v``, delta |-> ``:'e``] fagt_3_18)) >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`TG`,`L1`,`tL1`,`K1`,`tK1`,`R1`,`tR1`,`l1`,`r1`,`G`,`tG`,`m1`,`D1`,`tD1`,`k1`,`f1`,`H1`,`tH1`,`n1`,`g1`,`L2`,`tL2`,`K2`,`tK2`,`R2`,`tR2`,`l2`,`r2`,`m2`,`D2`,`tD2`,`k2`,`f2`,`H2`,`tH2`,`n2`,`g2`] mp_tac) >>
  asm_rewrite_tac[fagt_3_15_tparallel_def] >> strip_tac >> eq_tac >> strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 3.20: Def 3.15 in morphism form (Fact 3.18) *)
Theorem fagt_3_20_aux_12:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
   H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
    wf_graph TG ==>
    (tsequential_independent TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 <=>
     tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1 /\
     tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H1 tH1 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 /\
     ?i j. i IN (GraphsTG TG).hom (R1,tR1) (D2,tD2) /\
           j IN (GraphsTG TG).hom (L2,tL2) (D1,tD1) /\
           (GraphsTG TG).comp (R1,tR1) (D2,tD2) (H1,tH1) f2 i = n1 /\
           (GraphsTG TG).comp (L2,tL2) (D1,tD1) (H1,tH1) g1 j = m2)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (cj 4 (INST_TYPE [alpha |-> ``:'v``, beta |-> ``:'e``, gamma |-> ``:'v``, delta |-> ``:'e``] fagt_3_18)) >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`TG`,`L1`,`tL1`,`K1`,`tK1`,`R1`,`tR1`,`l1`,`r1`,`G`,`tG`,`m1`,`D1`,`tD1`,`k1`,`f1`,`H1`,`tH1`,`n1`,`g1`,`L2`,`tL2`,`K2`,`tK2`,`R2`,`tR2`,`l2`,`r2`,`m2`,`D2`,`tD2`,`k2`,`f2`,`H2`,`tH2`,`n2`,`g2`] mp_tac) >>
  asm_rewrite_tac[fagt_3_15_tsequential_def] >> strip_tac >> eq_tac >> strip_tac >> fs[] >> metis_tac[]
QED

(* Thm 3.20 p50 l47 | deps: Thm 5.12, Def 3.15, Fact 3.18, Def 3.2, Def 3.1, Def 5.9, Fact 4.16, Claim 4.11-c1, Def 4.9, Def 4.5, Def 5.1, Def 5.2 | proof: book *)
Theorem fagt_3_20:
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2.
     parallel_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 H2 n2 g2 ==>
     ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       dpo_step L2 K2 R2 l2 r2 H1 m2' D2' k2' f2' G' n2' g2' /\
       dpo_step L1 K1 R1 l1 r1 H2 m1' D1' k1' f1' G' n1' g1' /\
       sequential_independent
         L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
         L2 K2 R2 l2 r2 m2' D2' k2' f2' G' n2' g2' /\
       sequential_independent
         L2 K2 R2 l2 r2 G m2 D2 k2 f2 H2 n2 g2
         L1 K1 R1 l1 r1 m1' D1' k1' f1' G' n1' g1') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !L1 K1 R1 l1 r1 (G : ('v,'e) graph) m1 D1 k1 f1 H1 n1 g1
    L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2.
     sequential_independent
       L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
       L2 K2 R2 l2 r2 m2 D2 k2 f2 G' n2 g2 ==>
     ?H2 D2' D1' m2' k2' n2' f2' g2' m1' k1' n1' f1' g1'.
       dpo_step L2 K2 R2 l2 r2 G m2' D2' k2' f2' H2 n2' g2' /\
       dpo_step L1 K1 R1 l1 r1 H2 m1' D1' k1' f1' G' n1' g1' /\
       parallel_independent
         L1 K1 R1 l1 r1 G m1 D1 k1 f1 H1 n1 g1
         L2 K2 R2 l2 r2 m2' D2' k2' f2' H2 n2' g2') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('v,'e) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2.
     wf_graph TG /\
     tparallel_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 H2 tH2 n2 g2 ==>
     ?G' tG' D1' tD1' D2' tD2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 H1 tH1 m2' D2' tD2' k2' f2'
         G' tG' n2' g2' /\
       tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 H2 tH2 m1' D1' tD1' k1' f1'
         G' tG' n1' g1' /\
       tsequential_independent TG
         L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
         L2 tL2 K2 tK2 R2 tR2 l2 r2 m2' D2' tD2' k2' f2' G' tG' n2' g2' /\
       tsequential_independent TG
         L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2 D2 tD2 k2 f2 H2 tH2 n2 g2
         L1 tL1 K1 tK1 R1 tR1 l1 r1 m1' D1' tD1' k1' f1' G' tG' n1' g1') /\
  (INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
   !(TG : ('v,'e) graph) L1 tL1 K1 tK1 R1 tR1 l1 r1 (G : ('v,'e) graph) tG m1 D1 tD1 k1 f1
    H1 tH1 n1 g1 L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2.
     wf_graph TG /\
     tsequential_independent TG
       L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
       L2 tL2 K2 tK2 R2 tR2 l2 r2 m2 D2 tD2 k2 f2 G' tG' n2 g2 ==>
     ?H2 tH2 D2' tD2' D1' tD1' m2' k2' n2' f2' g2' m1' k1' n1' f1' g1'.
       tdpo_step TG L2 tL2 K2 tK2 R2 tR2 l2 r2 G tG m2' D2' tD2' k2' f2'
         H2 tH2 n2' g2' /\
       tdpo_step TG L1 tL1 K1 tK1 R1 tR1 l1 r1 H2 tH2 m1' D1' tD1' k1' f1'
         G' tG' n1' g1' /\
       tparallel_independent TG
         L1 tL1 K1 tK1 R1 tR1 l1 r1 G tG m1 D1 tD1 k1 f1 H1 tH1 n1 g1
         L2 tL2 K2 tK2 R2 tR2 l2 r2 m2' D2' tD2' k2' f2' H2 tH2 n2' g2')
Proof
  rpt conj_tac
  >- (strip_tac >>
      mp_tac fagt_3_20_aux_7 >> mp_tac fagt_3_20_aux_9 >>
      mp_tac fagt_3_20_aux_10 >> asm_rewrite_tac[] >>
      rpt (disch_then (fn th => PURE_REWRITE_TAC[th])) >>
      rpt strip_tac >>
      qspec_then `Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat` mp_tac
        fagt_3_20_aux_5 >>
      impl_tac >- (rewrite_tac[fagt_2_12_c2] >> mp_tac fagt_3_20_aux_6 >>
                   asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]) >>
      disch_then (qspecl_then [`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`G`,`D1`,`H1`,`D2`,`H2`,`m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`,`i`,`j`] mp_tac o cj 1) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qexistsl_tac [`G'`,`D1'`,`D2'`,`m1'`,`k1'`,`n1'`,`f1'`,`g1'`,`m2'`,`k2'`,`n2'`,`f2'`,`g2'`] >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (strip_tac >>
      mp_tac fagt_3_20_aux_7 >> mp_tac fagt_3_20_aux_9 >>
      mp_tac fagt_3_20_aux_10 >> asm_rewrite_tac[] >>
      rpt (disch_then (fn th => PURE_REWRITE_TAC[th])) >>
      rpt strip_tac >>
      qspec_then `Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat` mp_tac
        fagt_3_20_aux_5 >>
      impl_tac >- (rewrite_tac[fagt_2_12_c2] >> mp_tac fagt_3_20_aux_6 >>
                   asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]) >>
      disch_then (qspecl_then [`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`G`,`D1`,`H1`,`D2`,`G'`,`m1`,`k1`,`n1`,`f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`,`i`,`j`] mp_tac o cj 2) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      qexistsl_tac [`H2`,`D2'`,`D1'`,`m2'`,`k2'`,`n2'`,`f2'`,`g2'`,`m1'`,`k1'`,`n1'`,`f1'`,`g1'`] >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (strip_tac >> rpt gen_tac >>
      disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
      mp_tac fagt_3_20_aux_8 >> mp_tac fagt_3_20_aux_11 >>
      mp_tac fagt_3_20_aux_12 >> asm_rewrite_tac[] >>
      rpt (disch_then (fn th => first_assum (fn w =>
             PURE_REWRITE_TAC[MATCH_MP th w]))) >>
      strip_tac >>
      qspec_then `GraphsTG TG : (('v,'v,'e,'e) gmor,
        ('v,'e) graph # ('v,'v,'e,'e) gmor) cat` mp_tac fagt_3_20_aux_5 >>
      impl_tac >- (rewrite_tac[fagt_2_12_c3] >> mp_tac fagt_3_20_aux_6 >>
                   asm_rewrite_tac[] >> strip_tac >>
                   first_x_assum drule >> strip_tac >>
                   asm_rewrite_tac[]) >>
      disch_then (qspecl_then [`(L1,tL1)`,`(K1,tK1)`,`(R1,tR1)`,`l1`,`r1`,
        `(L2,tL2)`,`(K2,tK2)`,`(R2,tR2)`,`l2`,`r2`,`(G,tG)`,`(D1,tD1)`,
        `(H1,tH1)`,`(D2,tD2)`,`(H2,tH2)`,`m1`,`k1`,`n1`,`f1`,`g1`,
        `m2`,`k2`,`n2`,`f2`,`g2`,`i`,`j`] mp_tac o cj 1) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      map_every PairCases_on [`G'`,`D1'`,`D2'`] >>
      qexistsl_tac [`G'0`,`G'1`,`D1'0`,`D1'1`,`D2'0`,`D2'1`,`m1'`,`k1'`,`n1'`,`f1'`,`g1'`,`m2'`,`k2'`,`n2'`,`f2'`,`g2'`] >>
      asm_rewrite_tac[] >> metis_tac[])
  >> strip_tac >> rpt gen_tac >>
      disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
      mp_tac fagt_3_20_aux_8 >> mp_tac fagt_3_20_aux_11 >>
      mp_tac fagt_3_20_aux_12 >> asm_rewrite_tac[] >>
      rpt (disch_then (fn th => first_assum (fn w =>
             PURE_REWRITE_TAC[MATCH_MP th w]))) >>
      strip_tac >>
      qspec_then `GraphsTG TG : (('v,'v,'e,'e) gmor,
        ('v,'e) graph # ('v,'v,'e,'e) gmor) cat` mp_tac fagt_3_20_aux_5 >>
      impl_tac >- (rewrite_tac[fagt_2_12_c3] >> mp_tac fagt_3_20_aux_6 >>
                   asm_rewrite_tac[] >> strip_tac >>
                   first_x_assum drule >> strip_tac >>
                   asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`(L1,tL1)`,`(K1,tK1)`,`(R1,tR1)`,`l1`,`r1`,
    `(L2,tL2)`,`(K2,tK2)`,`(R2,tR2)`,`l2`,`r2`,`(G,tG)`,`(D1,tD1)`,
    `(H1,tH1)`,`(D2,tD2)`,`(G',tG')`,`m1`,`k1`,`n1`,`f1`,`g1`,
    `m2`,`k2`,`n2`,`f2`,`g2`,`i`,`j`] mp_tac o cj 2) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  map_every PairCases_on [`H2`,`D2'`,`D1'`] >>
  qexistsl_tac [`H20`,`H21`,`D2'0`,`D2'1`,`D1'0`,`D1'1`,`m2'`,`k2'`,`n2'`,`f2'`,`g2'`,`m1'`,`k1'`,`n1'`,`f1'`,`g1'`] >>
  asm_rewrite_tac[] >> metis_tac[]
QED
