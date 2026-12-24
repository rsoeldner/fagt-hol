Theory graph3_34

Ancestors graph3_34b graph3_34a graph3_33u1 graph3_32u1 graph3_30u1 graph3_33 graph3_20 graph3_2 graph3_1 agraph11_17 agraph11_11 hlr7_1c2 hlr6_28 hlr6_26 hlr6_24 hlr6_20 hlr6_19u1 hlr6_6u1 hlr6_4 hlr6_1 hlr5_25 hlr5_10u1 hlr5_9 hlr5_4 hlr5_2 hlr5_1 hlr4_4 graph2_2 graph2_1 catA_1 relation pred_set

(* aux for 3.34: E'-M' pair factorization in tag_cat Graphs, E' jointly surjective, M' tagged monos *)
Theorem fagt_3_34_aux_1:
  has_pair_factorization (tag_cat (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat))
    gcrit_E (tag_mono Graphs)
Proof
  rewrite_tac[fagt_5_25_def, fagt_11_11_aux_1] >> rpt strip_tac >> gvs[] >>
  qspecl_then [`A1`,`A2`,`Cc`,`f`,`f'`] mp_tac fagt_3_33_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`K'`,`(A1,(e1,K'))`,`(A2,(e2,K'))`,`(K',(m,Cc))`] >>
  simp[gcrit_E_def, tag_mono_def] >> metis_tac[fagt_A_12_def]
QED

(* aux for 3.34: Thm 6.28 for the tagged category of an adhesive category, M' = M = tagged monos *)
Theorem fagt_3_34_aux_10:
  !(C : ('o,'m) cat) P E'.
    is_category C /\ is_adhesive_category C /\
    has_pair_factorization (tag_cat C) E' (tag_mono C) /\
    (!A A' f. mono C A A' f ==>
       ?B0 C0 b0 u0 c0.
         is_initial_pushout (tag_cat C) (tag_mono C) A A' (A,(f,A')) B0 C0 b0 u0 c0) /\
    (!L K R l r. (L,K,R,l,r) IN P ==>
       is_production (tag_cat C) (tag_mono C) L K R l r) /\
    (!p1 p2 K D1 P1 o1 k1 n1 f1 g1 D2 P2 o2 k2 n2 f2 g2.
       p1 IN P /\ p2 IN P /\
       is_critical_pair (tag_cat C) (tag_mono C) P E' (tag_mono C) p1 p2 (K,D1,P1)
         (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2) ==>
       is_strictly_confluent_pair (tag_cat C) (tag_mono C) P E' (tag_mono C)
         p1 p2 (K,D1,P1) (o1,k1,n1,f1,g1) (D2,P2) (o2,k2,n2,f2,g2)) ==>
    is_locally_confluent (tag_cat C) (tag_mono C) P
Proof
  rpt strip_tac >>
  `is_category (tag_cat C) /\
   is_adhesive_hlr_category (tag_cat C) (tag_mono C)`
    by simp[fagt_11_11_aux_3, fagt_3_20_aux_2] >>
  `has_M_Mprime_po_pb_decomp (tag_cat C) (tag_mono C) (tag_mono C)` by
    (irule e71_aux_decomp >> simp[fagt_6_4_aux_adh_weak]) >>
  `is_ahs (tag_cat C) (tag_mono C) P` by asm_rewrite_tac[fagt_5_4_ahs_def] >>
  `mprime_closed_along_M (tag_cat C) (tag_mono C) (tag_mono C)` by
    (qpat_x_assum `is_adhesive_hlr_category _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
     rewrite_tac[fagt_6_19_u1_def, fagt_6_6_u1_def, fagt_6_6_u1_pb_def] >>
     conj_tac >> rpt strip_tac >> res_tac) >>
  `!X Y f. X IN (tag_cat C).obj /\ Y IN (tag_cat C).obj /\
           f IN (tag_cat C).hom X Y /\ f IN tag_mono C ==>
           ?B0 C0 b0 u0 c0.
             is_initial_pushout (tag_cat C) (tag_mono C) X Y f B0 C0 b0 u0 c0` by
    (rpt gen_tac >> strip_tac >>
     `?f0. f = (X,(f0,Y)) /\ mono C X Y f0` by
       (qpat_x_assum `f IN tag_mono C` mp_tac >>
        qpat_x_assum `f IN (tag_cat C).hom X Y` mp_tac >>
        rewrite_tac[tag_mono_def, fagt_11_11_aux_1] >>
        simp_tac (srw_ss()) [] >> rpt strip_tac >> gvs[]) >>
     qpat_x_assum `!A A' f. mono C A A' f ==> _` drule >>
     asm_rewrite_tac[]) >>
  qspecl_then [`tag_cat C`,`tag_mono C`,`P`,`E'`,`tag_mono C`] mp_tac fagt_6_28 >>
  impl_tac >- (asm_rewrite_tac[] >> first_assum ACCEPT_TAC) >> simp[]
QED

(* aux for 3.34: initial pushouts over injective morphisms in the tagged category of graphs *)
Theorem fagt_3_34_aux_11:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(A : ('v,'e) graph) A' f.
    mono Graphs A A' f ==>
    is_initial_pushout (tag_cat Graphs) (tag_mono Graphs) A A' (A,(f,A'))
      (gbd A A' f) (gctx A A' f)
      (gbd A A' f,(gmor_id (gbd A A' f),A))
      (gbd A A' f,(gbu A A' f,gctx A A' f))
      (gctx A A' f,(gmor_id (gctx A A' f),A'))
Proof
  rpt strip_tac >>
  `wf_graph A /\ wf_graph A'` by fs[fagt_A_12_def, Graphs_def] >>
  `gmor_inj A A' f` by metis_tac[fagt_2_15_aux_16] >>
  qspecl_then [`A`,`A'`,`f`] mp_tac fagt_3_34_aux_5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `(!(X : ('v,'e) graph) Y h. h IN Graphs.hom X Y <=> is_gmor X Y h) /\
   (!(X : ('v,'e) graph) Y Z g h. Graphs.comp X Y Z g h = gmor_comp X g h)` by
    simp[Graphs_def] >>
  irule fagt_11_17_aux_tag >> rpt conj_tac
  >- (rpt gen_tac >> simp_tac (srw_ss()) [tag_mono_def] >> strip_tac >>
      `wf_graph D` by
        (qpat_x_assum `mono Graphs D A m` mp_tac >>
         simp[fagt_A_12_def, Graphs_def]) >>
      `gmor_inj D A m` by metis_tac[fagt_2_15_aux_16] >>
      qspecl_then [`A`,`A'`,`f`,`D`,`E`,`m`,`v`,`n`] mp_tac fagt_3_34_aux_9 >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `wf_graph E` by
        (qpat_x_assum `is_pushout Graphs (D,A,E,A') _ _` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[fagt_2_16_def, Graphs_def]) >>
      qexistsl_tac [`bs`,`cs`] >> asm_rewrite_tac[] >>
      `is_gmor (gbd A A' f) D bs /\ is_gmor (gctx A A' f) E cs` by
        (qpat_x_assum `gmor_inj (gbd A A' f) D bs` mp_tac >>
         qpat_x_assum `gmor_inj (gctx A A' f) E cs` mp_tac >>
         rewrite_tac[fagt_2_4_inj_def] >> rpt strip_tac >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[] >> metis_tac[fagt_2_15_aux_16])
  >- (simp_tac (srw_ss()) [tag_mono_def] >> metis_tac[fagt_2_15_aux_16])
  >- (irule fagt_3_34_aux_6 >> asm_rewrite_tac[])
QED
