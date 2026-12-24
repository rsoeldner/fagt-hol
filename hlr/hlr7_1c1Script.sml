Theory hlr7_1c1

Ancestors hlr7_1c6 hlr7_1c5 hlr7_1c2 hlr6_29u1 hlr4_16 graph3_20 agraph11_11 graph2_2 graph2_1 catA_1

(* aux for 7.1-c1: coproducts of the tagged category *)
Theorem fagt_7_1_c1_aux_1:
  !C A B D iA iB.
    is_coproduct (tag_cat C) (A,B,D) ((A,(iA,D)),(B,(iB,D))) <=>
    is_coproduct C (A,B,D) (iA,iB)
Proof
  simp[fagt_A_26_def, fagt_11_11_aux_2] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS]
QED

(* aux for 7.1-c1: epimorphisms of the tagged category *)
Theorem fagt_7_1_c1_aux_2:
  !C A B f. epi (tag_cat C) A B (A,(f,B)) <=> epi C A B f
Proof
  simp[fagt_A_12_epi_def, fagt_11_11_aux_1, PULL_EXISTS] >>
  rpt gen_tac >> eq_tac >> strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 7.1-c1: the closure properties from adhesivity (Claim 7.1-c2) *)
Theorem fagt_7_1_c1_aux_3:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_adhesive_hlr_category C M ==>
    mprime_comp_decomp_closed C M /\
    mprime_pushpull_closed_along_M C M M /\
    mprime_po_pb_decomp C M M
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`C`,`M`] fagt_7_1_c2) >> impl_tac >- simp[] >>
  strip_tac >>
  rewrite_tac[fagt_6_29_u1_comp_def, fagt_6_29_u1_pp_def, fagt_6_29_u1_popb_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 7.1-c1: the five properties for a tagged category with a tagged factorization *)
Theorem fagt_7_1_c1_aux_4:
  !(C : ('o,'m) cat).
    is_category C /\ is_adhesive_category C /\ has_binary_coproducts C /\
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
       ?D e m. D IN C.obj /\ e IN C.hom A D /\ m IN C.hom D B /\
               epi C A D e /\ mono C D B m /\ C.comp A D B m e = f) ==>
    has_binary_coproducts (tag_cat C) /\
    has_weak_epi_mprime_factorization (tag_cat C) (tag_mono C) /\
    mprime_comp_decomp_closed (tag_cat C) (tag_mono C) /\
    mprime_pushpull_closed_along_M (tag_cat C) (tag_mono C) (tag_mono C) /\
    mprime_po_pb_decomp (tag_cat C) (tag_mono C) (tag_mono C)
Proof
  rpt strip_tac
  >- (simp[fagt_6_29_u1_def, fagt_11_11_aux_1] >> rpt strip_tac >>
      `?D iA iB. is_coproduct C (A,B,D) (iA,iB)` by
        (fs[fagt_6_29_u1_def]) >>
      qexistsl_tac [`D`,`(A,(iA,D))`,`(B,(iB,D))`] >>
      simp[fagt_7_1_c1_aux_1])
  >- (simp[fagt_6_29_u1_epi_def, fagt_11_11_aux_1, PULL_EXISTS] >>
      rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
      qexistsl_tac [`D`,`e`,`m`] >>
      simp[tag_mono_def, fagt_7_1_c1_aux_2, fagt_11_11_aux_1] >> metis_tac[])
  >> (metis_tac[fagt_7_1_c1_aux_3, fagt_11_11_aux_3, fagt_3_20_aux_2])
QED

(* aux for 7.1-c1: properties (1)-(5) of the book for a category and its class M' *)
Definition c71_props_def:
  c71_props (C : ('o,'m) cat) Mp <=>
    has_binary_coproducts C /\
    has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    mprime_pushpull_closed_along_M C Mp Mp /\
    mprime_po_pb_decomp C Mp Mp
End

(* Claim 7.1-c1 p152 l20 | deps: Def 5.27, Def A.26, Def A.15, Thm 4.26, Claim 7.1-c2, Claim 7.1-c5, Claim 7.1-c6, Fact 4.16 | proof: own *)
Theorem fagt_7_1_c1:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  c71_props (tag_cat (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat))
            (tag_mono Graphs) /\
  !TG : ('v,'e) graph.
    wf_graph TG ==>
    c71_props (tag_cat (GraphsTG TG : (('v,'v,'e,'e) gmor,
                                       ('v,'e) graph # ('v,'v,'e,'e) gmor) cat))
              (tag_mono (GraphsTG TG))
Proof
  strip_tac >>
  strip_assume_tac (INST_TYPE [``:'e`` |-> ``:'v``, ``:'v`` |-> ``:'e``] fagt_4_16) >>
  strip_assume_tac (INST_TYPE [``:'e`` |-> ``:'v``, ``:'v`` |-> ``:'e``] fagt_7_1_c5) >>
  strip_assume_tac (fagt_7_1_c6) >>
  rfs[] >> fs[] >>
  `!A B f. A IN (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat).obj /\
           B IN Graphs.obj /\ f IN Graphs.hom A B ==>
     ?D e m. D IN Graphs.obj /\ e IN Graphs.hom A D /\ m IN Graphs.hom D B /\
             epi Graphs A D e /\ mono Graphs D B m /\
             Graphs.comp A D B m e = f` by
    (rpt strip_tac >>
     `?D e m. g_si_fact A B D e m f` by metis_tac[] >>
     qexistsl_tac [`D`,`e`,`m`] >>
     fs[g_si_fact_def] >>
     `wf_graph D /\ wf_graph B` by fs[Graphs_def] >>
     `mono Graphs D B m` by
       (qpat_x_assum `!G1 G2 f. wf_graph G1 /\ wf_graph G2 ==> _`
          (qspecl_then [`D`,`B`,`m`] (assume_tac)) >> rfs[]) >>
     asm_rewrite_tac[]) >>
  conj_tac
  >- (rewrite_tac[c71_props_def] >> irule fagt_7_1_c1_aux_4 >>
      rewrite_tac[fagt_2_12_c2] >> asm_rewrite_tac[])
  >> gen_tac >> strip_tac >>
  rewrite_tac[c71_props_def] >> irule fagt_7_1_c1_aux_4 >>
  rewrite_tac[fagt_2_12_c3] >>
  `!A B f. A IN (GraphsTG TG : (('v,'v,'e,'e) gmor, ('v,'e) graph # ('v,'v,'e,'e) gmor) cat).obj /\
           B IN (GraphsTG TG).obj /\ f IN (GraphsTG TG).hom A B ==>
     ?D e m. D IN (GraphsTG TG).obj /\ e IN (GraphsTG TG).hom A D /\
             m IN (GraphsTG TG).hom D B /\
             epi (GraphsTG TG) A D e /\ mono (GraphsTG TG) D B m /\
             (GraphsTG TG).comp A D B m e = f` by
    (rpt strip_tac >>
     mp_tac (ISPECL [``TG : ('v,'e) graph``,
                     ``A : ('v,'e) graph # ('v,'v,'e,'e) gmor``,
                     ``B : ('v,'e) graph # ('v,'v,'e,'e) gmor``,
                     ``f : ('v,'v,'e,'e) gmor``] (CONJUNCT2 fagt_7_1_c6)) >>
     impl_tac >- simp[] >>
     disch_then (strip_assume_tac o CONJUNCT1) >>
     qexistsl_tac [`D`,`e`,`m`] >>
     fs[tg_si_fact_def] >>
     Cases_on `D` >> Cases_on `B` >>
     fs[GraphsTG_def] >>
     qpat_x_assum `!G1 G2 type1 type2 f. _`
       (qspecl_then [`q`,`q'`,`r`,`r'`,`m`] mp_tac) >>
     simp[]) >>
  simp[]
QED
