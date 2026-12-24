Theory hlr7_1c1

Ancestors catA_14 hlr7_1c6 hlr7_1c5 hlr7_1c2 hlr6_29u1 hlr4_16 graph3_20 agraph11_11 graph2_2 graph2_1 catA_1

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

(* aux for 7.1-c1: tagged epi-M' factorizations are the epi-mono ones of C *)
Theorem fagt_7_1_c1_aux_6:
  !C A B D e m f.
    is_em_fact (tag_cat C) {h | ?X Y. epi (tag_cat C) X Y h} (tag_mono C)
      A B D (A,(e,D)) (D,(m,B)) (A,(f,B)) <=>
    is_epi_mono_fact C A B D e m f
Proof
  rw[is_em_fact_def, is_epi_mono_fact_def, fagt_11_11_aux_1, tag_mono_def,
     fagt_7_1_c1_aux_2, fagt_11_11_aux_4] >>
  eq_tac >> strip_tac >> gvs[]
  >- (qpat_x_assum `epi (tag_cat C) _ _ _` mp_tac >>
      simp[fagt_A_12_epi_def, fagt_11_11_aux_1] >> strip_tac >>
      gvs[] >> rpt strip_tac >>
      first_x_assum (qspecl_then [`Cc`,`(D,(f,Cc))`,`(D,(g,Cc))`] mp_tac) >>
      simp[])
  >> qexistsl_tac [`A`,`D`] >> simp[fagt_7_1_c1_aux_2]
QED

(* aux for 7.1-c1: a factorization in tag_cat C is made of tagged morphisms of C *)
Theorem fagt_7_1_c1_aux_7:
  !C E Mp A B D e m f.
    is_em_fact (tag_cat C) E Mp A B D e m f ==>
    ?e0 m0 f0. e = (A,(e0,D)) /\ m = (D,(m0,B)) /\ f = (A,(f0,B))
Proof
  rw[is_em_fact_def, fagt_11_11_aux_1] >> metis_tac[]
QED

(* aux for 7.1-c1: an epi-mono factorization of C gives an epi-M' one of tag_cat C *)
Theorem fagt_7_1_c1_aux_5:
  !(C : ('o,'m) cat).
    has_epi_mono_factorization C ==>
    has_em_factorization (tag_cat C) {h | ?A B. epi (tag_cat C) A B h} (tag_mono C)
Proof
  gen_tac >> rewrite_tac[has_epi_mono_factorization_def, fagt_A_15_def] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> fs[fagt_11_11_aux_1] >>
      gvs[] >>
      qpat_x_assum `!A B f. _ ==> ?D e m. _` (qspecl_then [`A`,`B`,`f'`] mp_tac) >>
      simp[] >> strip_tac >>
      qexistsl_tac [`D`,`(A,(e,D))`,`(D,(m,B))`] >>
      simp[fagt_7_1_c1_aux_6])
  >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_em_fact _ _ _ _ _ D e m f`
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP fagt_7_1_c1_aux_7 th)) >>
  qpat_x_assum `is_em_fact _ _ _ _ _ D' e' m' f`
    (fn th => assume_tac th >> strip_assume_tac
       (MATCH_MP fagt_7_1_c1_aux_7 th)) >>
  gvs[] >>
  `A IN C.obj /\ B IN C.obj` by fs[fagt_11_11_aux_1] >>
  fs[fagt_7_1_c1_aux_6] >>
  first_x_assum (qspecl_then [`A`,`B`,`f0`,`D`,`D'`,`e0`,`m0`,`e0'`,`m0'`] mp_tac) >>
  impl_tac >- (fs[fagt_11_11_aux_1] >> simp[]) >>
  strip_tac >> qexists_tac `(D,(i,D'))` >>
  simp[fagt_11_11_aux_5, fagt_11_11_aux_1] >> asm_rewrite_tac[]
QED

(* aux for 7.1-c1: the five properties for a tagged category with a tagged factorization *)
Theorem fagt_7_1_c1_aux_4:
  !(C : ('o,'m) cat).
    is_category C /\ is_adhesive_category C /\ has_binary_coproducts C /\
    has_epi_mono_factorization C ==>
    has_binary_coproducts (tag_cat C) /\
    has_em_factorization (tag_cat C) {h | ?A B. epi (tag_cat C) A B h} (tag_mono C) /\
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
  >- metis_tac[fagt_7_1_c1_aux_5]
  >> (metis_tac[fagt_7_1_c1_aux_3, fagt_11_11_aux_3, fagt_3_20_aux_2])
QED

(* aux for 7.1-c1: properties (1)-(5) of the book for a category and its class M' *)
Definition c71_props_def:
  c71_props (C : ('o,'m) cat) Mp <=>
    has_binary_coproducts C /\
    has_em_factorization C {h | ?A B. epi C A B h} Mp /\
    mprime_comp_decomp_closed C Mp /\
    mprime_pushpull_closed_along_M C Mp Mp /\
    mprime_po_pb_decomp C Mp Mp
End

(* aux for 7.1-c1: epimorphisms of Graphs are the surjective morphisms *)
Theorem fagt_7_1_c1_aux_9:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(G1 : ('v,'e) graph) G2 f. wf_graph G1 /\ wf_graph G2 ==>
     (epi Graphs G1 G2 f <=> gmor_surj G1 G2 f)
Proof
  strip_tac >> mp_tac fagt_A_14 >> simp[] >> metis_tac[]
QED

(* aux for 7.1-c1: monomorphisms of Graphs are the injective morphisms *)
Theorem fagt_7_1_c1_aux_10:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(G1 : ('v,'e) graph) G2 f. wf_graph G1 /\ wf_graph G2 ==>
     (mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)
Proof
  strip_tac >> mp_tac fagt_A_14 >> simp[]
QED

(* aux for 7.1-c1: an epi-mono factorization in Graphs is a surjective-injective one *)
Theorem fagt_7_1_c1_aux_11:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(A : ('v,'e) graph) B D e m f.
    A IN Graphs.obj /\ B IN Graphs.obj /\ f IN Graphs.hom A B ==>
    (is_epi_mono_fact Graphs A B D e m f <=> g_si_fact A B D e m f)
Proof
  rpt strip_tac >>
  `wf_graph A /\ wf_graph B` by fs[Graphs_def] >>
  rw[is_epi_mono_fact_def, g_si_fact_def] >> eq_tac >> strip_tac >>
  `wf_graph D` by fs[Graphs_def] >>
  `epi Graphs A D e <=> gmor_surj A D e` by metis_tac[fagt_7_1_c1_aux_9] >>
  `mono Graphs D B m <=> gmor_inj D B m` by metis_tac[fagt_7_1_c1_aux_10] >>
  gvs[]
QED

(* aux for 7.1-c1: Graphs has an epi-mono factorization, unique up to iso *)
Theorem fagt_7_1_c1_aux_8:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  has_epi_mono_factorization (Graphs : (('v,'v,'e,'e) gmor, ('v,'e) graph) cat)
Proof
  strip_tac >>
  rewrite_tac[has_epi_mono_factorization_def] >> conj_tac
  >- (rpt strip_tac >>
      mp_tac (Q.SPECL [`A`,`B`,`f`] (CONJUNCT1 fagt_7_1_c6)) >> simp[] >>
      strip_tac >>
      qexistsl_tac [`D`,`e`,`m`] >>
      mp_tac (Q.SPECL [`A`,`B`,`D`,`e`,`m`,`f`]
                (UNDISCH fagt_7_1_c1_aux_11)) >> simp[])
  >> rpt strip_tac >>
  mp_tac (Q.SPECL [`A`,`B`,`f`] (CONJUNCT1 fagt_7_1_c6)) >> simp[] >>
  strip_tac >>
  qpat_x_assum `!D D' e m e' m'. g_si_fact _ _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`D`,`D'`,`e`,`m`,`e'`,`m'`] mp_tac) >>
  mp_tac (Q.SPECL [`A`,`B`,`D`,`e`,`m`,`f`] (UNDISCH fagt_7_1_c1_aux_11)) >>
  mp_tac (Q.SPECL [`A`,`B`,`D'`,`e'`,`m'`,`f`] (UNDISCH fagt_7_1_c1_aux_11)) >>
  simp[]
QED

(* aux for 7.1-c1: epimorphisms of typed graphs are the surjective morphisms *)
Theorem fagt_7_1_c1_aux_16:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) (G1 : ('v,'e) graph) (G2 : ('v,'e) graph)
   (type1 : ('v,'v,'e,'e) gmor) (type2 : ('v,'v,'e,'e) gmor)
   (f : ('v,'v,'e,'e) gmor).
    wf_graph G1 /\ is_typed_graph TG G1 type1 /\
    wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
    (epi (GraphsTG TG) (G1,type1) (G2,type2) f <=>
       is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_surj G1 G2 f)
Proof
  strip_tac >> assume_tac (List.nth (CONJUNCTS (INST_TYPE [``:'vt`` |-> ``:'v``, ``:'et`` |-> ``:'e``] fagt_A_14), 5)) >> fs[]
QED

(* aux for 7.1-c1: monomorphisms of typed graphs are the injective morphisms *)
Theorem fagt_7_1_c1_aux_17:
  !(TG : ('v,'e) graph) (G1 : ('v,'e) graph) (G2 : ('v,'e) graph)
   (type1 : ('v,'v,'e,'e) gmor) (type2 : ('v,'v,'e,'e) gmor)
   (f : ('v,'v,'e,'e) gmor).
    wf_graph G1 /\ is_typed_graph TG G1 type1 /\
    wf_graph G2 /\ is_typed_graph TG G2 type2 ==>
    (mono (GraphsTG TG) (G1,type1) (G2,type2) f <=>
       is_typed_gmor TG G1 type1 G2 type2 f /\ gmor_inj G1 G2 f)
Proof
  assume_tac (List.nth (CONJUNCTS (INST_TYPE [``:'vt`` |-> ``:'v``, ``:'et`` |-> ``:'e``] fagt_A_14), 4)) >> fs[]
QED

(* aux for 7.1-c1: membership in Graphs_TG *)
Theorem fagt_7_1_c1_aux_18:
  (!TG (P : ('v,'e) graph # ('v,'v,'e,'e) gmor).
     P IN (GraphsTG TG).obj <=>
     wf_graph (FST P) /\ is_typed_graph TG (FST P) (SND P)) /\
  (!TG P Q f. f IN (GraphsTG TG).hom P Q <=>
     is_typed_gmor TG (FST P) (SND P) (FST Q) (SND Q) f)
Proof
  simp[GraphsTG_def]
QED

(* aux for 7.1-c1: epimorphisms of Graphs_TG are the surjective morphisms *)
Theorem fagt_7_1_c1_aux_13:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) (A : ('v,'e) graph # ('v,'v,'e,'e) gmor) (B : ('v,'e) graph # ('v,'v,'e,'e) gmor) (f : ('v,'v,'e,'e) gmor).
    A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\ f IN (GraphsTG TG).hom A B ==>
    (epi (GraphsTG TG) A B f <=> gmor_surj (FST A) (FST B) f)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `A` >> Cases_on `B` >>
  gvs[fagt_7_1_c1_aux_18] >>
  metis_tac[UNDISCH fagt_7_1_c1_aux_16, fagt_2_6_mor_def]
QED

(* aux for 7.1-c1: monomorphisms of Graphs_TG are the injective morphisms *)
Theorem fagt_7_1_c1_aux_14:
  !(TG : ('v,'e) graph) (A : ('v,'e) graph # ('v,'v,'e,'e) gmor) (B : ('v,'e) graph # ('v,'v,'e,'e) gmor) (f : ('v,'v,'e,'e) gmor).
    A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\ f IN (GraphsTG TG).hom A B ==>
    (mono (GraphsTG TG) A B f <=> gmor_inj (FST A) (FST B) f)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `A` >> Cases_on `B` >>
  gvs[fagt_7_1_c1_aux_18] >>
  metis_tac[fagt_7_1_c1_aux_17, fagt_2_6_mor_def]
QED

(* aux for 7.1-c1: epi-mono factorizations in Graphs_TG are surjective-injective ones *)
Theorem fagt_7_1_c1_aux_12:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !(TG : ('v,'e) graph) (A : ('v,'e) graph # ('v,'v,'e,'e) gmor) (B : ('v,'e) graph # ('v,'v,'e,'e) gmor) (D : ('v,'e) graph # ('v,'v,'e,'e) gmor) (e : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor) (f : ('v,'v,'e,'e) gmor).
    A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\ f IN (GraphsTG TG).hom A B ==>
    (is_epi_mono_fact (GraphsTG TG) A B D e m f <=> tg_si_fact TG A B D e m f)
Proof
  rpt strip_tac >>
  rw[is_epi_mono_fact_def, tg_si_fact_def] >> eq_tac >> strip_tac >>
  `D IN (GraphsTG TG).obj` by gvs[] >>
  `epi (GraphsTG TG) A D e <=> gmor_surj (FST A) (FST D) e` by
    metis_tac[fagt_7_1_c1_aux_13] >>
  `mono (GraphsTG TG) D B m <=> gmor_inj (FST D) (FST B) m` by
    metis_tac[fagt_7_1_c1_aux_14] >>
  gvs[]
QED

(* aux for 7.1-c1: Graphs_TG has an epi-mono factorization, unique up to iso *)
Theorem fagt_7_1_c1_aux_15:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  !TG : ('v,'e) graph.
    has_epi_mono_factorization
      (GraphsTG TG : (('v,'v,'e,'e) gmor, ('v,'e) graph # ('v,'v,'e,'e) gmor) cat)
Proof
  strip_tac >> gen_tac >>
  `!(A : ('v,'e) graph # ('v,'v,'e,'e) gmor) (B : ('v,'e) graph # ('v,'v,'e,'e) gmor) (D : ('v,'e) graph # ('v,'v,'e,'e) gmor) (e : ('v,'v,'e,'e) gmor) (m : ('v,'v,'e,'e) gmor) (f : ('v,'v,'e,'e) gmor).
     A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\
                 f IN (GraphsTG TG).hom A B ==>
     (is_epi_mono_fact (GraphsTG TG) A B D e m f <=> tg_si_fact TG A B D e m f)` by
    (rpt strip_tac >> metis_tac[UNDISCH fagt_7_1_c1_aux_12]) >>
  `!(A : ('v,'e) graph # ('v,'v,'e,'e) gmor) (B : ('v,'e) graph # ('v,'v,'e,'e) gmor) (f : ('v,'v,'e,'e) gmor).
     A IN (GraphsTG TG).obj /\ B IN (GraphsTG TG).obj /\
           f IN (GraphsTG TG).hom A B ==>
     (?D e m. tg_si_fact TG A B D e m f) /\
     (!D D' e m e' m'. tg_si_fact TG A B D e m f /\ tg_si_fact TG A B D' e' m' f ==>
        ?i. iso (GraphsTG TG) D D' i /\
            (GraphsTG TG).comp A D D' i e = e' /\
            (GraphsTG TG).comp D D' B m' i = m)` by metis_tac[fagt_7_1_c6] >>
  rewrite_tac[has_epi_mono_factorization_def] >> conj_tac
  >- (rpt strip_tac >> metis_tac[])
  >> rpt strip_tac >> metis_tac[]
QED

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
  mp_tac (INST_TYPE [``:'e`` |-> ``:'v``, ``:'v`` |-> ``:'e``] fagt_4_16) >>
  mp_tac (INST_TYPE [``:'e`` |-> ``:'v``, ``:'v`` |-> ``:'e``] fagt_7_1_c5) >>
  simp[] >> ntac 2 strip_tac >>
  conj_tac
  >- (rewrite_tac[c71_props_def] >> irule fagt_7_1_c1_aux_4 >>
      simp[fagt_2_12_c2, fagt_7_1_c1_aux_8])
  >> rpt strip_tac >>
  rewrite_tac[c71_props_def] >> irule fagt_7_1_c1_aux_4 >>
  simp[fagt_2_12_c3, fagt_7_1_c1_aux_15]
QED
