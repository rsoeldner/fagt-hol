Theory hlr4_19b

Ancestors hlr4_19a hlr4_17b hlr4_17a hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_1b catA_1 graph2_3 graph2_2b graph2_2 algB_1 pred_set list

(* aux for 4.19: a hypergraph with one target per edge comes from a signature *)
Theorem fagt_4_19_aux_7:
  !G. wf_hgraph G /\ (!e. e IN G.E ==> ?v. G.t e = [v]) ==>
      wf_sig (hg_sig G) /\ wf_hgraph (sig_hg (hg_sig G)) /\
      (sig_hg (hg_sig G)).V = G.V /\ (sig_hg (hg_sig G)).E = G.E /\
      (!e. e IN G.E ==> (sig_hg (hg_sig G)).s e = G.s e /\
                        (sig_hg (hg_sig G)).t e = G.t e)
Proof
  gen_tac >> strip_tac >>
  `wf_sig (hg_sig G)` by
    (`!e s. e IN G.E /\ G.t e = [s] ==> set (G.s e) SUBSET G.V /\ s IN G.V` by
       (rpt gen_tac >> strip_tac >>
        `set (G.s e) SUBSET G.V /\ set (G.t e) SUBSET G.V` by
          metis_tac[fagt_4_17_u1_def] >> rfs[]) >>
     simp[fagt_B_1_def, hg_sig_def, EXTENSION, IN_DISJOINT] >>
     metis_tac[]) >>
  asm_simp_tac bool_ss [fagt_4_19_aux_3] >>
  `!e. e IN G.E ==> ?v. G.t e = [v] /\ e IN (hg_sig G).ops (G.s e, v)` by
    (rpt strip_tac >> res_tac >> simp[hg_sig_def]) >>
  rpt conj_tac
  >- simp[sig_hg_def, hg_sig_def]
  >- (simp[sig_hg_def, EXTENSION, cj 1 fagt_4_19_aux_2] >> gen_tac >>
      eq_tac >- (simp[hg_sig_def] >> metis_tac[]) >> metis_tac[])
  >> gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  drule_all (cj 2 fagt_4_19_aux_2) >> asm_simp_tac (srw_ss()) [sig_hg_def]
QED

(* aux for 4.19: hypergraphs that agree on nodes and on edges are isomorphic by the identity *)
Theorem fagt_4_19_aux_8:
  !(G1 : ('e,'v) hgraph) G2.
    wf_hgraph G1 /\ wf_hgraph G2 /\ G1.V = G2.V /\ G1.E = G2.E /\
    (!e. e IN G1.E ==> G1.s e = G2.s e /\ G1.t e = G2.t e) ==>
    iso HyperGraphs G1 G2 (HyperGraphs.id G1)
Proof
  rpt strip_tac >> simp[fagt_A_9_def, fagt_4_17_aux_1] >>
  `is_hmor G1 G2 (HyperGraphs.id G1) /\ is_hmor G2 G1 (HyperGraphs.id G1)` by
    (simp[HyperGraphs_def, fagt_4_17_u1_hmor_def] >>
     fs[fagt_4_17_u1_def, fagt_4_17_aux_7] >> metis_tac[fagt_4_17_aux_7]) >>
  asm_rewrite_tac[] >> qexists_tac `HyperGraphs.id G1` >> asm_rewrite_tac[] >>
  simp[HyperGraphs_def, FUN_EQ_THM] >> rw[]
QED

(* aux for 4.19: composing with an identity map *)
Theorem fagt_4_19_aux_9:
  (!(G : ('e,'v) hgraph) (G' : ('e,'v) hgraph) (B : ('e,'v) hgraph) p.
     is_hmor G B p /\ G'.V = G.V /\ G'.E = G.E ==>
     HyperGraphs.comp G' G B p (HyperGraphs.id G') = p) /\
  (!(Cc : ('e,'v) hgraph) (D : ('e,'v) hgraph) (D' : ('e,'v) hgraph) q.
     is_hmor Cc D q ==> HyperGraphs.comp Cc D D' (HyperGraphs.id D) q = q)
Proof
  rw[HyperGraphs_def, hlr4_6Theory.hmor_component_equality, FUN_EQ_THM,
     fagt_4_17_u1_hmor_def] >> rw[] >> metis_tac[]
QED

(* aux for 4.19: the translation maps isomorphisms to isomorphisms *)
Theorem fagt_4_19_aux_10:
  !A B d. iso Sig A B d ==> iso HyperGraphs (sig_hg A) (sig_hg B) (sig_hm d)
Proof
  rw[fagt_A_9_def, fagt_4_19_aux_1, fagt_4_17_aux_1, fagt_4_19_aux_3]
  >- metis_tac[fagt_4_19_aux_4]
  >> qexists_tac `sig_hm j` >>
  rewrite_tac[GSYM (cj 3 fagt_4_19_aux_5), GSYM (cj 4 fagt_4_19_aux_5)] >>
  asm_rewrite_tac[] >> metis_tac[fagt_4_19_aux_4]
QED

(* aux for 4.19: equations between composites, translated *)
Theorem fagt_4_19_aux_11:
  !A B C g f h.
    Sig.comp A B C g f = h <=>
    HyperGraphs.comp (sig_hg A) (sig_hg B) (sig_hg C) (sig_hm g) (sig_hm f) = sig_hm h
Proof
  rewrite_tac[GSYM (cj 3 fagt_4_19_aux_5), cj 1 fagt_4_19_aux_5]
QED

(* aux for 4.19: unique morphisms, translated *)
Theorem fagt_4_19_aux_12:
  !(X : ('a,'b) hgraph) (A : ('c,'d) hgraph) P.
    (?!x. is_hmor X A (sig_hm x) /\ P (sig_hm x)) <=> (?!y. is_hmor X A y /\ P y)
Proof
  rpt gen_tac >> simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
  metis_tac[fagt_4_19_aux_5]
QED

(* aux for 4.19: a square of signatures whose hypergraphs form a pullback *)
Theorem fagt_4_19_aux_13:
  !A B C D f g f' g'.
    wf_sig A /\ wf_sig B /\ wf_sig C /\ wf_sig D /\
    is_pullback HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
      (sig_hm f,sig_hm g) (sig_hm f',sig_hm g') ==>
    is_pullback Sig (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_22_def, fagt_4_17_aux_1] >> strip_tac >>
  asm_simp_tac bool_ss [fagt_4_19_aux_1, fagt_4_19_aux_4, fagt_4_19_aux_11,
                        cj 3 fagt_4_19_aux_5] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`sig_hg X`,`sig_hg A`,
    `\y. HyperGraphs.comp (sig_hg X) (sig_hg A) (sig_hg B) (sig_hm f') y = sig_hm h /\
         HyperGraphs.comp (sig_hg X) (sig_hg A) (sig_hg C) (sig_hm g') y = sig_hm k`]
    (mp_tac o BETA_RULE) fagt_4_19_aux_12 >>
  disch_then (fn th => rewrite_tac[th]) >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4]
QED

(* aux for 4.19: a square of signatures whose hypergraphs form a pushout *)
Theorem fagt_4_19_aux_14:
  !A B C D f g f' g'.
    wf_sig A /\ wf_sig B /\ wf_sig C /\ wf_sig D /\
    is_pushout HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
      (sig_hm f,sig_hm g) (sig_hm f',sig_hm g') ==>
    is_pushout Sig (A,B,C,D) (f,g) (f',g')
Proof
  rpt gen_tac >> rewrite_tac[fagt_2_16_def, fagt_4_17_aux_1] >> strip_tac >>
  asm_simp_tac bool_ss [fagt_4_19_aux_1, fagt_4_19_aux_4, fagt_4_19_aux_11,
                        cj 3 fagt_4_19_aux_5] >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`sig_hg D`,`sig_hg X`,
    `\y. HyperGraphs.comp (sig_hg B) (sig_hg D) (sig_hg X) y (sig_hm g') = sig_hm h /\
         HyperGraphs.comp (sig_hg C) (sig_hg D) (sig_hg X) y (sig_hm f') = sig_hm k`]
    (mp_tac o BETA_RULE) fagt_4_19_aux_12 >>
  disch_then (fn th => rewrite_tac[th]) >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4]
QED

(* aux for 4.19: pullbacks of signatures exist and are pullbacks of hypergraphs *)
Theorem fagt_4_19_aux_15:
  !(B : ('s,'o) alg_sig) C D f g.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    wf_sig B /\ wf_sig C /\ wf_sig D /\ is_sig_mor C D f /\ is_sig_mor B D g ==>
    ?A f' g'.
      wf_sig A /\
      is_pullback HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
        (sig_hm f,sig_hm g) (sig_hm f',sig_hm g')
Proof
  rpt strip_tac >>
  qspecl_then [`sig_hg B`,`sig_hg C`,`sig_hg D`,`sig_hm f`,`sig_hm g`]
    mp_tac fagt_4_17_aux_16 >>
  impl_tac >- metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4] >> strip_tac >>
  `wf_hgraph A /\ is_hmor A (sig_hg B) f' /\ is_hmor A (sig_hg C) g'` by
    fs[fagt_2_22_def, fagt_4_17_aux_1] >>
  `!e. e IN A.E ==> ?v. A.t e = [v]` by
    (rpt strip_tac >>
     `MAP f'.fV (A.t e) = (sig_hg B).t (f'.fE e)` by fs[fagt_4_17_u1_hmor_def] >>
     fs[sig_hg_def, MAP_EQ_SING]) >>
  drule_all fagt_4_19_aux_7 >> strip_tac >>
  qabbrev_tac `G = sig_hg (hg_sig A)` >>
  `iso HyperGraphs G A (HyperGraphs.id G)` by
    (irule fagt_4_19_aux_8 >> asm_simp_tac bool_ss []) >>
  qspecl_then [`HyperGraphs`,`A`,`G`,`sig_hg B`,`sig_hg C`,`sig_hg D`,`sig_hm f`,
               `sig_hm g`,`f'`,`g'`,`HyperGraphs.id G`] mp_tac fagt_4_15_c4_aux_pbiso >>
  asm_rewrite_tac[fagt_4_17_aux_9] >>
  `HyperGraphs.comp G A (sig_hg B) f' (HyperGraphs.id G) = f' /\
   HyperGraphs.comp G A (sig_hg C) g' (HyperGraphs.id G) = g'` by
    (conj_tac >> irule (cj 1 fagt_4_19_aux_9) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> strip_tac >>
  `?f1 g1. f' = sig_hm f1 /\ g' = sig_hm g1` by metis_tac[fagt_4_19_aux_5] >>
  qexistsl_tac [`hg_sig A`,`f1`,`g1`] >> gvs[]
QED

(* aux for 4.19: pushouts of signatures exist and are pushouts of hypergraphs *)
Theorem fagt_4_19_aux_16:
  !(A : ('s,'o) alg_sig) B C f g.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    wf_sig A /\ wf_sig B /\ wf_sig C /\ is_sig_mor A B f /\ is_sig_mor A C g ==>
    ?D f' g'.
      wf_sig D /\
      is_pushout HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
        (sig_hm f,sig_hm g) (sig_hm f',sig_hm g')
Proof
  rpt strip_tac >>
  qspecl_then [`sig_hg A`,`sig_hg B`,`sig_hg C`,`sig_hm f`,`sig_hm g`]
    mp_tac fagt_4_17_aux_21 >>
  impl_tac >- metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4] >> strip_tac >>
  `wf_hgraph D /\ is_hmor (sig_hg C) D f' /\ is_hmor (sig_hg B) D g'` by
    fs[fagt_2_16_def, fagt_4_17_aux_1] >>
  `!e. e IN D.E ==> ?v. D.t e = [v]` by
    (rpt strip_tac >>
     qspecl_then [`(sig_hg A).E`,`(sig_hg B).E`,`(sig_hg C).E`,`D.E`,`(sig_hm f).fE`,
                  `(sig_hm g).fE`,`f'.fE`,`g'.fE`] mp_tac fagt_4_17_aux_19 >>
     asm_rewrite_tac[] >>
     disch_then (qspec_then `e` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
     pop_assum (SUBST_ALL_TAC o SYM)
     >- (`D.t (g'.fE b) = MAP g'.fV ((sig_hg B).t b)` by fs[fagt_4_17_u1_hmor_def] >>
         fs[sig_hg_def])
     >> `D.t (f'.fE c) = MAP f'.fV ((sig_hg C).t c)` by fs[fagt_4_17_u1_hmor_def] >>
     fs[sig_hg_def]) >>
  drule_all fagt_4_19_aux_7 >> strip_tac >>
  qabbrev_tac `G = sig_hg (hg_sig D)` >>
  `iso HyperGraphs D G (HyperGraphs.id D)` by
    (irule fagt_4_19_aux_8 >> asm_simp_tac bool_ss []) >>
  qspecl_then [`HyperGraphs`,`sig_hg A`,`sig_hg B`,`sig_hg C`,`D`,`G`,`sig_hm f`,
               `sig_hm g`,`f'`,`g'`,`HyperGraphs.id D`] mp_tac (cj 2 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_4_17_aux_9] >>
  `HyperGraphs.comp (sig_hg C) D G (HyperGraphs.id D) f' = f' /\
   HyperGraphs.comp (sig_hg B) D G (HyperGraphs.id D) g' = g'` by
    (conj_tac >> irule (cj 2 fagt_4_19_aux_9) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> strip_tac >>
  `?f1 g1. f' = sig_hm f1 /\ g' = sig_hm g1` by metis_tac[fagt_4_19_aux_5] >>
  qexistsl_tac [`hg_sig D`,`f1`,`g1`] >> gvs[]
QED

(* aux for 4.19: a pullback of signatures is a pullback of hypergraphs *)
Theorem fagt_4_19_aux_17:
  !(A : ('s,'o) alg_sig) B C D f g f' g'.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pullback Sig (A,B,C,D) (f,g) (f',g') ==>
    is_pullback HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
      (sig_hm f,sig_hm g) (sig_hm f',sig_hm g')
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig B /\ wf_sig C /\ wf_sig D /\ is_sig_mor C D f /\ is_sig_mor B D g` by
    fs[fagt_2_22_def, fagt_4_19_aux_1] >>
  `?P p1 p2. wf_sig P /\
      is_pullback HyperGraphs (sig_hg P,sig_hg B,sig_hg C,sig_hg D)
        (sig_hm f,sig_hm g) (sig_hm p1,sig_hm p2)` by metis_tac[fagt_4_19_aux_15] >>
  `is_pullback Sig (P,B,C,D) (f,g) (p1,p2)` by
    (irule fagt_4_19_aux_13 >> asm_rewrite_tac[]) >>
  qspecl_then [`Sig`,`P`,`A`,`B`,`C`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
    mp_tac (cj 1 fagt_2_27) >>
  asm_rewrite_tac[fagt_4_19_aux_6] >> strip_tac >>
  imp_res_tac fagt_4_19_aux_10 >>
  rpt (qpat_x_assum `Sig.comp _ _ _ _ _ = _` (SUBST1_TAC o SYM)) >>
  rewrite_tac[cj 3 fagt_4_19_aux_5] >>
  irule fagt_4_15_c4_aux_pbiso >> asm_rewrite_tac[fagt_4_17_aux_9]
QED

(* aux for 4.19: a pushout of signatures is a pushout of hypergraphs *)
Theorem fagt_4_19_aux_18:
  !(A : ('s,'o) alg_sig) B C D f g f' g'.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pushout Sig (A,B,C,D) (f,g) (f',g') ==>
    is_pushout HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg D)
      (sig_hm f,sig_hm g) (sig_hm f',sig_hm g')
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig A /\ wf_sig B /\ wf_sig C /\ is_sig_mor A B f /\ is_sig_mor A C g` by
    fs[fagt_2_16_def, fagt_4_19_aux_1] >>
  `?P p1 p2. wf_sig P /\
      is_pushout HyperGraphs (sig_hg A,sig_hg B,sig_hg C,sig_hg P)
        (sig_hm f,sig_hm g) (sig_hm p1,sig_hm p2)` by metis_tac[fagt_4_19_aux_16] >>
  `is_pushout Sig (A,B,C,P) (f,g) (p1,p2)` by
    (irule fagt_4_19_aux_14 >> asm_rewrite_tac[]) >>
  qspecl_then [`Sig`,`A`,`B`,`C`,`P`,`D`,`f`,`g`,`p1`,`p2`,`f'`,`g'`]
    mp_tac (cj 1 fagt_A_18_c1) >>
  asm_rewrite_tac[fagt_4_19_aux_6] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qpat_x_assum `!x x'. _` kall_tac >>
  imp_res_tac fagt_4_19_aux_10 >>
  rpt (qpat_x_assum `Sig.comp _ _ _ _ _ = _` (SUBST1_TAC o SYM)) >>
  rewrite_tac[cj 3 fagt_4_19_aux_5] >>
  irule (cj 2 fagt_A_18_c1) >> asm_rewrite_tac[fagt_4_17_aux_9]
QED

(* aux for 4.19: injective signature morphisms are injective hypergraph morphisms *)
Theorem fagt_4_19_aux_19:
  !A B m. wf_sig A /\ wf_sig B ==>
          (inj_sig_mor A B m <=> inj_hmor (sig_hg A) (sig_hg B) (sig_hm m))
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [fagt_4_19_u1_inj_def, fagt_4_17_u1_inj_def,
                        fagt_4_19_aux_4] >>
  simp[sig_hg_def, sig_hm_def]
QED

(* aux for 4.19: the monomorphisms of Sig are the injective morphisms *)
Theorem fagt_4_19_aux_20:
  !(A : ('s,'o) alg_sig) B m.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\ wf_sig A /\ wf_sig B ==>
    (mono Sig A B m <=> inj_sig_mor A B m)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [fagt_4_19_aux_19] >>
  imp_res_tac fagt_4_19_aux_3 >>
  eq_tac >> strip_tac
  >- (`is_sig_mor A B m` by fs[fagt_A_12_def, fagt_4_19_aux_1] >>
      `is_pullback Sig (A,A,A,B) (m,m) (Sig.id A,Sig.id A)` by
        (irule (cj 3 fagt_4_27 |> SIMP_RULE bool_ss [PULL_FORALL, AND_IMP_INTRO]) >>
         asm_rewrite_tac[fagt_4_19_aux_6, fagt_4_19_aux_1]) >>
      drule_at Any fagt_4_19_aux_17 >> asm_rewrite_tac[cj 4 fagt_4_19_aux_5] >>
      strip_tac >>
      `is_hmor (sig_hg A) (sig_hg B) (sig_hm m)` by metis_tac[fagt_4_19_aux_4] >>
      drule_at Any fagt_4_17_aux_18 >> asm_rewrite_tac[fagt_4_17_aux_4] >>
      strip_tac >>
      qpat_x_assum `is_pullback Sets ((sig_hg A).V,_,_,_) _ _`
        (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
      qpat_x_assum `is_pullback Sets ((sig_hg A).E,_,_,_) _ _`
        (strip_assume_tac o MATCH_MP fagt_4_17_aux_11) >>
      asm_rewrite_tac[fagt_4_17_u1_inj_def] >>
      `(!x. x IN (sig_hg A).V ==> Sets.id (sig_hg A).V x = x) /\
       (!x. x IN (sig_hg A).E ==> Sets.id (sig_hg A).E x = x)` by simp[Sets_def] >>
      metis_tac[])
  >> `mono HyperGraphs (sig_hg A) (sig_hg B) (sig_hm m)` by
       metis_tac[fagt_4_17_aux_23] >>
  fs[fagt_A_12_def, fagt_4_19_aux_1, fagt_4_17_aux_1] >>
  conj_tac >- metis_tac[fagt_4_19_aux_4] >>
  rpt gen_tac >> rewrite_tac[fagt_4_19_aux_11, cj 3 fagt_4_19_aux_5] >>
  strip_tac >> irule (iffLR (cj 1 fagt_4_19_aux_5)) >>
  first_x_assum irule >> asm_rewrite_tac[] >>
  qexists_tac `sig_hg A'` >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4]
QED
