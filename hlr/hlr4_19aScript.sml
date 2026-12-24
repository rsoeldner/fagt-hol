Theory hlr4_19a

Ancestors hlr4_17b hlr4_17a hlr4_6 hlr4_6t hlr4_27 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_38 catA_1b catA_1 graph2_3 graph2_2b graph2_2 algB_1 pred_set list

(* aux for 4.19: the category Sig of algebraic signatures and signature morphisms *)
Definition Sig_def:
  Sig =
    <| obj := {SIG | wf_sig SIG} ;
       hom := \S1 S2. {f | is_sig_mor S1 S2 f} ;
       id := \SIG. <| fS := (\s. if s IN SIG.sorts then s else ARB) ;
                      fOP := (\op. if op IN sig_ops SIG then op else ARB) |> ;
       comp := \S1 S2 S3 g f.
                 <| fS := (\s. if s IN S1.sorts then g.fS (f.fS s) else ARB) ;
                    fOP := (\op. if op IN sig_ops S1 then g.fOP (f.fOP op) else ARB) |> |>
End

(* aux for 4.19: the domain and codomain of an operation symbol *)
Definition sig_typ_def:
  sig_typ SIG op = @p. op IN SIG.ops p
End

(* aux for 4.19: a signature as a hypergraph, sorts as nodes and operation symbols as edges *)
Definition sig_hg_def:
  sig_hg (SIG : ('a,'b) alg_sig) =
    (<| V := SIG.sorts ; E := sig_ops SIG ;
        s := (\op. FST (sig_typ SIG op)) ; t := (\op. [SND (sig_typ SIG op)]) |>
     : ('a,'b) hgraph)
End

(* aux for 4.19: a signature morphism as a hypergraph morphism *)
Definition sig_hm_def:
  sig_hm (f : ('a,'b,'c,'d) sig_mor) =
    (<| fV := f.fS ; fE := f.fOP |> : ('a,'b,'c,'d) hmor)
End

(* aux for 4.19: a hypergraph with one target per edge as a signature *)
Definition hg_sig_def:
  hg_sig (G : ('a,'b) hgraph) =
    <| sorts := G.V ;
       ops := (\p. {e | e IN G.E /\ G.s e = FST p /\ G.t e = [SND p]}) |>
End

(* aux for 4.19: objects and morphisms of Sig *)
Theorem fagt_4_19_aux_1:
  (!SIG. SIG IN Sig.obj <=> wf_sig SIG) /\
  (!A B f. f IN Sig.hom A B <=> is_sig_mor A B f)
Proof
  simp[Sig_def]
QED

(* aux for 4.19: the declared operation symbols and their typing *)
Theorem fagt_4_19_aux_2:
  (!SIG op. op IN sig_ops SIG <=> ?w s. op IN SIG.ops (w,s)) /\
  (!SIG op w s.
     wf_sig SIG /\ op IN SIG.ops (w,s) ==>
     sig_typ SIG op = (w,s) /\ set w SUBSET SIG.sorts /\ s IN SIG.sorts)
Proof
  conj_tac
  >- (simp[fagt_B_1_ops_def, PULL_EXISTS, pairTheory.EXISTS_PROD])
  >> rpt gen_tac >> strip_tac >> reverse conj_tac
  >- (fs[fagt_B_1_def] >> metis_tac[NOT_IN_EMPTY])
  >> simp[sig_typ_def] >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> Cases_on `x` >> CCONTR_TAC >>
  fs[fagt_B_1_def, IN_DISJOINT] >> metis_tac[pairTheory.PAIR_EQ]
QED

(* aux for 4.19: the hypergraph of a signature is well formed *)
Theorem fagt_4_19_aux_3:
  !SIG. wf_sig SIG ==> wf_hgraph (sig_hg SIG)
Proof
  rw[fagt_4_17_u1_def, sig_hg_def, cj 1 fagt_4_19_aux_2] >>
  drule_all (cj 2 fagt_4_19_aux_2) >> simp[]
QED

(* aux for 4.19: signature morphisms are the hypergraph morphisms of the hypergraphs *)
Theorem fagt_4_19_aux_4:
  !A B f. wf_sig A /\ wf_sig B ==>
          (is_sig_mor A B f <=> is_hmor (sig_hg A) (sig_hg B) (sig_hm f))
Proof
  rpt strip_tac >>
  simp[fagt_4_19_u1_def, fagt_4_17_u1_hmor_def, sig_hg_def, sig_hm_def] >>
  eq_tac >> strip_tac >> asm_simp_tac bool_ss [] >> rpt conj_tac >>
  rpt gen_tac >> rewrite_tac[cj 1 fagt_4_19_aux_2] >> strip_tac
  >- metis_tac[]
  >- (res_tac >> imp_res_tac (cj 2 fagt_4_19_aux_2) >> fs[])
  >- (res_tac >> imp_res_tac (cj 2 fagt_4_19_aux_2) >> fs[])
  >> `op IN sig_ops A` by metis_tac[cj 1 fagt_4_19_aux_2] >>
  `?w' s'. f.fOP op IN B.ops (w',s')` by metis_tac[cj 1 fagt_4_19_aux_2] >>
  imp_res_tac (cj 2 fagt_4_19_aux_2) >>
  rpt (first_x_assum (qspec_then `op` mp_tac)) >> asm_simp_tac (srw_ss()) [] >>
  rpt strip_tac >> gvs[]
QED

(* aux for 4.19: the translation of morphisms is a bijection and respects composition *)
Theorem fagt_4_19_aux_5:
  (!f g. sig_hm f = sig_hm g <=> f = g) /\
  (!x. ?f. x = sig_hm f) /\
  (!A B C g f. sig_hm (Sig.comp A B C g f) =
               HyperGraphs.comp (sig_hg A) (sig_hg B) (sig_hg C) (sig_hm g) (sig_hm f)) /\
  (!A. sig_hm (Sig.id A) = HyperGraphs.id (sig_hg A))
Proof
  simp[sig_hm_def, Sig_def, HyperGraphs_def, sig_hg_def,
       hlr4_6Theory.sig_mor_component_equality,
       hlr4_6Theory.hmor_component_equality] >>
  gen_tac >> qexists_tac `<| fS := x.fV ; fOP := x.fE |>` >> simp[]
QED

(* aux for 4.19: Sig is a category *)
Theorem fagt_4_19_aux_6:
  is_category Sig
Proof
  rewrite_tac[fagt_2_10_def, fagt_4_19_aux_1] >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  imp_res_tac fagt_4_19_aux_3 >>
  rpt (qpat_x_assum `is_sig_mor _ _ _` mp_tac) >>
  asm_simp_tac bool_ss [fagt_4_19_aux_4] >> rpt strip_tac >>
  TRY (irule (iffLR (cj 1 fagt_4_19_aux_5))) >>
  TRY conj_tac >> TRY (irule (iffLR (cj 1 fagt_4_19_aux_5))) >>
  rewrite_tac[cj 3 fagt_4_19_aux_5, cj 4 fagt_4_19_aux_5] >>
  mp_tac (REWRITE_RULE [fagt_2_10_def, fagt_4_17_aux_1] fagt_4_17_aux_9) >>
  strip_tac >> asm_simp_tac bool_ss []
QED
