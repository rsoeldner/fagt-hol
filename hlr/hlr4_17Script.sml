Theory hlr4_17

Ancestors hlr4_17b hlr4_17a hlr4_6 hlr4_11c1 hlr4_4 graph3_20 agraph11_11 catA_1 pred_set list

(* aux for 4.17: the class M of injective hypergraph morphisms, each with its
   domain and codomain (morphisms of the tagged category) *)
Definition hgraphs_M_def:
  hgraphs_M =
    {h | ?G1 G2 f. h = (G1,(f,G2)) /\ wf_hgraph G1 /\ wf_hgraph G2 /\
                   inj_hmor G1 G2 f}
End

(* aux for 4.17: the bare class of injective hypergraph morphisms is not a
   class of monomorphisms, so Def 4.9 fails for it *)
Theorem fagt_4_17_aux_26:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  ~is_adhesive_hlr_category
     (HyperGraphs : (('e,'e,'v,'v) hmor, ('e,'v) hgraph) cat)
     {f | ?G1 G2. wf_hgraph G1 /\ wf_hgraph G2 /\ inj_hmor G1 G2 f}
Proof
  strip_tac >> rewrite_tac[fagt_4_9_def] >>
  disch_then (assume_tac o CONJUNCT1) >>
  `?w : 'v. w <> ARB` by
    (CCONTR_TAC >> fs[] >> `univ(:'v) = {ARB}` by simp[EXTENSION] >> fs[]) >>
  qabbrev_tac `z = (<| fV := (\v:'v. ARB:'v) ; fE := (\e:'e. ARB:'e) |> : ('e,'e,'v,'v) hmor)` >>
  qabbrev_tac `G0 = (<| V := ({}:'v set) ; E := ({}:'e set) ;
                       s := (\e:'e. []:'v list) ; t := (\e:'e. []:'v list) |> : ('e,'v) hgraph)` >>
  qabbrev_tac `G2 = (<| V := {w; ARB:'v} ; E := ({}:'e set) ;
                       s := (\e:'e. []:'v list) ; t := (\e:'e. []:'v list) |> : ('e,'v) hgraph)` >>
  `wf_hgraph G0 /\ wf_hgraph G2 /\ inj_hmor G0 G2 z /\ is_hmor G2 G2 z` by
    simp[Abbr `G0`, Abbr `G2`, Abbr `z`, fagt_4_17_u1_def,
         fagt_4_17_u1_inj_def, fagt_4_17_u1_hmor_def] >>
  `mono HyperGraphs G2 G2 z` by
    (first_x_assum irule >> rewrite_tac[fagt_4_17_aux_1] >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `inj_hmor G2 G2 z` by metis_tac[fagt_4_17_aux_23] >>
  pop_assum mp_tac >>
  simp[Abbr `G2`, Abbr `z`, fagt_4_17_u1_inj_def] >> metis_tac[]
QED

(* Fact 4.17 p90 l17 | deps: Def 4.17-u1, Def 4.9, Def 4.5, Def 4.1, Fact 4.2, Thm 4.6, Claim 4.11-c1, Thm 4.15, Claim 4.26-c1, Fact 4.27, Fact 2.15, Fact 2.17, Fact 2.20, Fact 2.23, Fact 2.27, Claim A.18-c1, Lem A.38, Thm 11.11, Thm 3.20 | proof: own *)
Theorem fagt_4_17:
  INFINITE univ(:'v) /\ INFINITE univ(:'e) ==>
  is_adhesive_hlr_category
    (tag_cat (HyperGraphs : (('e,'e,'v,'v) hmor, ('e,'v) hgraph) cat))
    hgraphs_M
Proof
  strip_tac >> irule fagt_4_11_c1 >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1, fagt_4_17_aux_9, fagt_4_17_aux_25] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, hgraphs_M_def, fagt_11_11_aux_4,
       fagt_4_17_aux_1] >>
  metis_tac[fagt_4_17_aux_23]
QED
