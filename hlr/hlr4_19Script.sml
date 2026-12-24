Theory hlr4_19

Ancestors hlr4_19b hlr4_19a hlr4_17b hlr4_17a hlr4_6 hlr4_6t hlr4_26c1 hlr4_11c1 hlr4_4 hlr4_1 graph3_20 agraph11_11 catA_1 graph2_2 algB_1 pred_set list

(* aux for 4.19: the class M of injective signature morphisms, each with its
   domain and codomain (morphisms of the tagged category) *)
Definition sig_M_def:
  sig_M =
    {h | ?S1 S2 f. h = (S1,(f,S2)) /\ wf_sig S1 /\ wf_sig S2 /\
                   inj_sig_mor S1 S2 f}
End

(* aux for 4.19: pushouts along injective morphisms in Sig are VK squares *)
Theorem fagt_4_19_aux_21:
  !(A : ('o,'s) alg_sig) B Cc D m f n g.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pushout Sig (A,B,Cc,D) (m,f) (n,g) /\ inj_sig_mor A B m ==>
    is_van_kampen_square Sig A B Cc D m f g n
Proof
  rpt gen_tac >> strip_tac >>
  `wf_sig A /\ wf_sig B /\ wf_sig Cc /\ wf_sig D` by
    fs[fagt_2_16_def, fagt_4_19_aux_1] >>
  `is_van_kampen_square HyperGraphs (sig_hg A) (sig_hg B) (sig_hg Cc) (sig_hg D)
     (sig_hm m) (sig_hm f) (sig_hm g) (sig_hm n)` by
    (irule fagt_4_17_aux_24 >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_19_aux_18, fagt_4_19_aux_19]) >>
  rewrite_tac[fagt_4_1_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> rewrite_tac[fagt_4_19_aux_1] >> strip_tac >>
  qpat_x_assum `is_van_kampen_square HyperGraphs _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then (qspecl_then [`sig_hg A'`,`sig_hg B'`,`sig_hg Cc'`,`sig_hg D'`,
    `sig_hm a`,`sig_hm b`,`sig_hm c`,`sig_hm d`,`sig_hm m'`,`sig_hm f'`,
    `sig_hm g'`,`sig_hm n'`] mp_tac) >>
  impl_tac
  >- (rewrite_tac[fagt_4_17_aux_1, GSYM (cj 3 fagt_4_19_aux_5)] >>
      asm_rewrite_tac[] >>
      metis_tac[fagt_4_19_aux_3, fagt_4_19_aux_4, fagt_4_19_aux_17]) >>
  strip_tac >> eq_tac >> strip_tac
  >- (`is_pushout HyperGraphs (sig_hg A',sig_hg B',sig_hg Cc',sig_hg D')
         (sig_hm m',sig_hm f') (sig_hm n',sig_hm g')` by
        metis_tac[fagt_4_19_aux_18] >>
      conj_tac >> irule fagt_4_19_aux_13 >> asm_rewrite_tac[] >> metis_tac[])
  >> irule fagt_4_19_aux_14 >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_19_aux_17]
QED

(* aux for 4.19: Sig is adhesive *)
Theorem fagt_4_19_aux_22:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  is_adhesive_category (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat)
Proof
  strip_tac >> rewrite_tac[fagt_4_5_def] >> rpt conj_tac
  >- (rpt gen_tac >> rewrite_tac[fagt_4_19_aux_1] >> strip_tac >>
      qspecl_then [`A`,`B`,`Cc`,`m`,`f`] mp_tac fagt_4_19_aux_16 >>
      asm_rewrite_tac[] >> strip_tac >>
      qexistsl_tac [`D`,`f'`,`g'`] >> irule fagt_4_19_aux_14 >> asm_rewrite_tac[])
  >- (rpt gen_tac >> rewrite_tac[fagt_4_19_aux_1] >> strip_tac >>
      qspecl_then [`B`,`Cc`,`D`,`f`,`g`] mp_tac fagt_4_19_aux_15 >>
      asm_rewrite_tac[] >> strip_tac >>
      qexistsl_tac [`A`,`f'`,`g'`] >> irule fagt_4_19_aux_13 >> asm_rewrite_tac[])
  >> rpt gen_tac >> strip_tac >>
  `wf_sig A /\ wf_sig B /\ wf_sig Cc` by fs[fagt_2_16_def, fagt_4_19_aux_1]
  >- (irule fagt_4_19_aux_21 >> asm_rewrite_tac[] >>
      metis_tac[fagt_4_19_aux_20])
  >> irule fagt_4_6_aux_1 >> rewrite_tac[fagt_4_19_aux_6] >>
  irule fagt_4_19_aux_21 >> asm_rewrite_tac[] >>
  metis_tac[fagt_4_19_aux_20, fagt_4_26_c1, fagt_4_19_aux_6]
QED

(* aux for 4.19: the bare class of injective signature morphisms is not a
   class of monomorphisms, so Def 4.9 fails for it *)
Theorem fagt_4_19_aux_23:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  ~is_adhesive_hlr_category
     (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat)
     {f | ?S1 S2. wf_sig S1 /\ wf_sig S2 /\ inj_sig_mor S1 S2 f}
Proof
  strip_tac >> rewrite_tac[fagt_4_9_def] >>
  disch_then (assume_tac o CONJUNCT1) >>
  `?w : 's. w <> ARB` by
    (CCONTR_TAC >> fs[] >> `univ(:'s) = {ARB}` by simp[EXTENSION] >> fs[]) >>
  qabbrev_tac `z = (<| fS := (\v:'s. ARB:'s) ; fOP := (\e:'o. ARB:'o) |> : ('o,'o,'s,'s) sig_mor)` >>
  qabbrev_tac `G0 = (<| sorts := ({}:'s set) ;
                       ops := (\p. ({}:'o set)) |> : ('o,'s) alg_sig)` >>
  qabbrev_tac `G2 = (<| sorts := {w; ARB:'s} ;
                       ops := (\p. ({}:'o set)) |> : ('o,'s) alg_sig)` >>
  `wf_sig G0 /\ wf_sig G2 /\ inj_sig_mor G0 G2 z /\ is_sig_mor G2 G2 z` by
    simp[Abbr `G0`, Abbr `G2`, Abbr `z`, fagt_B_1_def, fagt_B_1_ops_def,
         fagt_4_19_u1_inj_def, fagt_4_19_u1_def] >>
  `mono Sig G2 G2 z` by
    (first_x_assum irule >> rewrite_tac[fagt_4_19_aux_1] >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `inj_sig_mor G2 G2 z` by metis_tac[fagt_4_19_aux_20] >>
  pop_assum mp_tac >>
  simp[Abbr `G2`, Abbr `z`, fagt_4_19_u1_inj_def] >> metis_tac[]
QED

(* Fact 4.19 p91 l6 | deps: Def 4.19-u1, Def 4.9, Fact 4.17, Fact 4.2, Claim 4.11-c1 | proof: own *)
Theorem fagt_4_19:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  is_adhesive_hlr_category
    (tag_cat (Sig : (('o,'o,'s,'s) sig_mor, ('o,'s) alg_sig) cat))
    sig_M
Proof
  strip_tac >> irule fagt_4_11_c1 >>
  simp[fagt_11_11_aux_3, fagt_3_20_aux_1, fagt_4_19_aux_6, fagt_4_19_aux_22] >>
  simp[fagt_11_11_aux_1, PULL_EXISTS, sig_M_def, fagt_11_11_aux_4,
       fagt_4_19_aux_1] >>
  metis_tac[fagt_4_19_aux_20]
QED
