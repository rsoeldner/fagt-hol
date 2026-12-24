Theory hlr4_24e

Ancestors hlr4_24d hlr4_24c hlr4_24b hlr4_24a hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 hlr4_26c1 hlr4_1 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

(* aux for 4.24: membership in the tagged strict morphisms *)
Theorem fagt_4_24_aux_41:
  (A,(f,B)) IN spec_strictM <=> is_spec A /\ is_spec B /\ strict_spec_mor A B f
Proof
  simp[spec_strictM_def]
QED

(* aux for 4.24: injective specification morphisms are monomorphisms of Spec *)
Theorem fagt_4_24_aux_42:
  !(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) B f.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_spec A /\ is_spec B /\ strict_spec_mor A B f ==> mono Spec A B f
Proof
  rpt gen_tac >> PairCases_on `A` >> PairCases_on `B` >> strip_tac >>
  `wf_sig A0 /\ wf_sig B0 /\ inj_sig_mor A0 B0 f /\ is_spec_mor (A0,A1) (B0,B1) f` by
    fs[fagt_4_24_u1_def, fagt_4_24_u1_strict_def] >>
  `mono Sig A0 B0 f` by metis_tac[fagt_4_19_aux_20] >>
  pop_assum mp_tac >>
  simp[fagt_A_12_def, fagt_4_24_aux_1, fagt_4_19_aux_1, cj 1 fagt_4_24_aux_9,
       pairTheory.FORALL_PROD] >>
  rpt strip_tac >> first_x_assum irule >>
  fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >> metis_tac[]
QED

(* aux for 4.24: strict morphisms under composition, decomposition and isomorphisms, on objects of Spec *)
Theorem fagt_4_24_aux_43:
  (!A B Cc f g.
     is_spec A /\ is_spec B /\ is_spec Cc /\ is_spec_mor A B f /\ is_spec_mor B Cc g ==>
     is_spec_mor A Cc (Spec.comp A B Cc g f) /\
     (strict_spec_mor A B f /\ strict_spec_mor B Cc g ==>
      strict_spec_mor A Cc (Spec.comp A B Cc g f)) /\
     (strict_spec_mor A Cc (Spec.comp A B Cc g f) ==> strict_spec_mor A B f)) /\
  (!A B i. iso Spec A B i ==>
     is_spec A /\ is_spec B /\ is_spec_mor A B i /\ strict_spec_mor A B i)
Proof
  conj_tac >> rpt gen_tac
  >- (PairCases_on `A` >> PairCases_on `B` >> PairCases_on `Cc` >> strip_tac >>
      simp[cj 1 fagt_4_24_aux_9] >> metis_tac[fagt_4_24_aux_16, fagt_4_24_u1_aux_8])
  >> PairCases_on `A` >> PairCases_on `B` >> strip_tac >>
  drule fagt_4_24_aux_17 >> fs[fagt_A_9_def, fagt_4_24_aux_1]
QED

(* aux for 4.24: Spec has pushouts and pullbacks *)
Theorem fagt_4_24_aux_44:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  (!(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) B Cc m f.
     is_spec A /\ is_spec B /\ is_spec Cc /\ is_spec_mor A B m /\ is_spec_mor A Cc f ==>
     ?D n g. is_pushout Spec (A,B,Cc,D) (m,f) (n,g)) /\
  (!(B : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) Cc D f g.
     is_spec B /\ is_spec Cc /\ is_spec D /\ is_spec_mor Cc D f /\ is_spec_mor B D g ==>
     ?A f' g'. is_pullback Spec (A,B,Cc,D) (f,g) (f',g'))
Proof
  strip_tac >> conj_tac >> rpt gen_tac
  >- (PairCases_on `A` >> PairCases_on `B` >> PairCases_on `Cc` >> strip_tac >>
      `wf_sig A0 /\ wf_sig B0 /\ wf_sig Cc0 /\ is_sig_mor A0 B0 m /\ is_sig_mor A0 Cc0 f` by
        fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >>
      qspecl_then [`A0`,`B0`,`Cc0`,`m`,`f`] mp_tac fagt_4_19_aux_16 >>
      asm_rewrite_tac[] >> strip_tac >>
      `is_pushout Sig (A0,B0,Cc0,D) (m,f) (f',g')` by
        (irule fagt_4_19_aux_14 >> asm_rewrite_tac[]) >>
      qexistsl_tac [`(D, IMAGE (eqn_tr g') B1 UNION IMAGE (eqn_tr f') Cc1)`,`f'`,`g'`] >>
      irule fagt_4_24_aux_7 >> asm_rewrite_tac[])
  >> PairCases_on `B` >> PairCases_on `Cc` >> PairCases_on `D` >> strip_tac >>
  `wf_sig B0 /\ wf_sig Cc0 /\ wf_sig D0 /\ is_sig_mor Cc0 D0 f /\ is_sig_mor B0 D0 g` by
    fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def] >>
  qspecl_then [`B0`,`Cc0`,`D0`,`f`,`g`] mp_tac fagt_4_19_aux_15 >>
  asm_rewrite_tac[] >> strip_tac >>
  `is_pullback Sig (A,B0,Cc0,D0) (f,g) (f',g')` by
    (irule fagt_4_19_aux_13 >> asm_rewrite_tac[]) >>
  qexistsl_tac [`(A, spec_pre A f' B1 INTER spec_pre A g' Cc1)`,`f'`,`g'`] >>
  irule fagt_4_24_aux_8 >> asm_rewrite_tac[]
QED

(* aux for 4.24: strict morphisms are stable under pushouts and pullbacks, on objects of Spec *)
Theorem fagt_4_24_aux_45:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) ==>
  (!(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) B Cc D m f n g.
     is_pushout Spec (A,B,Cc,D) (m,f) (n,g) /\ strict_spec_mor A B m ==>
     strict_spec_mor Cc D n) /\
  (!(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) B Cc D f g f' g'.
     is_pullback Spec (A,B,Cc,D) (f,g) (f',g') /\ strict_spec_mor Cc D f ==>
     strict_spec_mor A B f')
Proof
  strip_tac >> conj_tac >> rpt gen_tac >>
  PairCases_on `A` >> PairCases_on `B` >> PairCases_on `Cc` >> PairCases_on `D` >> strip_tac
  >- (irule fagt_4_24_aux_30 >> asm_rewrite_tac[] >> metis_tac[])
  >> irule fagt_4_24_aux_18 >>
  drule fagt_4_24_aux_11 >> strip_tac >>
  `inj_sig_mor Cc0 D0 f` by fs[fagt_4_24_u1_strict_def] >>
  `inj_sig_mor A0 B0 f'` by metis_tac[fagt_4_24_aux_23] >>
  metis_tac[]
QED

(* aux for 4.24: the weak VK property of a pushout along a strict morphism, on objects of Spec *)
Theorem fagt_4_24_aux_46:
  !(A : ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set)
     B Cc D m f n g A' B' Cc' D' a b c d m' f' g' n'.
    INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
    is_pushout Spec (A,B,Cc,D) (m,f) (n,g) /\ strict_spec_mor A B m /\
    (strict_spec_mor A Cc f \/ strict_spec_mor B' B b) /\
    A' IN Spec.obj /\ B' IN Spec.obj /\ Cc' IN Spec.obj /\ D' IN Spec.obj /\
    a IN Spec.hom A' A /\ b IN Spec.hom B' B /\
    c IN Spec.hom Cc' Cc /\ d IN Spec.hom D' D /\
    m' IN Spec.hom A' B' /\ f' IN Spec.hom A' Cc' /\
    g' IN Spec.hom B' D' /\ n' IN Spec.hom Cc' D' /\
    Spec.comp A' A Cc f a = Spec.comp A' Cc' Cc c f' /\
    Spec.comp A' A B m a = Spec.comp A' B' B b m' /\
    Spec.comp A' B' D' g' m' = Spec.comp A' Cc' D' n' f' /\
    Spec.comp Cc' D' D d n' = Spec.comp Cc' Cc D n c /\
    Spec.comp B' D' D d g' = Spec.comp B' B D g b /\
    is_pullback Spec (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback Spec (A',B',A,B) (m,b) (m',a) ==>
    (is_pushout Spec (A',B',Cc',D') (m',f') (n',g') <=>
     is_pullback Spec (Cc',D',Cc,D) (n,d) (n',c) /\
     is_pullback Spec (B',D',B,D) (g,d) (g',b))
Proof
  rpt gen_tac >>
  map_every PairCases_on [`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`] >>
  rewrite_tac[fagt_4_24_aux_1, cj 1 fagt_4_24_aux_9, pairTheory.FST] >>
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  irule fagt_4_24_aux_39 >> asm_rewrite_tac[] >>
  qexistsl_tac [`A1`,`A0`,`a`,`f`,`m`] >> asm_rewrite_tac[]
QED
