Theory hlr4_24d

Ancestors hlr4_24c hlr4_24b hlr4_24a hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 hlr4_26c1 hlr4_1 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

(* aux for 4.24: pushouts along strict morphisms are weak VK squares, in Spec *)
Theorem fagt_4_24_aux_39:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pushout Spec (((VA : ('o,'s) alg_sig),EA),(VB,EB),(VC,EC),(VD,ED)) (m,f) (n,g) /\
  strict_spec_mor (VA,EA) (VB,EB) m /\
  (strict_spec_mor (VA,EA) (VC,EC) f \/ strict_spec_mor (UB,FB) (VB,EB) b) /\
  is_spec (UA,FA) /\ is_spec (UB,FB) /\ is_spec (UC,FC) /\ is_spec (UD,FD) /\
  is_spec_mor (UA,FA) (VA,EA) a /\ is_spec_mor (UB,FB) (VB,EB) b /\
  is_spec_mor (UC,FC) (VC,EC) c /\ is_spec_mor (UD,FD) (VD,ED) d /\
  is_spec_mor (UA,FA) (UB,FB) m' /\ is_spec_mor (UA,FA) (UC,FC) f' /\
  is_spec_mor (UB,FB) (UD,FD) g' /\ is_spec_mor (UC,FC) (UD,FD) n' /\
  Sig.comp UA VA VC f a = Sig.comp UA UC VC c f' /\
  Sig.comp UA VA VB m a = Sig.comp UA UB VB b m' /\
  Sig.comp UA UB UD g' m' = Sig.comp UA UC UD n' f' /\
  Sig.comp UC UD VD d n' = Sig.comp UC VC VD n c /\
  Sig.comp UB UD VD d g' = Sig.comp UB VB VD g b /\
  is_pullback Spec ((UA,FA),(UC,FC),(VA,EA),(VC,EC)) (f,c) (f',a) /\
  is_pullback Spec ((UA,FA),(UB,FB),(VA,EA),(VB,EB)) (m,b) (m',a) ==>
  (is_pushout Spec ((UA,FA),(UB,FB),(UC,FC),(UD,FD)) (m',f') (n',g') <=>
   is_pullback Spec ((UC,FC),(UD,FD),(VC,EC),(VD,ED)) (n,d) (n',c) /\
   is_pullback Spec ((UB,FB),(UD,FD),(VB,EB),(VD,ED)) (g,d) (g',b))
Proof
  disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  `is_spec (VA,EA) /\ is_spec (VB,EB) /\ is_spec (VC,EC) /\ is_spec (VD,ED) /\
   is_spec_mor (VA,EA) (VB,EB) m /\ is_spec_mor (VA,EA) (VC,EC) f /\
   is_spec_mor (VC,EC) (VD,ED) n /\ is_spec_mor (VB,EB) (VD,ED) g` by
    (qpat_x_assum `is_pushout Spec _ _ _` mp_tac >>
     simp[fagt_2_16_def, fagt_4_24_aux_1]) >>
  `is_pushout Sig (VA,VB,VC,VD) (m,f) (n,g) /\
   (!e. e IN ED ==> e IN IMAGE (eqn_tr g) EB \/ e IN IMAGE (eqn_tr n) EC)` by
    metis_tac[cj 1 fagt_4_24_aux_28] >>
  `is_pullback Sig (UA,UC,VA,VC) (f,c) (f',a) /\
   (!e. is_eqn UA e /\ eqn_tr f' e IN FC /\ eqn_tr a e IN EA ==> e IN FA)` by
    (qpat_x_assum `is_pullback Spec (_,(UC,FC),_,_) _ _`
       (strip_assume_tac o MATCH_MP (cj 2 fagt_4_24_aux_28)) >> asm_rewrite_tac[]) >>
  `is_pullback Sig (UA,UB,VA,VB) (m,b) (m',a) /\
   (!e. is_eqn UA e /\ eqn_tr m' e IN FB /\ eqn_tr a e IN EA ==> e IN FA)` by
    (qpat_x_assum `is_pullback Spec (_,(UB,FB),_,_) _ _`
       (strip_assume_tac o MATCH_MP (cj 2 fagt_4_24_aux_28)) >> asm_rewrite_tac[]) >>
  `inj_sig_mor VA VB m` by fs[fagt_4_24_u1_strict_def] >>
  `wf_sig UA /\ wf_sig UB /\ wf_sig UC /\ wf_sig UD` by
    (rpt (qpat_x_assum `is_spec (_,_)` mp_tac) >> simp[fagt_4_24_u1_def]) >>
  `is_sig_mor UA VA a /\ is_sig_mor UB VB b /\ is_sig_mor UC VC c /\ is_sig_mor UD VD d /\
   is_sig_mor UA UB m' /\ is_sig_mor UA UC f' /\ is_sig_mor UB UD g' /\ is_sig_mor UC UD n'` by
    (rpt (qpat_x_assum `is_spec_mor _ _ _` mp_tac) >> simp[fagt_4_24_u1_mor_def]) >>
  `(is_pushout Sig (UA,UB,UC,UD) (m',f') (n',g') <=>
    is_pullback Sig (UC,UD,VC,VD) (n,d) (n',c) /\
    is_pullback Sig (UB,UD,VB,VD) (g,d) (g',b))` by
    (irule fagt_4_24_aux_38 >> asm_rewrite_tac[] >>
     qexistsl_tac [`VA`,`a`,`f`,`m`] >> asm_rewrite_tac[]) >>
  `inj_sig_mor UA UB m'` by
    (irule (cj 2 (UNDISCH_ALL (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] fagt_4_24_aux_23))) >>
     metis_tac[]) >>
  `is_pullback Sig (UA,UC,VA,VC) (f,c) (f',a) /\ is_pullback Sig (UA,UB,VA,VB) (m,b) (m',a)` by
    asm_rewrite_tac[] >>
  eq_tac >> strip_tac
  >- (`is_pushout Sig (UA,UB,UC,UD) (m',f') (n',g') /\
       (!e. e IN FD ==> e IN IMAGE (eqn_tr g') FB \/ e IN IMAGE (eqn_tr n') FC)` by
        metis_tac[cj 1 fagt_4_24_aux_28] >>
      `is_pullback Sig (UC,UD,VC,VD) (n,d) (n',c) /\
       is_pullback Sig (UB,UD,VB,VD) (g,d) (g',b)` by metis_tac[] >>
      `inj_sig_mor UC UD n' /\ is_pullback Sig (UA,UB,UC,UD) (n',g') (m',f')` by
        (irule (cj 1 (UNDISCH_ALL (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] fagt_4_24_aux_23))) >>
         asm_rewrite_tac[]) >>
      `!e. is_eqn UC e /\ eqn_tr n' e IN FD ==> e IN FC` by
        (mp_tac fagt_4_24_aux_34 >> impl_tac >- asm_rewrite_tac[] >>
         disch_then ACCEPT_TAC) >>
      `!e. is_eqn UB e /\ eqn_tr g' e IN FD /\ eqn_tr b e IN EB ==> e IN FB` by
        (qpat_x_assum `_ \/ _` strip_assume_tac
         >- (`inj_sig_mor VA VC f` by fs[fagt_4_24_u1_strict_def] >>
             `inj_sig_mor UA UC f'` by
               (irule (cj 2 (UNDISCH_ALL (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] fagt_4_24_aux_23))) >>
                metis_tac[]) >>
             `is_pushout Sig (UA,UC,UB,UD) (f',m') (g',n')` by
               metis_tac[fagt_4_26_c1, fagt_4_19_aux_6] >>
             `inj_sig_mor UB UD g'` by
               metis_tac[cj 1 (UNDISCH_ALL (SIMP_RULE bool_ss [GSYM AND_IMP_INTRO] fagt_4_24_aux_23))] >>
             mp_tac fagt_4_24_aux_37 >> impl_tac >- asm_rewrite_tac[] >>
             disch_then ACCEPT_TAC)
         >> rpt strip_tac >>
         qpat_x_assum `strict_spec_mor (UB,FB) _ _` mp_tac >>
         simp[fagt_4_24_u1_strict_def, SUBSET_DEF, spec_pre_def]) >>
      conj_tac >> irule (cj 2 fagt_4_24_aux_29) >> asm_rewrite_tac[] >> metis_tac[])
  >> `is_pullback Sig (UC,UD,VC,VD) (n,d) (n',c) /\
      (!e. is_eqn UC e /\ eqn_tr n' e IN FD /\ eqn_tr c e IN EC ==> e IN FC)` by
       (qpat_x_assum `is_pullback Spec ((UC,FC),_,_,_) _ _`
          (strip_assume_tac o MATCH_MP (cj 2 fagt_4_24_aux_28)) >> asm_rewrite_tac[]) >>
  `is_pullback Sig (UB,UD,VB,VD) (g,d) (g',b) /\
   (!e. is_eqn UB e /\ eqn_tr g' e IN FD /\ eqn_tr b e IN EB ==> e IN FB)` by
    (qpat_x_assum `is_pullback Spec ((UB,FB),(UD,FD),_,_) _ _`
       (strip_assume_tac o MATCH_MP (cj 2 fagt_4_24_aux_28)) >> asm_rewrite_tac[]) >>
  `is_pushout Sig (UA,UB,UC,UD) (m',f') (n',g')` by metis_tac[] >>
  irule (cj 1 fagt_4_24_aux_29) >> asm_rewrite_tac[] >>
  mp_tac fagt_4_24_aux_35 >> impl_tac >- asm_rewrite_tac[] >>
  disch_then ACCEPT_TAC
QED
