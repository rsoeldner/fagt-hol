Theory hlr4_24c

Ancestors hlr4_24b hlr4_24a hlr4_24u1 hlr5_29 hlr4_4 hlr4_19 hlr4_19b hlr4_17a hlr4_19a hlr4_6 hlr4_13 hlr4_26 hlr4_26c1 hlr4_1 agraph11_11 graph2_2 algB_1 catA_1 pred_set list

(* aux for 4.24: an equation whose translation along a strict morphism is known *)
Theorem fagt_4_24_aux_33:
  !eA UA VA a EA VB EB m UB b m'.
  is_eqn UA eA /\ is_sig_mor UA VA a /\ strict_spec_mor (VA,EA) (VB,EB) m /\
  Sig.comp UA VA VB m a = Sig.comp UA UB VB b m' /\
  eqn_tr b (eqn_tr m' eA) IN EB ==>
  eqn_tr a eA IN EA
Proof
  rpt strip_tac >>
  `eqn_tr a eA IN spec_pre VA m EB` suffices_by
    fs[fagt_4_24_u1_strict_def, SUBSET_DEF] >>
  simp[spec_pre_def] >> conj_tac >- metis_tac[fagt_4_24_u1_aux_2] >>
  metis_tac[fagt_4_24_aux_26]
QED

(* aux for 4.24: front faces of the cube, equations of the corner over the strict side *)
Theorem fagt_4_24_aux_34:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((UA : ('o,'s) alg_sig),UB,UC,UD) (n',g') (m',f') /\
  inj_sig_mor UC UD n' /\ wf_sig UC /\
  is_spec (UB,EB') /\ is_spec (UC,EC') /\
  is_sig_mor UA VA a /\ strict_spec_mor (VA,EA) (VB,EB) m /\
  Sig.comp UA VA VB m a = Sig.comp UA UB VB b m' /\
  is_spec_mor (UB,EB') (VB,EB) b /\ is_spec_mor (UA,EA') (UC,EC') f' /\
  (!e. e IN ED' ==> e IN IMAGE (eqn_tr g') EB' \/ e IN IMAGE (eqn_tr n') EC') /\
  (!e. is_eqn UA e /\ eqn_tr m' e IN EB' /\ eqn_tr a e IN EA ==> e IN EA') ==>
  !e. is_eqn UC e /\ eqn_tr n' e IN ED' ==> e IN EC'
Proof
  rpt strip_tac >>
  qpat_x_assum `!e. e IN ED' ==> _` drule >> simp[] >> strip_tac
  >- (rename1 `eB IN EB'` >>
      `is_eqn UB eB` by fs[fagt_4_24_u1_def] >>
      `?e0. is_eqn UA e0 /\ eqn_tr m' e0 = eB /\ eqn_tr f' e0 = e` by
        (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
      `eqn_tr a e0 IN EA` by
        (qspecl_then [`e0`,`UA`,`VA`,`a`,`EA`,`VB`,`EB`,`m`,`UB`,`b`,`m'`] mp_tac
           fagt_4_24_aux_33 >> asm_rewrite_tac[] >> disch_then irule >>
         fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS]) >>
      `e0 IN EA'` by metis_tac[] >>
      fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >> metis_tac[])
  >> rename1 `eqn_tr n' e = eqn_tr n' eC` >>
  `is_eqn UC eC` by fs[fagt_4_24_u1_def] >>
  `e = eC` by (irule fagt_4_24_aux_25 >> metis_tac[]) >>
  asm_rewrite_tac[]
QED

(* aux for 4.24: the equations of the top of the cube from the front pullbacks *)
Theorem fagt_4_24_aux_35:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((UC : ('o,'s) alg_sig),UD,VC,VD) (n,d) (n',c) /\
  is_pullback Sig (UB,UD,VB,VD) (g,d) (g',b) /\
  is_spec (UD,ED') /\ is_spec (VB,EB) /\ is_spec (VC,EC) /\
  is_spec_mor (UD,ED') (VD,ED) d /\
  (!e. e IN ED ==> e IN IMAGE (eqn_tr g) EB \/ e IN IMAGE (eqn_tr n) EC) /\
  (!e. is_eqn UC e /\ eqn_tr n' e IN ED' /\ eqn_tr c e IN EC ==> e IN EC') /\
  (!e. is_eqn UB e /\ eqn_tr g' e IN ED' /\ eqn_tr b e IN EB ==> e IN EB') ==>
  !e. e IN ED' ==> e IN IMAGE (eqn_tr g') EB' \/ e IN IMAGE (eqn_tr n') EC'
Proof
  rpt strip_tac >>
  `is_eqn UD e /\ eqn_tr d e IN ED` by
    (fs[fagt_4_24_u1_def, fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS]) >>
  qpat_x_assum `!e. e IN ED ==> _` drule >> simp[] >> strip_tac
  >- (disj1_tac >> rename1 `eB IN EB` >>
      `is_eqn VB eB` by fs[fagt_4_24_u1_def] >>
      `?e0. is_eqn UB e0 /\ eqn_tr g' e0 = e /\ eqn_tr b e0 = eB` by
        (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
      qexists_tac `e0` >> asm_rewrite_tac[] >> first_x_assum irule >> asm_rewrite_tac[])
  >> disj2_tac >> rename1 `eC IN EC` >>
  `is_eqn VC eC` by fs[fagt_4_24_u1_def] >>
  `?e0. is_eqn UC e0 /\ eqn_tr n' e0 = e /\ eqn_tr c e0 = eC` by
    (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
  qexists_tac `e0` >> asm_rewrite_tac[] >>
  qpat_x_assum `!e. is_eqn UC e /\ _ ==> _` irule >> asm_rewrite_tac[]
QED

(* aux for 4.24: front faces of the cube, equations of the corner over the other side *)
Theorem fagt_4_24_aux_37:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pullback Sig ((UA : ('o,'s) alg_sig),UB,UC,UD) (n',g') (m',f') /\
  inj_sig_mor UB UD g' /\ wf_sig UB /\
  is_spec (UB,EB') /\ is_spec (UC,EC') /\
  is_sig_mor UA VA a /\ strict_spec_mor (VA,EA) (VB,EB) m /\
  Sig.comp UA VA VB m a = Sig.comp UA UB VB b m' /\
  is_spec_mor (UA,EA') (UB,EB') m' /\
  (!e. e IN ED' ==> e IN IMAGE (eqn_tr g') EB' \/ e IN IMAGE (eqn_tr n') EC') /\
  (!e. is_eqn UA e /\ eqn_tr f' e IN EC' /\ eqn_tr a e IN EA ==> e IN EA') ==>
  !e. is_eqn UB e /\ eqn_tr g' e IN ED' /\ eqn_tr b e IN EB ==> e IN EB'
Proof
  rpt strip_tac >>
  qpat_x_assum `!e. e IN ED' ==> _` drule >> simp[] >> strip_tac
  >- (rename1 `eqn_tr g' e = eqn_tr g' eB` >>
      `is_eqn UB eB` by fs[fagt_4_24_u1_def] >>
      `e = eB` by (irule fagt_4_24_aux_25 >> metis_tac[]) >>
      asm_rewrite_tac[])
  >> rename1 `eC IN EC'` >>
  `is_eqn UC eC` by fs[fagt_4_24_u1_def] >>
  `?e0. is_eqn UA e0 /\ eqn_tr m' e0 = e /\ eqn_tr f' e0 = eC` by
    (irule fagt_4_24_aux_24 >> asm_rewrite_tac[] >> metis_tac[]) >>
  `eqn_tr a e0 IN EA` by
    (qspecl_then [`e0`,`UA`,`VA`,`a`,`EA`,`VB`,`EB`,`m`,`UB`,`b`,`m'`] mp_tac
       fagt_4_24_aux_33 >> asm_rewrite_tac[]) >>
  `e0 IN EA'` by metis_tac[] >>
  fs[fagt_4_24_u1_mor_def, SUBSET_DEF, PULL_EXISTS] >> metis_tac[]
QED

(* aux for 4.24: the VK property of Sig for a cube over a pushout along an injective morphism *)
Theorem fagt_4_24_aux_38:
  INFINITE univ(:'s) /\ INFINITE univ(:'o) /\
  is_pushout Sig ((VA : ('o,'s) alg_sig),VB,VC,VD) (m,f) (n,g) /\ inj_sig_mor VA VB m /\
  wf_sig UA /\ wf_sig UB /\ wf_sig UC /\ wf_sig UD /\
  is_sig_mor UA VA a /\ is_sig_mor UB VB b /\ is_sig_mor UC VC c /\ is_sig_mor UD VD d /\
  is_sig_mor UA UB m' /\ is_sig_mor UA UC f' /\ is_sig_mor UB UD g' /\ is_sig_mor UC UD n' /\
  Sig.comp UA VA VC f a = Sig.comp UA UC VC c f' /\
  Sig.comp UA VA VB m a = Sig.comp UA UB VB b m' /\
  Sig.comp UA UB UD g' m' = Sig.comp UA UC UD n' f' /\
  Sig.comp UC UD VD d n' = Sig.comp UC VC VD n c /\
  Sig.comp UB UD VD d g' = Sig.comp UB VB VD g b /\
  is_pullback Sig (UA,UC,VA,VC) (f,c) (f',a) /\
  is_pullback Sig (UA,UB,VA,VB) (m,b) (m',a) ==>
  (is_pushout Sig (UA,UB,UC,UD) (m',f') (n',g') <=>
   is_pullback Sig (UC,UD,VC,VD) (n,d) (n',c) /\
   is_pullback Sig (UB,UD,VB,VD) (g,d) (g',b))
Proof
  strip_tac >>
  `is_van_kampen_square Sig VA VB VC VD m f g n` by
    (irule fagt_4_19_aux_21 >> asm_rewrite_tac[]) >>
  pop_assum (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
  disch_then irule >> asm_rewrite_tac[fagt_4_19_aux_1] >>
  qpat_x_assum `is_pushout Sig _ _ _` mp_tac >>
  simp[fagt_2_16_def, fagt_4_19_aux_1] >> strip_tac >>
  qexists_tac `a` >> asm_rewrite_tac[]
QED
