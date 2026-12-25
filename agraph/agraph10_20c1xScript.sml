Theory agraph10_20c1x

Ancestors agraph10_20c1a agraph10_16c2f agraph9_15c1 agraph4_11c9 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 hlr5_23d hlr5_23b hlr4_11c1 hlr4_1b algB_11c1 algB_8 catA_1b catA_1 pred_set

(* aux for 10.20-c1: composition of AGraphs_ATG as a triple *)
Theorem fagt_10_20_c1_aux_xcomp:
  !SIG Sd zc TG P Q R N M.
    (AGraphs_ATG SIG Sd zc TG).comp P Q R N M =
    (P, ((AGraphs SIG Sd).comp (FST P) (FST Q) (FST R) (FST (SND N)) (FST (SND M)), R))
Proof
  simp[fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 10.20-c1: the object reached by a step may be replaced by an isomorphic one *)
Theorem fagt_10_20_c1_aux_xiso:
  !p G H H' i.
    c1020_step p G H /\ iso (AGraphs_ATG mm_sig mm_SD I mm_TG) H H' i ==> c1020_step p G H'
Proof
  rpt gen_tac >> PairCases_on `p` >> simp[c1020_step_def, fagt_9_2_def] >> strip_tac >>
  rpt (goal_assum (first_assum o mp_then Any mp_tac)) >>
  `H IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[fagt_A_9_def] >>
  drule fagt_4_11_c9_aux_cat >> strip_tac >>
  drule_then drule (last (CONJUNCTS fagt_A_18_c1)) >> disch_then drule >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWRITE_CONV [fagt_10_20_c1_aux_xcomp])))) >>
  metis_tac[]
QED

(* aux for 10.20-c1: the object a step starts from may be replaced by an isomorphic one *)
Theorem fagt_10_20_c1_aux_xsrc:
  !p G G' H i.
    c1020_step p G H /\ iso (AGraphs_ATG mm_sig mm_SD I mm_TG) G G' i ==> c1020_step p G' H
Proof
  rpt gen_tac >> PairCases_on `p` >> simp[c1020_step_def, fagt_9_2_def] >> strip_tac >>
  goal_assum (drule_at (Pos last)) >> asm_rewrite_tac[] >>
  `G IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by fs[fagt_A_9_def] >>
  drule fagt_4_11_c9_aux_cat >> strip_tac >>
  drule_then (drule_at (Pos last)) (last (CONJUNCTS fagt_A_18_c1)) >> disch_then drule >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWRITE_CONV [fagt_10_20_c1_aux_xcomp])))) >>
  strip_tac >> imp_res_tac fagt_5_23_aux_po_parts >> fs[] >> metis_tac[]
QED

(* aux for 10.20-c1: a pushout stays one when a leg's object is replaced along an iso *)
Theorem fagt_10_20_c1_aux_xleg:
  !(C : ('o,'m) cat) A B B' Cc D f f2 g f' g' j.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ iso C B' B j /\
    f2 IN C.hom A B' /\ C.comp A B' B j f2 = f ==>
    is_pushout C (A,B',Cc,D) (f2,g) (f', C.comp B' B D g' j)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fagt_5_23_aux_po_parts >>
  qpat_x_assum `iso _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  rename1 `C.comp B B' B j j2 = C.id B` >>
  qpat_x_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp A B' D (C.comp B' B D g' j) f2 = C.comp A B D g' f` by metis_tac[] >>
  `C.comp A B B' j2 f = f2` by metis_tac[] >>
  PURE_REWRITE_TAC [fagt_A_17_def] >> asm_rewrite_tac[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `C.comp B B' X h j2 IN C.hom B X` by metis_tac[] >>
  `C.comp A B X (C.comp B B' X h j2) f = C.comp A B' X h f2` by metis_tac[] >>
  `!x. x IN C.hom D X ==>
       (C.comp B' D X x (C.comp B' B D g' j) = h <=> C.comp B D X x g' = C.comp B B' X h j2)` by
    (rpt strip_tac >>
     `C.comp B' D X x (C.comp B' B D g' j) = C.comp B' B X (C.comp B D X x g') j` by metis_tac[] >>
     `C.comp B D X x g' IN C.hom B X` by metis_tac[] >>
     asm_rewrite_tac[] >> eq_tac >> strip_tac >> metis_tac[]) >>
  qpat_x_assum `is_pushout _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  first_x_assum (qspecl_then [`X`,`C.comp B B' X h j2`,`k`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  `!x. (x IN C.hom D X /\ C.comp B' D X x (C.comp B' B D g' j) = h /\ C.comp Cc D X x f' = k) <=>
       (x IN C.hom D X /\ C.comp B D X x g' = C.comp B B' X h j2 /\ C.comp Cc D X x f' = k)` by
    (gen_tac >> qpat_x_assum `!x. _ ==> (_ <=> _)` (qspec_then `x` mp_tac) >>
     Cases_on `x IN C.hom D X` >> asm_rewrite_tac[] >> disch_then (fn th => REWRITE_TAC[th])) >>
  pop_assum (fn th => REWRITE_TAC[th])
QED

(* aux for 10.20-c1: a pushout of l and k gives one of l' and k o a when l o a = j o l' for isos a, j *)
Theorem fagt_10_20_c1_aux_xsq:
  !(C : ('o,'m) cat) K0 L L' D G l l' k f m a j.
    is_category C /\ is_pushout C (K0,L,D,G) (l,k) (f,m) /\ iso C K0 K0 a /\ iso C L' L j /\
    l' IN C.hom K0 L' /\ C.comp K0 L' L j l' = C.comp K0 K0 L l a ==>
    is_pushout C (K0,L',D,G) (l', C.comp K0 K0 D k a) (f, C.comp L' L G m j)
Proof
  rpt strip_tac >> irule fagt_10_20_c1_aux_xleg >> asm_rewrite_tac[] >>
  metis_tac[fagt_5_23_aux_po_iso]
QED

(* aux for 10.20-c1: the exchange of the two Parameters, 1 <-> 2, 4 <-> 5, 6 <-> 9, 7 <-> 8 *)
Definition c1020x_sw_def:
  c1020x_sw =
    mm_fn [(MM_it 1,MM_it 2); (MM_it 2,MM_it 1); (MM_it 3,MM_it 3); (MM_it 4,MM_it 5);
           (MM_it 5,MM_it 4); (MM_it 6,MM_it 9); (MM_it 9,MM_it 6); (MM_it 7,MM_it 8);
           (MM_it 8,MM_it 7)]
End

(* aux for 10.20-c1: the values of the exchange *)
Theorem fagt_10_20_c1_aux_xsw:
  c1020x_sw (MM_it 1) = MM_it 2 /\ c1020x_sw (MM_it 2) = MM_it 1 /\ c1020x_sw (MM_it 3) = MM_it 3 /\
  c1020x_sw (MM_it 4) = MM_it 5 /\ c1020x_sw (MM_it 5) = MM_it 4 /\
  c1020x_sw (MM_it 6) = MM_it 9 /\ c1020x_sw (MM_it 9) = MM_it 6 /\
  c1020x_sw (MM_it 7) = MM_it 8 /\ c1020x_sw (MM_it 8) = MM_it 7
Proof
  simp[c1020x_sw_def, mm_fn_def]
QED

(* aux for 10.20-c1: the graph of exchangeParameter with the order edges EA, over mm_T and typed *)
Definition c1020x_ob_def:
  c1020x_ob EA =
    ((mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} ({} : mm_el set) EA, mm_T),
     mm_ty mm_T mm_exchangeParameter_typ
       (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} ({} : mm_el set) EA))
End

(* aux for 10.20-c1: the exchange as a morphism, the identity on data *)
Definition c1020x_mor_def:
  c1020x_mor EA EA' =
    (c1020x_ob EA, (c16f_mor mm_T (FST (FST (c1020x_ob EA))) c1020x_sw I, c1020x_ob EA'))
End

(* aux for 10.20-c1: L, K, R of exchangeParameter as c1020x_ob *)
Theorem fagt_10_20_c1_aux_xobs:
  ((mm_exchangeParameter_L,mm_T),mm_exchangeParameter_tL) = c1020x_ob {MM_it 6; MM_it 7} /\
  ((mm_exchangeParameter_K,mm_T),mm_exchangeParameter_tK) = c1020x_ob {} /\
  ((mm_exchangeParameter_R,mm_T),mm_exchangeParameter_tR) = c1020x_ob {MM_it 8; MM_it 9}
Proof
  simp[c1020x_ob_def, mm_exchangeParameter_L_def, mm_exchangeParameter_K_def,
       mm_exchangeParameter_R_def, mm_exchangeParameter_tL_def, mm_exchangeParameter_tK_def,
       mm_exchangeParameter_tR_def]
QED

(* aux for 10.20-c1: the exchange is a morphism when it maps the order edges EA into EA' *)
Theorem fagt_10_20_c1_aux_xhom:
  !EA EA'.
    EA SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} /\
    EA' SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} /\
    (!e. e IN EA ==> c1020x_sw e IN EA') ==>
    c1020x_mor EA EA' IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1020x_ob EA) (c1020x_ob EA')
Proof
  rpt strip_tac >>
  `is_hom mm_sig mm_T mm_T (\s x. if x IN mm_T.carrier s then I x else ARB)` by
    (simp[] >> metis_tac[fagt_B_11_c1_aux_7, fagt_9_6_u1_aux_alg]) >>
  `!X. X SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} ==>
       mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ
         {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} X` by
    (rpt strip_tac >>
     simp[mm_exchangeParameter_F_def, mm_ok_def] >>
     simp[mm_exchangeParameter_typ_def, mm_fn_def, mm_TG_def, ex89_TG_def, DISJ_IMP_THM,
          FORALL_AND_THM] >>
     gen_tac >> strip_tac >>
     `e IN {MM_it 6; MM_it 7; MM_it 8; MM_it 9}` by metis_tac[SUBSET_DEF] >>
     fs[fagt_9_6_u1_aux_terms]) >>
  fs[c1020x_mor_def, c1020x_ob_def, mm_exchangeParameter_F_def] >>
  irule fagt_10_16_c2_aux_fmor >>
  asm_rewrite_tac[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, NOT_IN_EMPTY] >>
  rpt conj_tac >>
  TRY (first_x_assum irule >> asm_rewrite_tac[] >> NO_TAC) >>
  TRY (qpat_x_assum `is_hom _ _ _ _` mp_tac >> simp[] >> NO_TAC) >>
  gen_tac >> strip_tac >>
  TRY (`c1020x_sw e IN EA'` by metis_tac[] >>
       `e IN {MM_it 6; MM_it 7; MM_it 8; MM_it 9}` by metis_tac[SUBSET_DEF]) >>
  qpat_x_assum `!X. _` kall_tac >> qpat_x_assum `!e. _` kall_tac >>
  gvs[c1020x_sw_def, mm_exchangeParameter_typ_def, mm_fn_def]
QED

(* aux for 10.20-c1: the exchange twice is the identity *)
Theorem fagt_10_20_c1_aux_xinvol:
  !EA EA'.
    EA SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} /\ (!e. e IN EA ==> c1020x_sw e IN EA') ==>
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020x_ob EA) (c1020x_ob EA') (c1020x_ob EA)
      (c1020x_mor EA' EA) (c1020x_mor EA EA') =
    (AGraphs_ATG mm_sig mm_SD I mm_TG).id (c1020x_ob EA)
Proof
  rpt strip_tac >>
  `!e. e IN EA ==> c1020x_sw (c1020x_sw e) = e` by
    (rpt strip_tac >>
     `e IN {MM_it 6; MM_it 7; MM_it 8; MM_it 9}` by metis_tac[SUBSET_DEF] >>
     fs[fagt_10_20_c1_aux_xsw]) >>
  REWRITE_TAC[fagt_10_20_c1_aux_xcomp] >>
  simp_tac (srw_ss()) [fagt_8_8_def, fagt_A_5_def, fagt_8_6_def, c1020x_mor_def, c1020x_ob_def,
       c16f_mor_def, egmor_comp_def, egmor_id_def, mm_exchangeParameter_F_def, mm_gr_def,
       FUN_EQ_THM] >>
  rpt conj_tac >> rpt gen_tac >> rw[] >> fs[fagt_10_20_c1_aux_xsw]
QED

(* aux for 10.20-c1: the exchange is an isomorphism when it maps EA and EA' into each other *)
Theorem fagt_10_20_c1_aux_xmoriso:
  !EA EA'.
    EA SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} /\
    EA' SUBSET {MM_it 6; MM_it 7; MM_it 8; MM_it 9} /\
    (!e. e IN EA ==> c1020x_sw e IN EA') /\ (!e. e IN EA' ==> c1020x_sw e IN EA) ==>
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020x_ob EA) (c1020x_ob EA') (c1020x_mor EA EA')
Proof
  rpt strip_tac >>
  `c1020x_mor EA EA' IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1020x_ob EA) (c1020x_ob EA') /\
   c1020x_mor EA' EA IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom (c1020x_ob EA') (c1020x_ob EA)` by
    (conj_tac >> irule fagt_10_20_c1_aux_xhom >> asm_rewrite_tac[]) >>
  REWRITE_TAC[fagt_A_9_def] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- fs[fagt_8_8_def, fagt_A_5_def]
  >- fs[fagt_8_8_def, fagt_A_5_def]
  >> qexists_tac `c1020x_mor EA' EA` >> asm_rewrite_tac[] >>
  conj_tac >> irule fagt_10_20_c1_aux_xinvol >> asm_rewrite_tac[]
QED

(* aux for 10.20-c1: the exchange commutes with the inclusion of K *)
Theorem fagt_10_20_c1_aux_xsqc:
  !EA EA'.
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020x_ob {}) (c1020x_ob EA) (c1020x_ob EA')
      (c1020x_mor EA EA') (c1020x_ob {}, (mm_exchangeParameter_k, c1020x_ob EA)) =
    (AGraphs_ATG mm_sig mm_SD I mm_TG).comp (c1020x_ob {}) (c1020x_ob {}) (c1020x_ob EA')
      (c1020x_ob {}, (mm_exchangeParameter_k, c1020x_ob EA')) (c1020x_mor {} {})
Proof
  rpt gen_tac >>
  REWRITE_TAC[fagt_10_20_c1_aux_xcomp] >>
  simp_tac (srw_ss()) [fagt_8_6_def, c1020x_mor_def, c1020x_ob_def, c16f_mor_def,
       mm_exchangeParameter_k_def, mm_exchangeParameter_K_def, mm_inc_def,
       egmor_comp_def, egmor_id_def, mm_exchangeParameter_F_def, mm_gr_def, FUN_EQ_THM] >>
  rpt conj_tac >> rpt gen_tac >> rw[] >> fs[fagt_10_20_c1_aux_xsw]
QED

(* aux for 10.20-c1: the isos L -> R, R -> L and K -> K of the exchange *)
Theorem fagt_10_20_c1_aux_xisos:
  iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020x_ob {MM_it 6; MM_it 7}) (c1020x_ob {MM_it 8; MM_it 9})
      (c1020x_mor {MM_it 6; MM_it 7} {MM_it 8; MM_it 9}) /\
  iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020x_ob {MM_it 8; MM_it 9}) (c1020x_ob {MM_it 6; MM_it 7})
      (c1020x_mor {MM_it 8; MM_it 9} {MM_it 6; MM_it 7}) /\
  iso (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1020x_ob {}) (c1020x_ob {}) (c1020x_mor {} {})
Proof
  rpt conj_tac >> irule fagt_10_20_c1_aux_xmoriso >>
  simp[fagt_10_20_c1_aux_xsw, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: a step with exchangeParameter is undone by one with the same context and swapped legs *)
Theorem fagt_10_20_c1_aux_xinvd:
  !A GL tL GK tK GR tR l r G m D k f H n g.
    mm_exchangeParameter = (A,(GL,tL),(GK,tK),(GR,tR),l,r) /\
    attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    ?m' k' n'. attr_dpo_step mm_sig mm_SD I mm_TG A (GL,tL) (GK,tK) (GR,tR) l r H m' D k' g G n' f
Proof
  rpt gen_tac >> REWRITE_TAC[mm_exchangeParameter_def, pairTheory.PAIR_EQ] >>
  disch_then (fn th => mp_tac (CONJUNCT2 th) >>
    EVERY (map (SUBST_ALL_TAC o SYM) (CONJUNCTS (CONJUNCT1 th)))) >>
  REWRITE_TAC[fagt_9_2_def, fagt_10_20_c1_aux_xobs] >>
  strip_tac >>
  `G IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by (imp_res_tac fagt_5_23_aux_po_parts) >>
  drule_then assume_tac fagt_4_11_c9_aux_cat >>
  strip_assume_tac fagt_10_20_c1_aux_xisos >>
  qabbrev_tac `C = AGraphs_ATG mm_sig mm_SD I mm_TG` >>
  qabbrev_tac `oL = c1020x_ob {MM_it 6; MM_it 7}` >>
  qabbrev_tac `oR = c1020x_ob {MM_it 8; MM_it 9}` >>
  qabbrev_tac `oK = c1020x_ob {}` >>
  `is_pushout C (oK,oL,D,H)
     ((oK,(mm_exchangeParameter_k,oL)), C.comp oK oK D k (c1020x_mor {} {}))
     (g, C.comp oL oR H (oR,(n,H)) (c1020x_mor {MM_it 6; MM_it 7} {MM_it 8; MM_it 9}))` by
    (irule fagt_10_20_c1_aux_xsq >> asm_rewrite_tac[] >>
     conj_tac >- (imp_res_tac fagt_5_23_aux_po_parts >> asm_rewrite_tac[]) >>
     qexists_tac `(oK,(mm_exchangeParameter_k,oR))` >> asm_rewrite_tac[] >>
     MAP_EVERY qunabbrev_tac [`C`,`oL`,`oR`,`oK`] >>
     MATCH_ACCEPT_TAC fagt_10_20_c1_aux_xsqc) >>
  `is_pushout C (oK,oR,D,G)
     ((oK,(mm_exchangeParameter_k,oR)), C.comp oK oK D k (c1020x_mor {} {}))
     (f, C.comp oR oL G (oL,(m,G)) (c1020x_mor {MM_it 8; MM_it 9} {MM_it 6; MM_it 7}))` by
    (irule fagt_10_20_c1_aux_xsq >> asm_rewrite_tac[] >>
     conj_tac >- (imp_res_tac fagt_5_23_aux_po_parts >> asm_rewrite_tac[]) >>
     qexists_tac `(oK,(mm_exchangeParameter_k,oL))` >> asm_rewrite_tac[] >>
     MAP_EVERY qunabbrev_tac [`C`,`oL`,`oR`,`oK`] >>
     MATCH_ACCEPT_TAC fagt_10_20_c1_aux_xsqc) >>
  `!P Q R N M. C.comp P Q R N M =
     (P, ((AGraphs mm_sig mm_SD).comp (FST P) (FST Q) (FST R) (FST (SND N)) (FST (SND M)), R))` by
    (qunabbrev_tac `C` >> REWRITE_TAC[fagt_10_20_c1_aux_xcomp]) >>
  qabbrev_tac `kk = C.comp oK oK D k (c1020x_mor {} {})` >>
  qpat_x_assum `is_pushout C (oK,oL,D,G) _ _` kall_tac >>
  qpat_x_assum `is_pushout C (oK,oR,D,H) _ _` kall_tac >>
  qpat_x_assum `!P Q R N M. _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  imp_res_tac fagt_5_23_aux_po_parts >>
  rpt (goal_assum (first_assum o mp_then Any mp_tac)) >>
  asm_rewrite_tac[]
QED

(* aux for 10.20-c1: a step with exchangeParameter is undone by a step with exchangeParameter *)
Theorem fagt_10_20_c1_aux_xinv:
  !G H. c1020_step mm_exchangeParameter G H ==> c1020_step mm_exchangeParameter H G
Proof
  rpt gen_tac >>
  `?A GL tL GK tK GR tR l r. mm_exchangeParameter = (A,(GL,tL),(GK,tK),(GR,tR),l,r)` by
    metis_tac[pairTheory.PAIR] >>
  asm_rewrite_tac[c1020_step_def] >> strip_tac >>
  drule_all fagt_10_20_c1_aux_xinvd >> metis_tac[]
QED
