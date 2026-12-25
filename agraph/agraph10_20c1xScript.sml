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
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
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

