Theory hlr4_15c2

Ancestors hlr4_8c1 hlr4_13 hlr4_4 hlr4_1 catA_23 catA_19 catA_28c3 catA_14 catA_1b catA_1 graph2_2 pred_set pair

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_1:
  !(C : ('o,'m) cat) X.
    is_category C /\ X IN C.obj ==> is_category (slice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_5_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_2:
  !(C : ('o,'m) cat) X P Q N.
    N IN (slice_cat C X).hom P Q ==>
    N = (P,(FST (SND N),Q)) /\
    FST P IN C.obj /\ FST Q IN C.obj /\
    SND P IN C.hom (FST P) X /\ SND Q IN C.hom (FST Q) X /\
    FST (SND N) IN C.hom (FST P) (FST Q) /\
    C.comp (FST P) (FST Q) X (SND Q) (FST (SND N)) = SND P /\
    P IN (slice_cat C X).obj /\ Q IN (slice_cat C X).obj
Proof
  rpt gen_tac >>
  REWRITE_TAC [fagt_A_28_c3_aux_3, fagt_A_28_c3_aux_2] >> strip_tac >>
  asm_rewrite_tac[FST, SND]
QED

(* aux for 4.15-c2 *)
Theorem fagt_4_15_c2_aux_3:
  !(C : ('o,'m) cat) X A a B b Cc c D d f g f' g'.
    is_category C /\ X IN C.obj /\
    is_pullback (slice_cat C X) ((A,a),(B,b),(Cc,c),(D,d))
      (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
      (((A,a),(f',(B,b))), ((A,a),(g',(Cc,c)))) ==>
    is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  REWRITE_TAC [fagt_A_22_def, fagt_A_28_c3_aux_2, fagt_A_28_c3_aux_3,
               fagt_A_28_c3_aux_4, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> strip_tac >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `C.comp X' B X b h IN C.hom X' X /\
   C.comp X' Cc X c k = C.comp X' B X b h` by
    (conj_tac >- metis_tac[] >>
     qpat_x_assum `C.comp Cc D X d f = c` (SUBST1_TAC o SYM) >>
     qpat_x_assum `C.comp B D X d g = b` (SUBST1_TAC o SYM) >>
     metis_tac[]) >>
  first_x_assum (qspecl_then [`(X', C.comp X' B X b h)`,
    `((X', C.comp X' B X b h),(h,(B,b)))`,
    `((X', C.comp X' B X b h),(k,(Cc,c)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  impl_tac >- (simp_tac bool_ss [] >> asm_rewrite_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m` >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> asm_rewrite_tac[]) >>
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  first_x_assum (qspecl_then [`((X', C.comp X' B X b h),(u,(A,a)))`,
    `((X', C.comp X' B X b h),(v,(A,a)))`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >>
  disch_then irule >> asm_rewrite_tac[] >>
  `!w. w IN C.hom X' A ==>
       C.comp X' A X a w = C.comp X' B X b (C.comp X' A B f' w)` by
    (qpat_x_assum `C.comp A B X b f' = a` (SUBST1_TAC o SYM) >> metis_tac[]) >>
  metis_tac[]
QED
