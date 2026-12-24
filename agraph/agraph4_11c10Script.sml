Theory agraph4_11c10

Ancestors agraph8_16 agraph4_11c9 agraph4_11c8 agraph8_14 agraph8_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph11_9 algB_9 algB_8 algB_7 algB_1 hlr4_1 graph2_2b graph2_2 catA_1b catA_1 pred_set pair

(* aux for 4.11-c10: a pullback of a slice category is a pullback of the base *)
Theorem fagt_4_11_c10_aux_1:
  !(C : ('o,'m) cat) X A a B b Cc c D d f g f' g'.
    is_category C /\ X IN C.obj /\
    is_pullback (slice_cat C X) ((A,a),(B,b),(Cc,c),(D,d))
      (((Cc,c),(f,(D,d))),((B,b),(g,(D,d))))
      (((A,a),(f',(B,b))),((A,a),(g',(Cc,c)))) ==>
    is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  simp[fagt_2_22_def, fagt_A_5_def] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`(X',C.comp X' B X b h)`,
     `((X',C.comp X' B X b h),(h,(B,b)))`,
     `((X',C.comp X' B X b h),(k,(Cc,c)))`] mp_tac) >>
  simp[] >>
  `C.comp X' Cc X c k = C.comp X' B X b h` by metis_tac[] >>
  simp[] >>
  `!m. m IN C.hom X' A /\ C.comp X' A B f' m = h ==>
       C.comp X' A X a m = C.comp X' B X b h` by
    (rpt strip_tac >>
     `C.comp X' A X (C.comp A B X b f') m = C.comp X' B X b (C.comp X' A B f' m)` by
       (first_x_assum irule >> simp[]) >>
     metis_tac[]) >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `m` >> qpat_x_assum `x = _` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [FST, SND]) >> ASM_REWRITE_TAC []) >>
  rpt strip_tac >>
  qpat_x_assum `!x x'. _ ==> x = x'`
    (qspecl_then [`((X',C.comp X' B X b h),x',A,a)`,
                  `((X',C.comp X' B X b h),x'',A,a)`] mp_tac) >>
  REWRITE_TAC [FST, SND, PAIR_EQ] >> disch_then irule >>
  ASM_REWRITE_TAC [] >> metis_tac[]
QED
