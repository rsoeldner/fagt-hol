Theory hlr6_5u2

Ancestors hlr6_5c2 hlr6_5c1 hlr6_5u1 hlr6_4 hlr6_6u1 hlr6_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* Lem 6.5-u2 p129 l16 | deps: Def 6.1, Lem A.21, Def 6.6-u1, Def 4.9, Def 4.13, Claim 6.5-c1, Claim 6.5-c2 | proof: book *)
Theorem fagt_6_5_u2:
  !(C : ('o,'m) cat) M M' A A' D D' B Cc a d m n b u c.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    po_closed_along_M C M M' /\
    (!X Y f. X IN C.obj /\ Y IN C.obj /\ f IN C.hom X Y /\ f IN M' ==>
             ?B0 C0 b0 u0 c0. is_initial_pushout C M X Y f B0 C0 b0 u0 c0) /\
    is_initial_pushout C M A A' a B Cc b u c /\
    a IN M' /\
    is_pushout C (A,D,A',D') (m,a) (n,d) /\
    m IN M ==>
    d IN M' /\
    is_initial_pushout C M D D' d B Cc
      (C.comp B A D m b) u (C.comp Cc A' D' n c)
Proof
  rpt gen_tac >> disch_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  qpat_x_assum `_ /\ _` mp_tac >>
  qmatch_goalsub_abbrev_tac `_ /\ adh /\ _` >>
  strip_tac >>
  (* 1 *)
  `n IN M` by metis_tac[fagt_6_5_u1_aux_po_M] >>
  `d IN M'` by
    (qpat_x_assum `po_closed_along_M C M M'`
       (strip_assume_tac o REWRITE_RULE [fagt_6_6_u1_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  (* 2 *)
  `D IN C.obj /\ D' IN C.obj /\ d IN C.hom D D'` by
    (qpat_assum `is_pushout C (A,D,A',D') (m,a) (n,d)`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?B' Cc' b' u' c'. is_initial_pushout C M D D' d B' Cc' b' u' c'` by
    (first_x_assum irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  (* 3 - 6 *)
  qspecl_then [`C`,`M`,`M'`,`A`,`A'`,`D`,`D'`,`B`,`Cc`,`B'`,`Cc'`,`a`,`d`,
               `m`,`n`,`b`,`u`,`c`,`b'`,`u'`,`c'`] mp_tac fagt_6_5_c2 >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               disj2_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!X Y f. _` kall_tac >>
  strip_tac >>
  qpat_x_assum `!l' k' l k. _` (qspecl_then [`l'`,`k'`,`l`,`k`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* 7 *)
  `is_pushout C (B,A,Cc,A') (b,u) (c,a)` by
    (qpat_assum `is_initial_pushout C M A A' a B Cc b u c`
       (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
     first_assum ACCEPT_TAC) >>
  `is_pushout C (B,D,Cc,D') (C.comp B A D m b, u) (C.comp Cc A' D' n c, d)` by
    (qspecl_then [`C`,`B`,`A`,`Cc`,`A'`,`D`,`D'`,`b`,`u`,`c`,`a`,`m`,`n`,`d`]
       mp_tac fagt_6_5_u1_aux_po_comp >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `C.comp B' B Cc u l' = C.comp B' Cc' Cc k' u'` by
    (qpat_x_assum `is_pushout C (B',B,Cc',Cc) (l',u') (k',u)`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     simp[]) >>
  irule fagt_6_5_c1 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`B'`,`Cc'`,`b'`,`c'`,`l'`,`k'`,`u'`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
