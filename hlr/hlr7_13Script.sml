Theory hlr7_13

Ancestors hlr7_11 hlr7_17c5 hlr7_2 hlr7_6 hlr6_29u1 hlr6_4 hlr4_13 hlr4_4 catA_1b catA_1 graph2_2 relation pred_set

(* aux for 7.13: every atom of the constraint is a : P -> C with a in M *)
Definition con_in_M_def:
  (con_in_M (C : ('o,'m) cat) M con_true <=> T) /\
  (con_in_M C M (con_atom P Cc a) <=>
     P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M) /\
  (con_in_M C M (con_neg c) <=> con_in_M C M c) /\
  (con_in_M C M (con_conj k) <=> !i. con_in_M C M (k i)) /\
  (con_in_M C M (con_disj k) <=> !i. con_in_M C M (k i))
Termination
  WF_REL_TAC `inv_image con_sub (\(C,M,c). c)` >>
  rw[con_sub_wf, relationTheory.inv_image_thm, con_sub_def] >> metis_tac[]
End

(* aux for 7.13: composites are morphisms *)
Theorem fagt_7_13_aux_1:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 7.13: composition is associative *)
Theorem fagt_7_13_aux_2:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 7.13: the chosen pushout (1) of p and a exists, as a is in M *)
Theorem fagt_7_13_aux_3:
  !(C : ('o,'m) cat) M P Cc a Sg p.
    is_weak_adhesive_hlr_category C M /\
    P IN C.obj /\ Cc IN C.obj /\ Sg IN C.obj /\
    a IN C.hom P Cc /\ a IN M /\ p IN C.hom P Sg ==>
    is_pushout C (P,Sg,Cc,acc_po_T C P Cc a Sg p) (p,a)
      (acc_po_q C P Cc a Sg p, acc_po_t C P Cc a Sg p)
Proof
  rw[acc_po_T_def, acc_po_t_def, acc_po_q_def, acc_po_def] >>
  SELECT_ELIM_TAC >> rw[] >>
  `?D f' g'. is_pushout C (P,Sg,Cc,D) (p,a) (f',g')`
    by (qpat_x_assum `is_weak_adhesive_hlr_category _ _` mp_tac >>
        rewrite_tac[fagt_4_13_def] >> strip_tac >>
        qpat_x_assum `!A B Cc m f. _ ==> ?D f' g'. is_pushout _ _ _ _`
          (qspecl_then [`P`,`Sg`,`Cc`,`p`,`a`] mp_tac) >>
        impl_tac >- (rpt conj_tac >> TRY DISJ2_TAC >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
  qexists_tac `(D,g',f')` >> simp[]
QED

(* aux for 7.13: satisfaction of Acc(PC(a)) in plain form *)
Theorem fagt_7_13_aux_4:
  !(C : ('o,'m) cat) M Mp R P Cc a H n.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    R IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M /\
    H IN C.obj /\ n IN C.hom R H ==>
    (acon_sat C Mp R H n (acc_of_con C M Mp R (con_atom P Cc a : ('m,'o,'i) constraint)) <=>
     !Sg s p m.
       Sg IN C.obj /\ s IN C.hom R Sg /\ p IN C.hom P Sg /\ p IN Mp /\
       jointly_epi C R P Sg s p /\
       m IN C.hom Sg H /\ m IN Mp /\ C.comp R Sg H m s = n ==>
       ?U u q.
         U IN C.obj /\ u IN C.hom (acc_po_T C P Cc a Sg p) U /\
         epi C (acc_po_T C P Cc a Sg p) U u /\
         C.comp Sg (acc_po_T C P Cc a Sg p) U u (acc_po_t C P Cc a Sg p) IN Mp /\
         C.comp Cc (acc_po_T C P Cc a Sg p) U u (acc_po_q C P Cc a Sg p) IN Mp /\
         q IN C.hom U H /\ q IN Mp /\
         C.comp Sg U H q
           (C.comp Sg (acc_po_T C P Cc a Sg p) U u (acc_po_t C P Cc a Sg p)) = m)
Proof
  rpt strip_tac >>
  simp[fagt_7_11_def, fagt_7_6_def, PULL_EXISTS, SF CONJ_ss] >>
  simp[acc_gluings_def, acc_quotients_def, PULL_EXISTS, SF CONJ_ss] >>
  `!Sg p. Sg IN C.obj /\ p IN C.hom P Sg ==>
          acc_po_T C P Cc a Sg p IN C.obj /\
          acc_po_t C P Cc a Sg p IN C.hom Sg (acc_po_T C P Cc a Sg p)`
    by (rpt gen_tac >> strip_tac >>
        drule_all fagt_7_13_aux_3 >> simp[fagt_A_17_def]) >>
  eq_tac >> rpt strip_tac
  >- (first_x_assum (drule_all_then strip_assume_tac) >>
      first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[])
  >- metis_tac[fagt_7_13_aux_1]
  >> first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]
QED

(* aux for 7.13: the epi part of a factorised coproduct map gives a jointly epi pair *)
Theorem fagt_7_13_aux_5:
  !(C : ('o,'m) cat) R P D iR iP Sg e.
    is_category C /\ is_coproduct C (R,P,D) (iR,iP) /\
    Sg IN C.obj /\ e IN C.hom D Sg /\ epi C D Sg e ==>
    jointly_epi C R P Sg (C.comp R D Sg e iR) (C.comp P D Sg e iP)
Proof
  rpt strip_tac >> fs[fagt_A_26_def] >>
  simp[fagt_A_16_def] >> rpt conj_tac
  >- metis_tac[fagt_7_13_aux_1]
  >- metis_tac[fagt_7_13_aux_1] >>
  rpt strip_tac >>
  qpat_x_assum `epi _ _ _ _` mp_tac >> simp[fagt_A_12_epi_def] >>
  strip_tac >> first_x_assum irule >> simp[] >>
  qexists_tac `Cc` >> simp[] >>
  qpat_x_assum `!X f g. _ ==> ?!h. _` (qspecl_then [`Cc`,
     `C.comp R Sg Cc g (C.comp R D Sg e iR)`,
     `C.comp P Sg Cc g (C.comp P D Sg e iP)`] mp_tac) >>
  impl_tac >- metis_tac[fagt_7_13_aux_1] >>
  simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum irule >>
  metis_tac[fagt_7_13_aux_1, fagt_7_13_aux_2]
QED

(* aux for 7.13: if n satisfies Acc(PC(a)) then H satisfies PC(a) *)
Theorem fagt_7_13_aux_6:
  !(C : ('o,'m) cat) M Mp R P Cc a H n.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    has_binary_coproducts C /\ has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    R IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M /\
    H IN C.obj /\ n IN C.hom R H /\
    acon_sat C Mp R H n (acc_of_con C M Mp R (con_atom P Cc a : ('m,'o,'i) constraint)) ==>
    con_sat C Mp H (con_atom P Cc a : ('m,'o,'i) constraint)
Proof
  rpt strip_tac >> pop_assum mp_tac >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`P`,`Cc`,`a`,`H`,`n`] mp_tac fagt_7_13_aux_4 >>
  simp[] >> disch_then kall_tac >>
  rw[fagt_7_2_def] >>
  `?D iR iP. is_coproduct C (R,P,D) (iR,iP)` by metis_tac[fagt_6_29_u1_def] >>
  `D IN C.obj /\ iR IN C.hom R D /\ iP IN C.hom P D` by fs[fagt_A_26_def] >>
  `?f. f IN C.hom D H /\ C.comp R D H f iR = n /\ C.comp P D H f iP = p`
    by (fs[fagt_A_26_def, EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `?Sg e m. Sg IN C.obj /\ e IN C.hom D Sg /\ m IN C.hom Sg H /\
            epi C D Sg e /\ m IN Mp /\ C.comp D Sg H m e = f`
    by metis_tac[fagt_6_29_u1_epi_def] >>
  qabbrev_tac `s = C.comp R D Sg e iR` >>
  qabbrev_tac `p0 = C.comp P D Sg e iP` >>
  `s IN C.hom R Sg /\ p0 IN C.hom P Sg`
    by metis_tac[fagt_7_13_aux_1] >>
  `C.comp R Sg H m s = n /\ C.comp P Sg H m p0 = p`
    by metis_tac[fagt_7_13_aux_2] >>
  `p0 IN Mp` by metis_tac[fagt_6_29_u1_comp_def] >>
  `jointly_epi C R P Sg s p0` by metis_tac[fagt_7_13_aux_5] >>
  first_x_assum (qspecl_then [`Sg`,`s`,`p0`,`m`] mp_tac) >> simp[] >>
  strip_tac >>
  drule_all fagt_7_13_aux_3 >>
  qmatch_goalsub_abbrev_tac `is_pushout C (P,Sg,Cc,T0) (p0,a) (q0,t0)` >>
  strip_tac >>
  `T0 IN C.obj /\ q0 IN C.hom Cc T0 /\ t0 IN C.hom Sg T0 /\
   C.comp P Cc T0 q0 a = C.comp P Sg T0 t0 p0` by fs[fagt_A_17_def] >>
  qexists_tac `C.comp Cc U H q (C.comp Cc T0 U u q0)` >>
  rpt conj_tac
  >- metis_tac[fagt_7_13_aux_1]
  >- metis_tac[fagt_6_29_u1_comp_def, fagt_7_13_aux_1] >>
  metis_tac[fagt_7_13_aux_1, fagt_7_13_aux_2]
QED

(* aux for 7.13: if H satisfies PC(a) then n satisfies Acc(PC(a)) *)
Theorem fagt_7_13_aux_7:
  !(C : ('o,'m) cat) M Mp R P Cc a H n.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    R IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M /\
    H IN C.obj /\ n IN C.hom R H /\
    con_sat C Mp H (con_atom P Cc a) ==>
    acon_sat C Mp R H n (acc_of_con C M Mp R (con_atom P Cc a : ('m,'o,'i) constraint))
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`Mp`,`R`,`P`,`Cc`,`a`,`H`,`n`] mp_tac fagt_7_13_aux_4 >>
  impl_tac >- simp[] >> disch_then (fn th => ONCE_REWRITE_TAC[th]) >>
  qpat_x_assum `con_sat _ _ _ _` mp_tac >> simp[fagt_7_2_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `C.comp P Sg H m p IN C.hom P H /\ C.comp P Sg H m p IN Mp`
    by metis_tac[fagt_7_13_aux_1, fagt_6_29_u1_comp_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  drule_all fagt_7_13_aux_3 >>
  qmatch_goalsub_abbrev_tac `is_pushout C (P,Sg,Cc,T0) (p,a) (q0,t0)` >>
  strip_tac >>
  `T0 IN C.obj /\ q0 IN C.hom Cc T0 /\ t0 IN C.hom Sg T0` by fs[fagt_A_17_def] >>
  `?h. h IN C.hom T0 H /\ C.comp Sg T0 H h t0 = m /\ C.comp Cc T0 H h q0 = q`
    by (fs[fagt_A_17_def, EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `?U u q2. U IN C.obj /\ u IN C.hom T0 U /\ q2 IN C.hom U H /\
            epi C T0 U u /\ q2 IN Mp /\ C.comp T0 U H q2 u = h`
    by metis_tac[fagt_6_29_u1_epi_def] >>
  qexistsl_tac [`U`,`u`,`q2`] >> simp[] >>
  `C.comp Sg T0 U u t0 IN C.hom Sg U /\ C.comp Cc T0 U u q0 IN C.hom Cc U`
    by metis_tac[fagt_7_13_aux_1] >>
  `C.comp Sg U H q2 (C.comp Sg T0 U u t0) = m /\
   C.comp Cc U H q2 (C.comp Cc T0 U u q0) = q`
    by metis_tac[fagt_7_13_aux_2] >>
  metis_tac[fagt_6_29_u1_comp_def]
QED

(* aux for 7.13: Acc(PC(a)) is an application condition over R *)
Theorem fagt_7_13_aux_8:
  !(C : ('o,'m) cat) M Mp R P Cc a.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    R IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M ==>
    acon_over C R (acc_of_con C M Mp R (con_atom P Cc a : ('m,'o,'i) constraint))
Proof
  rpt strip_tac >>
  simp[fagt_7_11_def, acon_over_def, PULL_EXISTS, SF CONJ_ss] >>
  simp[acc_gluings_def, acc_quotients_def, PULL_EXISTS, SF CONJ_ss] >>
  rpt gen_tac >> strip_tac >>
  drule_all fagt_7_13_aux_3 >> simp[fagt_A_17_def] >> strip_tac >>
  metis_tac[fagt_7_13_aux_1]
QED

(* aux for 7.13: the induction over the constraint *)
Theorem fagt_7_13_aux_9:
  !(C : ('o,'m) cat) M Mp.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    has_binary_coproducts C /\ has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp ==>
    !(c : ('m,'o,'i) constraint) R.
      con_in_M C M c /\ R IN C.obj ==>
      acon_over C R (acc_of_con C M Mp R c) /\
      !H n. H IN C.obj /\ n IN C.hom R H ==>
            (acon_sat C Mp R H n (acc_of_con C M Mp R c) <=> con_sat C Mp H c)
Proof
  rpt gen_tac >> strip_tac >>
  Induct
  >- simp[fagt_7_11_def, acon_over_def, fagt_7_6_def, fagt_7_2_def]
  >- (rpt gen_tac >> simp[con_in_M_def] >> strip_tac >> conj_tac
      >- (irule fagt_7_13_aux_8 >> simp[])
      >> rpt strip_tac >> eq_tac
      >- (strip_tac >> irule fagt_7_13_aux_6 >> simp[fagt_7_2_def] >> metis_tac[])
      >> strip_tac >> irule fagt_7_13_aux_7 >> fs[fagt_7_2_def])
  >- (simp[con_in_M_def, fagt_7_11_def, acon_over_def, fagt_7_6_def, fagt_7_2_def] >>
      metis_tac[])
  >- (simp[con_in_M_def, fagt_7_11_def, acon_over_def, fagt_7_6_def, fagt_7_2_def,
           PULL_EXISTS] >> metis_tac[])
  >> simp[con_in_M_def, fagt_7_11_def, acon_over_def, fagt_7_6_def, fagt_7_2_def,
          PULL_EXISTS] >> metis_tac[]
QED

(* Thm 7.13 p157 l32 | deps: Def 7.11, Def 7.2, Def 7.6, Def 7.8, Fact 7.9, Def A.15, Def A.16, Def A.17, Def A.26, 6.29-u1 | proof: book *)
Theorem fagt_7_13:
  !(C : ('o,'m) cat) M Mp (c : ('m,'o,'i) constraint) R.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    has_binary_coproducts C /\ has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    con_in_M C M c /\ R IN C.obj ==>
    acon_over C R (acc_of_con C M Mp R c) /\
    !H n. H IN C.obj /\ n IN C.hom R H ==>
          (acon_sat C Mp R H n (acc_of_con C M Mp R c) <=> con_sat C Mp H c)
Proof
  rpt gen_tac >>
  `(is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) <=>
   is_weak_adhesive_hlr_category C M` by metis_tac[fagt_6_4_aux_adh_weak] >>
  pop_assum SUBST1_TAC >> strip_tac >>
  qspecl_then [`C`,`M`,`Mp`] mp_tac fagt_7_13_aux_9 >> simp[]
QED
