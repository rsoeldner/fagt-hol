Theory hlr7_15c1a

Ancestors hlr7_13 hlr7_11 hlr7_6 hlr7_2 hlr7_1c1 hlr6_29u1 hlr4_21g hlr4_21b hlr4_21a hlr4_21u1 agraph11_11 graph2_1 hlr4_13 catA_1b catA_1 pred_set

(* aux for 7.15-c1: the image of a net morphism f : A -> B, with the pre and post of B *)
Definition pt_img_def:
  pt_img (A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (f : ('p,'p,'t,'t) ptmor) =
    <| places := IMAGE f.fP A.places; trans := IMAGE f.fT A.trans;
       pre := B.pre; post := B.post |>
End

(* aux for 7.15-c1: f factors as f : A -> img f followed by the inclusion img f -> B *)
Theorem c715a_aux_1:
  !(A : ('p,'t) ptnet) B f.
    wf_ptnet A /\ wf_ptnet B /\ is_ptmor A B f ==>
    wf_ptnet (pt_img A B f) /\ is_ptmor A (pt_img A B f) f /\
    inj_ptmor (pt_img A B f) B (ptmor_id (pt_img A B f)) /\
    ptmor_comp A (ptmor_id (pt_img A B f)) f = f
Proof
  rpt gen_tac >> strip_tac >>
  `wf_ptnet (pt_img A B f)` by
    (fs[fagt_4_21_u1_def, fagt_4_21_u1_ptmor_def, pt_img_def, PULL_EXISTS] >>
     rpt strip_tac >> irule fagt_4_21_aux_mem >> simp[] >> metis_tac[]) >>
  `is_ptmor A (pt_img A B f) f` by
    (fs[fagt_4_21_u1_ptmor_def, pt_img_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> conj_tac
  >- (fs[fagt_4_21_u1_inj_def, fagt_4_21_u1_ptmor_def, ptmor_id_def, restrict_def,
         pt_img_def, PULL_EXISTS] >>
      rpt strip_tac >> TRY (metis_tac[]) >>
      `ms_push (IMAGE f.fP A.places) (restrict (IMAGE f.fP A.places) (\p. p)) =
       ms_push (IMAGE f.fP A.places) (\p. p)` by
        (irule fagt_4_21_aux_3 >> simp[restrict_def]) >>
      fs[restrict_def] >>
      `fcm_multiset (IMAGE f.fP A.places) (B.pre (f.fT x)) /\
       fcm_multiset (IMAGE f.fP A.places) (B.post (f.fT x))` by
        (qpat_x_assum `wf_ptnet <| places := _; trans := _; pre := _; post := _ |>` mp_tac >>
         simp[fagt_4_21_u1_def, PULL_EXISTS] >> metis_tac[]) >>
      rfs[] >> CONV_TAC SYM_CONV >> irule fagt_4_21_aux_2 >> simp[] >> metis_tac[])
  >> rewrite_tac[fagt_4_21_aux_57] >>
  fs[fagt_4_21_u1_ptmor_def, ptmor_id_def, restrict_def, pt_img_def] >> metis_tac[]
QED

(* aux for 7.15-c1: a net morphism surjective on places and transitions is an epimorphism *)
Theorem c715a_aux_2:
  !(A : ('p,'t) ptnet) B f.
    wf_ptnet A /\ wf_ptnet B /\ is_ptmor A B f /\
    IMAGE f.fP A.places = B.places /\ IMAGE f.fT A.trans = B.trans ==>
    epi PTNets A B f
Proof
  rpt strip_tac >> simp[fagt_A_12_epi_def, fagt_4_21_aux_51] >>
  rpt strip_tac >> fs[cj 1 fagt_4_21_aux_52] >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  fs[fagt_4_21_u1_ptmor_def, EXTENSION] >> conj_tac >> gen_tac
  >- (Cases_on `x IN B.places` >> metis_tac[])
  >> Cases_on `x IN B.trans` >> metis_tac[]
QED

(* aux for 7.15-c1: PTNets with M' the injective morphisms has a weak epi-M' factorisation *)
Theorem c715a_aux_3:
  has_weak_epi_mprime_factorization
    (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)) ptnets_M
Proof
  rw[fagt_6_29_u1_epi_def, fagt_11_11_aux_1, PULL_EXISTS, fagt_4_21_aux_51] >>
  rename1 `is_ptmor A B f` >>
  drule_all c715a_aux_1 >> strip_tac >>
  qexistsl_tac [`pt_img A B f`, `f`, `ptmor_id (pt_img A B f)`] >>
  fs[fagt_7_1_c1_aux_2, fagt_4_21_aux_47, fagt_4_21_u1_inj_def] >>
  irule c715a_aux_2 >> simp[] >> simp[pt_img_def]
QED

(* aux for 7.15-c1: injective net morphisms are closed under composition and decomposition *)
Theorem c715a_aux_4:
  mprime_comp_decomp_closed
    (tag_cat (PTNets : (('p,'p,'t,'t) ptmor, ('p,'t) ptnet) cat)) ptnets_M
Proof
  rw[fagt_6_29_u1_comp_def, fagt_11_11_aux_1, fagt_4_21_aux_51] >>
  gvs[fagt_4_21_aux_47, fagt_4_21_aux_51] >> metis_tac[fagt_4_21_aux_48]
QED

(* aux for 7.15-c1: Acc(PC(a)) gives PC(a), given only the coproduct of R and P *)
Theorem c715a_aux_5:
  !(C : ('o,'m) cat) M Mp R P Cc a H n D iR iP.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_coproduct C (R,P,D) (iR,iP) /\ has_weak_epi_mprime_factorization C Mp /\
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

(* aux for 7.15-c1: Acc(not PC(a)) holds for n iff not PC(a) holds in H, given the coproduct of R and P *)
Theorem c715a_aux_6:
  !(C : ('o,'m) cat) M Mp R P Cc a H n D iR iP.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_coproduct C (R,P,D) (iR,iP) /\ has_weak_epi_mprime_factorization C Mp /\
    mprime_comp_decomp_closed C Mp /\
    R IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\ a IN M /\
    H IN C.obj /\ n IN C.hom R H ==>
    (acon_sat C Mp R H n
       (acc_of_con C M Mp R (con_neg (con_atom P Cc a) : ('m,'o,'i) constraint)) <=>
     con_sat C Mp H (con_neg (con_atom P Cc a) : ('m,'o,'i) constraint))
Proof
  rpt strip_tac >>
  rewrite_tac[CONJUNCT1 (CONJUNCT2 (CONJUNCT2 fagt_7_11_def)), cj 3 fagt_7_6_def,
              cj 3 fagt_7_2_def] >>
  asm_rewrite_tac[] >>
  `acon_sat C Mp R H n (acc_of_con C M Mp R (con_atom P Cc a : ('m,'o,'i) constraint)) <=>
   con_sat C Mp H (con_atom P Cc a : ('m,'o,'i) constraint)` suffices_by simp[] >>
  eq_tac >> strip_tac
  >- (irule c715a_aux_5 >> asm_rewrite_tac[] >> metis_tac[])
  >> irule fagt_7_13_aux_7 >> asm_rewrite_tac[] >> fs[fagt_7_2_def]
QED
