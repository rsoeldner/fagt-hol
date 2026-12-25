Theory agraph10_4c3a

Ancestors agraph10_2 agraph9_15c1 agraph9_14 agraph9_12 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 agraph4_11c8 hlr4_27 hlr4_11c6 graph2_2b graph2_2 algB_16 algB_15 algB_14 algB_11c1 algB_8 graph2_3 catA_1 alist list pred_set relation

(* aux for 10.4-c3: the derived span of a two-step transformation is the pullback of the two contexts *)
Theorem fagt_10_4_c3_aux_two:
  !SIG Sd zc TG Alg1 GL1 tL1 GK1 tK1 GR1 tR1 l1 r1 G0 m1 D1 k1 f1 G1 n1 g1
     Alg2 GL2 tL2 GK2 tK2 GR2 tR2 l2 r2 m2 D2 k2 f2 G2 n2 g2 D d2 d3.
    attr_dpo_step SIG Sd zc TG Alg1 (GL1,tL1) (GK1,tK1) (GR1,tR1) l1 r1
      G0 m1 D1 k1 f1 G1 n1 g1 /\
    attr_dpo_step SIG Sd zc TG Alg2 (GL2,tL2) (GK2,tK2) (GR2,tR2) l2 r2
      G1 m2 D2 k2 f2 G2 n2 g2 /\
    is_pullback (AGraphs_ATG SIG Sd zc TG) (D,D2,D1,G1) (g1,f2) (d3,d2) ==>
    attr_derived_span SIG Sd zc TG
      [((Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1),(G0,m1,D1,k1,f1,G1,n1,g1));
       ((Alg2,(GL2,tL2),(GK2,tK2),(GR2,tR2),l2,r2),(G1,m2,D2,k2,f2,G2,n2,g2))]
      G0 D G2
      ((AGraphs_ATG SIG Sd zc TG).comp D D1 G0 f1 d2)
      ((AGraphs_ATG SIG Sd zc TG).comp D D2 G2 g2 d3)
Proof
  rpt strip_tac >>
  `attr_derived_span SIG Sd zc TG
     [((Alg1,(GL1,tL1),(GK1,tK1),(GR1,tR1),l1,r1),(G0,m1,D1,k1,f1,G1,n1,g1))]
     G0 D1 G1 f1 g1` by metis_tac[fagt_10_2_rules] >>
  drule_all (cj 4 fagt_10_2_rules) >> simp[SNOC]
QED

(* aux for 10.4-c3: a morphism out of an mm_gr graph, given on nodes, edges, attribute edges and data *)
Definition c1043_mor_def:
  c1043_mor (A : (mm_el, dsig_op, mm_el) alg) (G : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
            fV fE fNA fEA dv =
    (<| fVG := (\v. if v IN G.VG then fV v else ARB) ;
        fVD := (\x. if x IN G.VD then dv x else ARB) ;
        fEG := (\e. if e IN G.EG then fE e else ARB) ;
        fENA := (\e. if e IN G.ENA then fNA e else ARB) ;
        fEEA := (\e. if e IN G.EEA then fEA e else ARB) |>,
     (\s x. if x IN A.carrier s then dv x else ARB))
End

(* aux for 10.4-c3: the typed attributed graph mm_gr over A with typing ty *)
Definition c1043_ob_def:
  c1043_ob (A : (mm_el, dsig_op, mm_el) alg) Fm ty V E NA EA =
    ((mm_gr A Fm V E NA EA, A), mm_ty A ty (mm_gr A Fm V E NA EA))
End

(* aux for 10.4-c3: c1043_mor between mm_gr graphs is a morphism of typed attributed graphs *)
Theorem fagt_10_4_c3_aux_mor:
  !A B sG tG sNA tNA sEA tEA ty V E NA EA sG' tG' sNA' tNA' sEA' tEA' ty' V' E' NA' EA'
     fV fE fNA fEA dv.
    is_alg mm_sig A /\ is_alg mm_sig B /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (A.carrier s1) (A.carrier s2)) /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (B.carrier s1) (B.carrier s2)) /\
    mm_ok A (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
    mm_ok B (sG',tG',sNA',tNA',sEA',tEA') ty' V' E' NA' EA' /\
    is_hom mm_sig A B (\s x. if x IN A.carrier s then dv x else ARB) /\
    (!v. v IN V ==> fV v IN V' /\ mm_fn ty' (fV v) = mm_fn ty v) /\
    (!e. e IN E ==> fE e IN E' /\ mm_fn ty' (fE e) = mm_fn ty e /\
         mm_fn sG' (fE e) = fV (mm_fn sG e) /\ mm_fn tG' (fE e) = fV (mm_fn tG e)) /\
    (!e. e IN NA ==> fNA e IN NA' /\ mm_fn ty' (fNA e) = mm_fn ty e /\
         mm_fn sNA' (fNA e) = fV (mm_fn sNA e) /\ mm_fn tNA' (fNA e) = dv (mm_fn tNA e)) /\
    (!e. e IN EA ==> fEA e IN EA' /\ mm_fn ty' (fEA e) = mm_fn ty e /\
         mm_fn sEA' (fEA e) = fE (mm_fn sEA e) /\ mm_fn tEA' (fEA e) = dv (mm_fn tEA e)) ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG
      (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A)
      (mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
      (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B)
      (mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA'))
      (c1043_mor A (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA) fV fE fNA fEA dv)
Proof
  rpt gen_tac >> strip_tac >>
  `!s x. s IN mm_SD /\ x IN A.carrier s ==> (@s'. s' IN mm_SD /\ x IN A.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. s IN mm_SD /\ x IN B.carrier s ==> (@s'. s' IN mm_SD /\ x IN B.carrier s') = s` by
    metis_tac[fagt_9_6_u1_aux_sel] >>
  `!s x. x IN A.carrier s ==> dv x IN B.carrier s` by
    (fs[fagt_B_8_def] >> rpt strip_tac >> first_x_assum (qspecl_then [`s`,`x`] mp_tac) >>
     simp[]) >>
  `((mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, A),
    mm_ty A ty (mm_gr A (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
   ((mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA', B),
    mm_ty B ty' (mm_gr B (sG',tG',sNA',tNA',sEA',tEA') V' E' NA' EA')) IN
     (AGraphs_ATG mm_sig mm_SD I mm_TG).obj` by
    (conj_tac >> irule fagt_9_6_u1_aux_obj >> simp[]) >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  fs[fagt_8_8_def, fagt_A_5_def] >>
  simp[fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  conj_tac
  >- (rpt conj_tac
      >- (simp[fagt_8_1_egmor_def, c1043_mor_def] >> simp[mm_gr_def] >> fs[mm_ok_def] >>
          simp[PULL_EXISTS] >> rpt strip_tac >> rw[] >>
          TRY (qexists_tac `x` >> simp[] >> NO_TAC) >> metis_tac[])
      >- simp[c1043_mor_def]
      >> simp[c1043_mor_def, mm_gr_def, PULL_EXISTS] >> rpt strip_tac >> rw[] >> metis_tac[])
  >> simp[c1043_mor_def, mm_ty_def, egmor_comp_def, FUN_EQ_THM] >> fs[mm_gr_def, PULL_EXISTS] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 10.4-c3: the pushout of sets of C <- A -> B, A a subset of B, adding g(B - A) to C *)
Theorem fagt_10_4_c3_aux_spo:
  !A B C (g : 'a -> 'a).
    A SUBSET B /\ (!x y. x IN B /\ y IN B /\ g x = g y ==> x = y) /\
    (!x. x IN A ==> g x IN C) /\ (!x. x IN B /\ x NOTIN A ==> g x NOTIN C) ==>
    spo A B C (\x. if x IN A then x else ARB) (\x. if x IN A then g x else ARB)
      (C UNION IMAGE g (B DIFF A)) (\c. if c IN C then c else ARB) (\b. if b IN B then g b else ARB)
Proof
  rpt strip_tac >> simp[spo_def] >> rpt conj_tac
  >- (rpt strip_tac >> Cases_on `b IN A` >> metis_tac[])
  >- (rpt strip_tac
      >- (disj2_tac >> qexists_tac `z` >> simp[])
      >> disj1_tac >> qexists_tac `x` >> simp[])
  >> rpt gen_tac >> strip_tac >> eq_tac
  >- (Cases_on `u` >> Cases_on `v` >> fs[po_ok_def, po_val_def] >> rpt strip_tac >>
      fs[EQC_REFL]
      >- (`x = x'` by metis_tac[] >> simp[EQC_REFL])
      >- (`x IN A` by metis_tac[] >> irule EQC_R >> simp[po_rel_def] >> qexists_tac `x` >>
          fs[SUBSET_DEF])
      >> `x IN A` by metis_tac[] >> irule EQC_SYM >> irule EQC_R >> simp[po_rel_def] >>
      qexists_tac `x` >> fs[SUBSET_DEF])
  >> strip_tac >> irule spo_aux_1 >>
  qexistsl_tac [`A`,`\x. if x IN A then x else ARB`,`\x. if x IN A then g x else ARB`] >>
  rw[] >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 10.4-c3: a function on U is unchanged by first applying the inverse of the identity on U *)
Theorem fagt_10_4_c3_aux_inv1:
  !U (dv : mm_el -> mm_el).
    !v. (if v IN U then dv v else ARB) =
        if v IN U then
          if set_inv U U (\v. if v IN U then v else ARB) v IN U then
            dv (set_inv U U (\v. if v IN U then v else ARB) v)
          else ARB
        else ARB
Proof
  rw[fagt_9_15_c1_aux_setinv_id]
QED

(* aux for 10.4-c3: the same for the inverse of the identity of an algebra *)
Theorem fagt_10_4_c3_aux_inv2:
  !(A : (mm_el, dsig_op, mm_el) alg) (dv : mm_el -> mm_el).
    !s x. (if x IN A.carrier s then dv x else ARB) =
          if x IN A.carrier s then
            if alg_inv A A (\s x. if x IN A.carrier s then x else ARB) s x IN A.carrier s then
              dv (alg_inv A A (\s x. if x IN A.carrier s then x else ARB) s x)
            else ARB
          else ARB
Proof
  rw[fagt_9_15_c1_aux_alginv_id]
QED

(* aux for 10.4-c3: the componentwise pushout of R <- K -> D, K a subgraph of R, adding the image of R - K to D *)
Theorem fagt_10_4_c3_aux_apo:
  !sGp tGp sNAp tNAp sEAp tEAp typ VK EK NAK EAK VR ER NAR EAR
     sGa tGa sNAa tNAa sEAa tEAa tya V E NA EA
     sGh tGh sNAh tNAh sEAh tEAh VH EH NAH EAH fV fE fNA fEA dv.
    mm_ok mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) typ VR ER NAR EAR /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR /\
    mm_ok mm_D (sGa,tGa,sNAa,tNAa,sEAa,tEAa) tya V E NA EA /\
    (!x y. x IN VR /\ y IN VR /\ fV x = fV y ==> x = y) /\
    (!x y. x IN ER /\ y IN ER /\ fE x = fE y ==> x = y) /\
    (!x y. x IN NAR /\ y IN NAR /\ fNA x = fNA y ==> x = y) /\
    (!x y. x IN EAR /\ y IN EAR /\ fEA x = fEA y ==> x = y) /\
    (!x. x IN VK ==> fV x IN V) /\ (!x. x IN VR /\ x NOTIN VK ==> fV x NOTIN V) /\
    (!x. x IN EK ==> fE x IN E) /\ (!x. x IN ER /\ x NOTIN EK ==> fE x NOTIN E) /\
    (!x. x IN NAK ==> fNA x IN NA) /\ (!x. x IN NAR /\ x NOTIN NAK ==> fNA x NOTIN NA) /\
    (!x. x IN EAK ==> fEA x IN EA) /\ (!x. x IN EAR /\ x NOTIN EAK ==> fEA x NOTIN EA) /\
    VH = V UNION IMAGE fV (VR DIFF VK) /\ EH = E UNION IMAGE fE (ER DIFF EK) /\
    NAH = NA UNION IMAGE fNA (NAR DIFF NAK) /\ EAH = EA UNION IMAGE fEA (EAR DIFF EAK) /\
    (!e. e IN ER ==> mm_fn sGh (fE e) = fV (mm_fn sGp e) /\ mm_fn tGh (fE e) = fV (mm_fn tGp e)) /\
    (!e. e IN NAR ==> mm_fn sNAh (fNA e) = fV (mm_fn sNAp e) /\
                      mm_fn tNAh (fNA e) = dv (mm_fn tNAp e)) /\
    (!e. e IN EAR ==> mm_fn sEAh (fEA e) = fE (mm_fn sEAp e) /\
                      mm_fn tEAh (fEA e) = dv (mm_fn tEAp e)) /\
    (!e. e IN E ==> mm_fn sGh e = mm_fn sGa e /\ mm_fn tGh e = mm_fn tGa e) /\
    (!e. e IN NA ==> mm_fn sNAh e = mm_fn sNAa e /\ mm_fn tNAh e = mm_fn tNAa e) /\
    (!e. e IN EA ==> mm_fn sEAh e = mm_fn sEAa e /\ mm_fn tEAh e = mm_fn tEAa e) ==>
    apo (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK, mm_T)
        (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR, mm_T)
        (mm_gr mm_D (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA, mm_D)
        (mm_inc mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VK EK NAK EAK) fV fE fNA fEA dv)
        (mm_gr mm_D (sGh,tGh,sNAh,tNAh,sEAh,tEAh) VH EH NAH EAH, mm_D)
        (c1043_mor mm_D (mm_gr mm_D (sGa,tGa,sNAa,tNAa,sEAa,tEAa) V E NA EA)
           (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))
        (c1043_mor mm_T (mm_gr mm_T (sGp,tGp,sNAp,tNAp,sEAp,tEAp) VR ER NAR EAR) fV fE fNA fEA dv)
Proof
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `(!x. x IN mm_TG.ENA ==> mm_TG.targetNA x IN mm_SD) /\
   (!x. x IN mm_TG.EEA ==> mm_TG.targetEA x IN mm_SD)` by simp[fagt_9_6_u1_aux_tg] >>
  `spo VK VR V (\x. if x IN VK then x else ARB) (\x. if x IN VK then fV x else ARB)
     (V UNION IMAGE fV (VR DIFF VK)) (\c. if c IN V then c else ARB)
     (\b. if b IN VR then fV b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EK ER E (\x. if x IN EK then x else ARB) (\x. if x IN EK then fE x else ARB)
     (E UNION IMAGE fE (ER DIFF EK)) (\c. if c IN E then c else ARB)
     (\b. if b IN ER then fE b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo NAK NAR NA (\x. if x IN NAK then x else ARB) (\x. if x IN NAK then fNA x else ARB)
     (NA UNION IMAGE fNA (NAR DIFF NAK)) (\c. if c IN NA then c else ARB)
     (\b. if b IN NAR then fNA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `spo EAK EAR EA (\x. if x IN EAK then x else ARB) (\x. if x IN EAK then fEA x else ARB)
     (EA UNION IMAGE fEA (EAR DIFF EAK)) (\c. if c IN EA then c else ARB)
     (\b. if b IN EAR then fEA b else ARB)` by
    (irule fagt_10_4_c3_aux_spo >> metis_tac[]) >>
  `(!e. e IN ER ==> mm_fn sGp e IN VR /\ mm_fn tGp e IN VR) /\
   (!e. e IN NAR ==> mm_fn sNAp e IN VR /\
                     mm_fn tNAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD)) /\
   (!e. e IN EAR ==> mm_fn sEAp e IN ER /\
                     mm_fn tEAp e IN BIGUNION (IMAGE mm_T.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_T _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  `(!e. e IN E ==> mm_fn sGa e IN V /\ mm_fn tGa e IN V) /\
   (!e. e IN NA ==> mm_fn sNAa e IN V /\
                    mm_fn tNAa e IN BIGUNION (IMAGE mm_D.carrier mm_SD)) /\
   (!e. e IN EA ==> mm_fn sEAa e IN E /\
                    mm_fn tEAa e IN BIGUNION (IMAGE mm_D.carrier mm_SD))` by
    (qpat_x_assum `mm_ok mm_D _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC[mm_ok_def] >> strip_tac >>
     simp_tac std_ss [IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >> metis_tac[]) >>
  PURE_REWRITE_TAC[apo_def, mm_inc_def, c1043_mor_def, pairTheory.FST, pairTheory.SND,
                   egmor_id_def, fagt_9_15_c1_aux_gr] >>
  qabbrev_tac `UT = BIGUNION (IMAGE mm_T.carrier mm_SD)` >>
  qabbrev_tac `UD = BIGUNION (IMAGE mm_D.carrier mm_SD)` >>
  simp_tac (srw_ss()) [fagt_9_15_c1_aux_gr] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt (qpat_x_assum `spo _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `mm_ok _ _ _ _ _ _ _` kall_tac) >>
  TRY (simp_tac std_ss [FUN_EQ_THM] >>
       FIRST [MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv1, MATCH_ACCEPT_TAC fagt_10_4_c3_aux_inv2]) >>
  rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED
