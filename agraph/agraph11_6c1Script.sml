Theory agraph11_6c1

Ancestors agraph11_7 agraph11_5 agraph11_3 agraph11_3c4 agraph11_3c3 agraph11_3c2 agraph11_3c1
  agraph11_3c0 agraph9_19u1 agraph4_11c8 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4
  agraph8_1 algB_11_2 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.6-c1: F(f) in M_2 iff f in M_1, for f of AGraphs_ATG *)
Theorem fagt_11_6_c1_aux_f:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph) P Q M.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (M IN agraphs_atg_M DSIG Sd zc TG <=>
     (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
       agsig_M (agsig_G TG) (dsig_lift DSIG))
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc DSIG.sorts UNIV` by simp[INJ_DEF] >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >>
  `fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom
     (fobj DSIG TG P) (fobj DSIG TG Q)` by metis_tac[fagt_11_3_c2] >>
  gvs[] >>
  simp[fagt_11_7_aux_2, fagt_11_5_ag_def, ag919_M_def, fagt_8_10_typed_def,
       fagt_8_10_def] >>
  `is_typed_attr_gmor DSIG Sd zc TG (G1,D1) t1 (G2,D2) t2 (fG,fD)` by
    metis_tac[fagt_4_11_c8_aux_hom, pairTheory.PAIR_EQ] >>
  `(fG,fD) IN (AGraphs DSIG Sd).hom (G1,D1) (G2,D2)` by fs[fagt_8_7_mor_def] >>
  simp[fobj_def, falg_def, fmor_def, dsig_lift_def, agsig_G_def] >>
  `wf_egraph TG /\ is_egmor G1 TG (FST t1) /\ is_egmor G2 TG (FST t2) /\
   (!x. x IN TG.VD ==> x IN DSIG.sorts)` by metis_tac[fagt_11_3_c1_aux_typ] >>
  `!s x. x IN fcar TG G1 D1 (FST t1) s ==>
         fmap TG fG fD s x IN fcar TG G2 D2 (FST t2) s` by
    (rpt strip_tac >>
     qspecl_then [`DSIG`,`TG`,`G1`,`D1`,`t1`,`G2`,`D2`,`t2`,`fG`,`fD`,`s`,`x`]
       mp_tac fagt_11_3_c2_aux_car >> simp[]) >>
  `!s. s IN DSIG.sorts ==>
       fcar TG G1 D1 (FST t1) s = D1.carrier s /\
       fcar TG G2 D2 (FST t2) s = D2.carrier s /\
       (!x. fmap TG fG fD s x = fD s x)` by
    (rpt strip_tac >> fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >>
     simp[fcar_def, fmap_def] >> metis_tac[]) >>
  `!s. s IN DSIG.sorts ==>
       (BIJ (\x. if x IN fcar TG G1 D1 (FST t1) s then fmap TG fG fD s x else ARB)
          (fcar TG G1 D1 (FST t1) s) (fcar TG G2 D2 (FST t2) s) <=>
        BIJ (fD s) (D1.carrier s) (D2.carrier s))` by
    (rpt strip_tac >> res_tac >> simp[] >> irule BIJ_CONG >> simp[]) >>
  `!s. s IN DSIG.sorts ==>
       (INJ (\x. if x IN fcar TG G1 D1 (FST t1) s then fmap TG fG fD s x else ARB)
          (fcar TG G1 D1 (FST t1) s) (fcar TG G2 D2 (FST t2) s) <=>
        INJ (fD s) (D1.carrier s) (D2.carrier s))` by
    (rpt strip_tac >> res_tac >> simp[] >> irule INJ_CONG >> simp[]) >>
  simp[] >>
  `!s x. s IN TG.VG ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.VG /\ (FST t1).fVG x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.VG /\ (FST t2).fVG x = s) /\
     fmap TG fG fD s x = fG.fVG x` by
    (rpt gen_tac >> strip_tac >> simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.EG ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.EG /\ (FST t1).fEG x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.EG /\ (FST t2).fEG x = s) /\
     fmap TG fG fD s x = fG.fEG x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG` by metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.ENA ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.ENA /\ (FST t1).fENA x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.ENA /\ (FST t2).fENA x = s) /\
     fmap TG fG fD s x = fG.fENA x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG /\ s NOTIN TG.EG` by
       metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!s x. s IN TG.EEA ==>
     (x IN fcar TG G1 D1 (FST t1) s <=> x IN G1.EEA /\ (FST t1).fEEA x = s) /\
     (x IN fcar TG G2 D2 (FST t2) s <=> x IN G2.EEA /\ (FST t2).fEEA x = s) /\
     fmap TG fG fD s x = fG.fEEA x` by
    (rpt gen_tac >> strip_tac >>
     `s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA` by
       metis_tac[DISJOINT_DEF, IN_INTER, NOT_IN_EMPTY] >>
     simp[fmap_def, fcar_def]) >>
  `!x. x IN G1.VG ==> (FST t1).fVG x IN TG.VG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EG ==> (FST t1).fEG x IN TG.EG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.ENA ==> (FST t1).fENA x IN TG.ENA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EEA ==> (FST t1).fEEA x IN TG.EEA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.VG ==> fG.fVG x IN G2.VG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EG ==> fG.fEG x IN G2.EG` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.ENA ==> fG.fENA x IN G2.ENA` by fs[fagt_8_1_egmor_def] >>
  `!x. x IN G1.EEA ==> fG.fEEA x IN G2.EEA` by fs[fagt_8_1_egmor_def] >>
  rpt (qpat_x_assum `DISJOINT _ _` kall_tac) >>
  eq_tac >> strip_tac >> simp[] >>
  rpt strip_tac >>
  TRY (`s IN DSIG.sorts` by metis_tac[] >> metis_tac[BIJ_DEF] >> NO_TAC) >>
  simp[INJ_DEF] >> rpt strip_tac >>
  rpt (first_assum (fn th => irule (cj 2 (REWRITE_RULE[INJ_DEF] th)) >>
         rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC)) >>
  TRY (
   `(FST t1).fVG x IN TG.VG` by
     (qpat_x_assum `!x. x IN G1.VG ==> (FST t1).fVG x IN TG.VG`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fVG y = (FST t1).fVG x` by
     (qpat_x_assum `!v. v IN G1.VG ==> (FST t2).fVG _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fVG x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fEG x IN TG.EG` by
     (qpat_x_assum `!x. x IN G1.EG ==> (FST t1).fEG x IN TG.EG`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fEG y = (FST t1).fEG x` by
     (qpat_x_assum `!v. v IN G1.EG ==> (FST t2).fEG _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fEG x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fENA x IN TG.ENA` by
     (qpat_x_assum `!x. x IN G1.ENA ==> (FST t1).fENA x IN TG.ENA`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fENA y = (FST t1).fENA x` by
     (qpat_x_assum `!v. v IN G1.ENA ==> (FST t2).fENA _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fENA x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC) >>
  TRY (
   `(FST t1).fEEA x IN TG.EEA` by
     (qpat_x_assum `!x. x IN G1.EEA ==> (FST t1).fEEA x IN TG.EEA`
        (fn th => irule th) >> first_assum ACCEPT_TAC) >>
   `(FST t1).fEEA y = (FST t1).fEEA x` by
     (qpat_x_assum `!v. v IN G1.EEA ==> (FST t2).fEEA _ = _`
        (fn th => mp_tac (Q.SPEC `x` th) >> mp_tac (Q.SPEC `y` th)) >>
      asm_simp_tac bool_ss []) >>
   qpat_x_assum `!s. (((s IN TG.VG \/ _) \/ _) \/ _) \/ _ ==> _`
     (qspec_then `(FST t1).fEEA x` mp_tac) >>
   asm_simp_tac bool_ss [INJ_DEF] >> strip_tac >> first_x_assum irule >>
   asm_simp_tac bool_ss [] >> NO_TAC)
QED

(* aux for 11.6-c1: G(h) is injective on a tagged sort union iff h is on each sort *)
Theorem fagt_11_6_c1_aux_tinj:
  !S (A : ('s, 'p, 's) alg) (B : ('s, 'p, 's) alg) h.
    INFINITE univ(:'s) /\ (!s x. x IN A.carrier s ==> h s x IN B.carrier s) ==>
    (INJ (\a. if a IN tcar S A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB)
       (tcar S A) (tcar S B) <=>
     !s. s IN S ==> INJ (h s) (A.carrier s) (B.carrier s))
Proof
  rpt gen_tac >> strip_tac >> drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[INJ_DEF, tcar_def, PULL_EXISTS] >> eq_tac >> rpt strip_tac >>
  metis_tac[]
QED

(* aux for 11.6-c1: G(h) is bijective on a tagged data sort iff h is *)
Theorem fagt_11_6_c1_aux_tbij:
  !s (A : ('s, 'p, 's) alg) (B : ('s, 'p, 's) alg) h.
    INFINITE univ(:'s) /\ (!s x. x IN A.carrier s ==> h s x IN B.carrier s) ==>
    (BIJ (\a. if ?x. a = tagp (s, x) /\ x IN A.carrier s then tagp (s, h s (telt a)) else ARB)
       {a | ?x. a = tagp (s, x) /\ x IN A.carrier s}
       {a | ?x. a = tagp (s, x) /\ x IN B.carrier s} <=>
     BIJ (h s) (A.carrier s) (B.carrier s))
Proof
  rpt gen_tac >> strip_tac >> drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[BIJ_DEF, INJ_DEF, SURJ_DEF, PULL_EXISTS] >> eq_tac >> rpt strip_tac >>
  gvs[] >> metis_tac[]
QED

(* aux for 11.6-c1: h in M_2 iff F^-1(h) in M_1, for h of AGSIG(ATG)-Alg *)
Theorem fagt_11_6_c1_aux_g:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph) A B h.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B ==>
    ((A, (h, B)) IN agsig_M (agsig_G TG) (dsig_lift DSIG) <=>
     gmor DSIG TG A B h IN agraphs_atg_M DSIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ zc DSIG.sorts UNIV` by simp[INJ_DEF] >>
  `gmor DSIG TG A B h IN (AGraphs_ATG DSIG Sd zc TG).hom (gobj DSIG TG A) (gobj DSIG TG B)` by
    metis_tac[fagt_11_3_c4] >>
  `is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG)) A B h` by
    fs[fagt_11_2_cat_def, fagt_B_9_def] >>
  `!s x. x IN A.carrier s ==> h s x IN B.carrier s` by fs[fagt_B_8_def] >>
  simp[fagt_11_7_aux_2, fagt_11_5_ag_def, ag919_M_def, fagt_8_10_typed_def,
       fagt_8_10_def, gmor_def, gobj_def] >>
  `is_typed_attr_gmor DSIG Sd zc TG (finv_G TG A,finv_D DSIG A) (finv_t DSIG TG A)
     (finv_G TG B,finv_D DSIG B) (finv_t DSIG TG B) (ginv_G TG A h,ginv_D DSIG A h)` by
    (qpat_x_assum `gmor _ _ _ _ _ IN _` mp_tac >>
     asm_simp_tac (srw_ss()) [fagt_4_11_c8_aux_hom, gmor_def, gobj_def]) >>
  `(ginv_G TG A h,ginv_D DSIG A h) IN (AGraphs DSIG Sd).hom
     (finv_G TG A,finv_D DSIG A) (finv_G TG B,finv_D DSIG B)` by fs[fagt_8_7_mor_def] >>
  asm_rewrite_tac[] >>
  `!x. x IN TG.VD ==> x IN DSIG.sorts` by
    (drule fagt_11_3_c3_aux_atg >> simp[SUBSET_DEF]) >>
  rpt (qpat_x_assum `gmor _ _ _ _ _ IN _` kall_tac) >>
  rpt (qpat_x_assum `is_typed_attr_gmor _ _ _ _ _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN (AGraphs _ _).hom _ _` kall_tac) >>
  rpt (qpat_x_assum `is_hom _ _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN (AGSIG_Alg _ _).hom _ _` kall_tac) >>
  simp[agsig_G_def, dsig_lift_def, finv_G_def, finv_D_def, finv_Dcar_def,
       ginv_G_def, ginv_D_def, fagt_11_6_c1_aux_tinj, fagt_11_6_c1_aux_tbij] >>
  eq_tac >> rw[] >> metis_tac[BIJ_DEF]
QED

(* Claim 11.6-c1 p226 l3 | deps: Thm 11.3, Def 11.5, Def 8.10, Def 11.1, Def 11.2 | proof: own *)
Theorem fagt_11_6_c1:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    (!P Q M. M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
       (M IN agraphs_atg_M DSIG Sd zc TG <=>
        ((ffun DSIG Sd zc TG).fobj P, ((ffun DSIG Sd zc TG).fmor P Q M, (ffun DSIG Sd zc TG).fobj Q))
          IN agsig_M (agsig_G TG) (dsig_lift DSIG))) /\
    (!A B h. h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B ==>
       ((A, (h, B)) IN agsig_M (agsig_G TG) (dsig_lift DSIG) <=>
        (gfun DSIG TG).fmor A B h IN agraphs_atg_M DSIG Sd zc TG))
Proof
  rpt gen_tac >> strip_tac >> conj_tac >> rpt strip_tac
  >- (`P IN (AGraphs_ATG DSIG Sd zc TG).obj /\ Q IN (AGraphs_ATG DSIG Sd zc TG).obj` by
        (qpat_x_assum `M IN _` mp_tac >> simp[fagt_8_8_def, fagt_A_5_def] >>
         rpt strip_tac >> fs[]) >>
      simp[ffun_def] >> metis_tac[fagt_11_6_c1_aux_f])
  >> `A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
      B IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj` by
       fs[fagt_11_2_cat_def, fagt_B_9_def, fagt_B_8_def] >>
  simp[gfun_def] >> metis_tac[fagt_11_6_c1_aux_g]
QED
