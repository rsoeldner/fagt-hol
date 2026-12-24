Theory agraph11_3c6

Ancestors agraph11_3c4 agraph11_3c3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph8_11c4 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.3-c6: F(G(A)) has the tagged carriers of A *)
Theorem fagt_11_3_c6_aux_car:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg) s.
    INFINITE univ(:'s) /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A ==>
    (fobj DSIG TG (gobj DSIG TG A)).carrier s = IMAGE (\x. tagp (s, x)) (A.carrier s)
Proof
  rpt strip_tac >>
  drule fagt_11_3_c3_aux_atg >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[fobj_def, gobj_def, falg_def, fcar_def, finv_G_def, finv_t_def,
       finv_D_def, finv_Dcar_def] >>
  rw[EXTENSION, tcar_def] >> rw[EQ_IMP_THM] >> gvs[] >>
  fs[fagt_B_7_def, fagt_11_2_def, agsig_G_def, dsig_lift_def, SUBSET_DEF] >>
  metis_tac[NOT_IN_EMPTY]
QED

(* aux for 11.3-c6: beta_A drops the tag of an element of F(G(A)) *)
Definition fbeta_def:
  fbeta DSIG TG (A : ('s, 'o + 's agsig_op, 's) alg) =
    \s y. if y IN (fobj DSIG TG (gobj DSIG TG A)).carrier s then telt y else ARB
End

(* aux for 11.3-c6: the operations of F(G(A)) are those of A, tagged *)
Theorem fagt_11_3_c6_aux_op:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg) op w s args.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
    op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
    (fobj DSIG TG (gobj DSIG TG A)).opfn op
      (GENLIST (\i. tagp (EL i w, EL i args)) (LENGTH w)) =
    tagp (s, A.opfn op args)
Proof
rpt strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] assume_tac fagt_11_3_c6_aux_car >> gvs[] >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  `!s'. fcar TG (finv_G TG A) (finv_D DSIG A) (FST (finv_t DSIG TG A)) s' =
        IMAGE (\x. tagp (s',x)) (A.carrier s')` by
    (gen_tac >> first_x_assum (qspec_then `s'` (SUBST1_TAC o SYM)) >>
     simp[fobj_def, gobj_def, falg_def]) >>
  simp[fobj_def, gobj_def, falg_def] >>
  Q.SUBGOAL_THEN `?w' s'. op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w',s') /\
     LENGTH w = LENGTH w' /\
     !i. i < LENGTH w' ==> ?x. EL i (GENLIST (\i. tagp (EL i w,EL i args)) (LENGTH w)) =
                               tagp (EL i w',x) /\ x IN A.carrier (EL i w')`
    (fn th => REWRITE_TAC [th])
  >- (qexistsl_tac [`w`,`s`] >> rw[EL_GENLIST]) >>
  qpat_x_assum `op IN _` mp_tac >>
  simp[fagt_11_2_def, agsig_G_def, dsig_lift_def] >> strip_tac >>
  gvs[fraw_def, finv_G_def] >>
  TRY (Cases_on `args` >> gvs[] >> Cases_on `t` >> gvs[] >> NO_TAC) >>
  simp[finv_D_def] >>
  `!i. i < LENGTH w ==>
       EL i (GENLIST (\i. tagp (EL i w,EL i args)) (LENGTH w)) IN finv_Dcar DSIG A (EL i w)` by
    (rw[EL_GENLIST, finv_Dcar_def] >>
     `set w SUBSET DSIG.sorts` by metis_tac[fagt_11_3_c3_aux_uniq] >>
     fs[SUBSET_DEF, MEM_EL] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `?w' s'. x IN DSIG.ops (w',s') /\ LENGTH w = LENGTH w' /\
     !i. i < LENGTH w' ==>
         EL i (GENLIST (\i. tagp (EL i w,EL i args)) (LENGTH w)) IN finv_Dcar DSIG A (EL i w')`
    (fn th => REWRITE_TAC [th])
  >- (qexistsl_tac [`w`,`s`] >> simp[]) >>
  `(@s. ?w. x IN DSIG.ops (w,s)) = s` by (irule fagt_11_3_c3_aux_sel >> metis_tac[]) >>
  simp[] >> AP_TERM_TAC >> simp[LIST_EQ_REWRITE, EL_MAP, EL_GENLIST]
QED

(* aux for 11.3-c6: the inverse of beta_A tags each element with its sort *)
Definition ftag_def:
  ftag (A : ('s, 'o + 's agsig_op, 's) alg) =
    \s x. if x IN A.carrier s then tagp (s, x) else ARB
End

(* aux for 11.3-c6: F(G(A)) is an AGSIG(ATG)-algebra *)
Theorem fagt_11_3_c6_aux_obj:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    tgdisj DSIG TG /\
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    fobj DSIG TG (gobj DSIG TG A) IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj
Proof
  rpt strip_tac >>
  drule_all fagt_11_3_c3 >> strip_tac >>
  simp[fobj_def, gobj_def] >>
  irule (cj 1 (SIMP_RULE bool_ss [GSYM tgdisj_def] fagt_11_3_c1)) >>
  simp[] >> metis_tac[]
QED

(* aux for 11.3-c6: tagging is a homomorphism A -> F(G(A)) *)
Theorem fagt_11_3_c6_aux_tag:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    tgdisj DSIG TG /\
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG)) A
      (fobj DSIG TG (gobj DSIG TG A)) (ftag A) /\
    !s. BIJ (ftag A s) (A.carrier s) ((fobj DSIG TG (gobj DSIG TG A)).carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_11_3_c6_aux_obj >> strip_tac >>
  fs[fagt_11_2_cat_def, fagt_B_9_def] >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_car >>
  simp[] >> strip_tac >>
  conj_tac
  >- (simp[fagt_B_8_def] >> rpt conj_tac
      >- simp[ftag_def]
      >- simp[ftag_def]
      >> rpt strip_tac >>
      `A.opfn op args IN A.carrier s` by metis_tac[fagt_B_7_def] >>
      `GENLIST (\i. ftag A (EL i w) (EL i args)) (LENGTH w) =
       GENLIST (\i. tagp (EL i w, EL i args)) (LENGTH w)` by
        simp[LIST_EQ_REWRITE, EL_GENLIST, ftag_def] >>
      simp[ftag_def] >>
      irule (GSYM fagt_11_3_c6_aux_op) >> simp[] >> metis_tac[])
  >- (simp[BIJ_DEF, INJ_DEF, SURJ_DEF, ftag_def] >> metis_tac[])
QED

(* aux for 11.3-c6: beta_A is the inverse of the tagging *)
Theorem fagt_11_3_c6_aux_beta:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A ==>
    (!s x. x IN A.carrier s ==> fbeta DSIG TG A s (tagp (s, x)) = x) /\
    (!s y. y IN (fobj DSIG TG (gobj DSIG TG A)).carrier s ==>
           ?x. x IN A.carrier s /\ y = tagp (s, x))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_car >>
  simp[] >> strip_tac >>
  simp[fbeta_def] >> metis_tac[]
QED

(* aux for 11.3-c6: F(G(h)) acts on tagged elements as h *)
Theorem fagt_11_3_c6_aux_fg:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg) B h s x.
    INFINITE univ(:'s) /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
    x IN A.carrier s ==>
    fmor TG (gmor DSIG TG A B h) s (tagp (s, x)) = tagp (s, h s x)
Proof
  rpt strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_3_c3_aux_atg >> impl_tac >- simp[] >> strip_tac >>
  `!(s:'s) x (s':'s) (x':'s). (tagp (s,x) = tagp (s',x') <=> s = s' /\ x = x') /\
     tsrt (tagp (s,x)) = s /\ telt (tagp (s,x)) = x` by metis_tac[fagt_11_3_c3_aux_tag] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_car >>
  simp[] >> strip_tac >>
  `fcar TG (finv_G TG A) (finv_D DSIG A) (FST (finv_t DSIG TG A)) s =
   IMAGE (\x. tagp (s,x)) (A.carrier s)` by
    (first_x_assum (qspec_then `s` (SUBST1_TAC o SYM)) >>
     simp[fobj_def, gobj_def, falg_def]) >>
  `s IN TG.VG \/ s IN TG.EG \/ s IN TG.ENA \/ s IN TG.EEA \/ s IN DSIG.sorts` by
    (CCONTR_TAC >> fs[fagt_B_7_def, fagt_11_2_def, agsig_G_def, dsig_lift_def] >>
     fs[SUBSET_DEF] >> metis_tac[NOT_IN_EMPTY]) >>
  simp[fmor_def, gmor_def, gobj_def, fmap_def, ginv_G_def, ginv_D_def,
       tcar_def, finv_Dcar_def] >>
  rw[] >> metis_tac[]
QED

(* aux for 11.3-c6: beta_A is a homomorphism F(G(A)) -> A, inverse to the tagging *)
Theorem fagt_11_3_c6_aux_hom:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    tgdisj DSIG TG /\
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG))
      (fobj DSIG TG (gobj DSIG TG A)) A (fbeta DSIG TG A)
Proof
  rpt strip_tac >>
  drule_all fagt_11_3_c6_aux_tag >> strip_tac >>
  drule_all fagt_8_11_c4 >> strip_tac >>
  `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A` by
    fs[fagt_11_2_cat_def, fagt_B_9_def] >>
  drule_all fagt_11_3_c6_aux_beta >> strip_tac >>
  `fbeta DSIG TG A = alg_inv A (fobj DSIG TG (gobj DSIG TG A)) (ftag A)` by
    (simp[FUN_EQ_THM] >> rpt gen_tac >>
     Cases_on `x' IN (fobj DSIG TG (gobj DSIG TG A)).carrier x`
     >- (`?z. z IN A.carrier x /\ x' = tagp (x, z)` by metis_tac[] >>
         `x' = ftag A x z` by simp[ftag_def] >> metis_tac[])
     >- simp[fbeta_def, alg_inv_def]) >>
  simp[]
QED

(* Claim 11.3-c6 p223 l3 | deps: Claim 11.3-c1, Claim 11.3-c2, Claim 11.3-c3, Claim 11.3-c4, Def A.9, Def B.9 | proof: own *)
Theorem fagt_11_3_c6:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    (* beta_A : F(G(A)) -> A is an isomorphism *)
    (!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       iso (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))
         (fobj DSIG TG (gobj DSIG TG A)) A (fbeta DSIG TG A)) /\
    (* naturality: beta_B o F(G(h)) = h o beta_A *)
    (!A B h. h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B ==>
       (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).comp
         (fobj DSIG TG (gobj DSIG TG A)) (fobj DSIG TG (gobj DSIG TG B)) B
         (fbeta DSIG TG B) (fmor TG (gmor DSIG TG A B h)) =
       (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).comp
         (fobj DSIG TG (gobj DSIG TG A)) A B h (fbeta DSIG TG A))
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_obj >>
      simp[] >> strip_tac >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_tag >>
      simp[] >> strip_tac >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_hom >>
      simp[] >> strip_tac >>
      `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A` by
        fs[fagt_11_2_cat_def, fagt_B_9_def] >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_beta >>
      simp[] >> strip_tac >>
      simp[fagt_A_9_def] >>
      fs[fagt_11_2_cat_def, fagt_B_9_def] >>
      qexists_tac `ftag A` >> simp[FUN_EQ_THM] >> conj_tac >> rpt gen_tac
      >- (rw[ftag_def])
      >- (rw[ftag_def] >> metis_tac[]))
  >- (rpt strip_tac >>
      fs[fagt_11_2_cat_def, fagt_B_9_def] >>
      `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
       is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) B` by fs[fagt_B_8_def] >>
      simp[FUN_EQ_THM] >> qx_genl_tac [`s0`,`y`] >> rw[] >>
      `?z. z IN A.carrier s0 /\ y = tagp (s0, z)` by
        (qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_beta >>
         simp[] >> metis_tac[]) >>
      `h s0 z IN B.carrier s0` by fs[fagt_B_8_def] >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`,`B`,`h`,`s0`,`z`] mp_tac fagt_11_3_c6_aux_fg >>
      simp[] >> disch_then SUBST1_TAC >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`A`] mp_tac fagt_11_3_c6_aux_beta >>
      simp[] >> strip_tac >>
      qspecl_then [`DSIG`,`Sd`,`zc`,`TG`,`B`] mp_tac fagt_11_3_c6_aux_beta >>
      simp[])
QED
