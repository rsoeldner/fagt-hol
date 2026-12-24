Theory agraph11_16

Ancestors agraph10_15c1 agraph9_19u1 hlr6_29u1 agraph12_2c3 agraph11_11 agraph11_9 agraph11_8 agraph11_5 agraph11_3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph9_21c3 agraph8_14 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 hlr5_29 hlr5_27 hlr4_26 hlr4_1b graph2_2b graph2_2 algB_11_2 algB_9 algB_8 algB_7 catA_3 catA_1 pred_set

(* aux for 11.16: the homomorphisms of AGSIG-Alg injective on the sorts in X *)
Definition agsig_inj_def:
  agsig_inj GSIG DSIG X =
    {h | ?A f B. h = (A,(f,B)) /\ f IN (AGSIG_Alg GSIG DSIG).hom A B /\
         !s. s IN X ==> INJ (f s) (A.carrier s) (B.carrier s)}
End

(* aux for 11.16: a smaller set of sorts gives a larger class *)
Theorem fagt_11_16_aux_sub:
  !GSIG DSIG X Y. Y SUBSET X ==> agsig_inj GSIG DSIG X SUBSET agsig_inj GSIG DSIG Y
Proof
  rw[agsig_inj_def, SUBSET_DEF] >> metis_tac[]
QED

(* aux for 11.16: injectivity on a sort passes along a pushout of an M-morphism *)
Theorem fagt_11_16_aux_po:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g X.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    (A,(m,B)) IN agsig_M GSIG DSIG /\ (A,(f,Cc)) IN agsig_inj GSIG DSIG X ==>
    (B,(g,D)) IN agsig_inj GSIG DSIG X
Proof
  rpt strip_tac >>
  `f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\ g IN (AGSIG_Alg GSIG DSIG).hom B D /\
   n IN (AGSIG_Alg GSIG DSIG).hom Cc D /\
   (AGSIG_Alg GSIG DSIG).comp A B D g m = (AGSIG_Alg GSIG DSIG).comp A Cc D n f` by
    fs[fagt_2_16_def] >>
  `!s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
         (m s, f s) (n s, g s)` by
    (qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
       (CONJUNCT1 (CONJUNCT2 fagt_11_8)) >>
     impl_tac >- asm_rewrite_tac[] >> metis_tac[]) >>
  fs[agsig_inj_def] >> rpt strip_tac >>
  metis_tac[fagt_11_8_aux_6, fagt_2_27_aux_6]
QED

(* aux for 11.16: injectivity on a sort passes back along a pullback *)
Theorem fagt_11_16_aux_pb:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g X.
    INFINITE univ(:'a) /\
    is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f) /\
    (B,(g,D)) IN agsig_inj GSIG DSIG X ==>
    (A,(f,Cc)) IN agsig_inj GSIG DSIG X
Proof
  rpt strip_tac >>
  `m IN (AGSIG_Alg GSIG DSIG).hom A B /\ f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
   g IN (AGSIG_Alg GSIG DSIG).hom B D /\ n IN (AGSIG_Alg GSIG DSIG).hom Cc D /\
   (AGSIG_Alg GSIG DSIG).comp A B D g m = (AGSIG_Alg GSIG DSIG).comp A Cc D n f` by
    fs[fagt_2_22_def] >>
  `!s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
         (n s, g s) (m s, f s)` by
    (qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`] mp_tac
       (CONJUNCT1 (CONJUNCT2 fagt_11_9)) >>
     impl_tac >- asm_rewrite_tac[] >> metis_tac[]) >>
  fs[agsig_inj_def] >> rpt strip_tac >>
  metis_tac[fagt_4_2_aux_pb_inj, fagt_2_27_aux_5]
QED

(* aux for 11.16: the class is closed under composition *)
Theorem fagt_11_16_aux_comp:
  !GSIG DSIG A B C f g X.
    (A,(f,B)) IN agsig_inj GSIG DSIG X /\ (B,(g,C)) IN agsig_inj GSIG DSIG X ==>
    (A,((AGSIG_Alg GSIG DSIG).comp A B C g f,C)) IN agsig_inj GSIG DSIG X
Proof
  simp[agsig_inj_def, fagt_11_2_cat_def, fagt_B_9_def] >> rpt strip_tac
  >- (`is_category (Alg (agsig_union GSIG DSIG))` by simp[fagt_A_3_c6] >>
      `A IN (Alg (agsig_union GSIG DSIG)).obj /\ B IN (Alg (agsig_union GSIG DSIG)).obj /\
       C IN (Alg (agsig_union GSIG DSIG)).obj` by fs[fagt_B_9_def, fagt_B_8_def] >>
      `f IN (Alg (agsig_union GSIG DSIG)).hom A B /\ g IN (Alg (agsig_union GSIG DSIG)).hom B C`
        by simp[fagt_B_9_def] >>
      drule_all fagt_8_14_aux_cat_comp >> simp[fagt_B_9_def]) >>
  fs[INJ_DEF, fagt_B_8_def] >> metis_tac[]
QED

(* aux for 11.16: the class is closed under decomposition *)
Theorem fagt_11_16_aux_dcmp:
  !GSIG DSIG A B C f g X.
    f IN (AGSIG_Alg GSIG DSIG).hom A B /\ g IN (AGSIG_Alg GSIG DSIG).hom B C /\
    (A,((AGSIG_Alg GSIG DSIG).comp A B C g f,C)) IN agsig_inj GSIG DSIG X ==>
    (A,(f,B)) IN agsig_inj GSIG DSIG X
Proof
  simp[agsig_inj_def, fagt_11_2_cat_def, fagt_B_9_def] >> rpt strip_tac >>
  fs[INJ_DEF, fagt_B_8_def] >> metis_tac[]
QED

(* aux for 11.16: items 1 and 3 in AGSIG-Alg *)
Theorem fagt_11_16_aux_alg13:
  !(GSIG : ('o,'s) alg_sig) DSIG X.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG ==>
    closed_under_po_pb_along_M
      (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
      (agsig_M GSIG DSIG) (agsig_inj GSIG DSIG X) /\
    mprime_comp_decomp_closed
      (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
      (agsig_inj GSIG DSIG X)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (rewrite_tac[fagt_9_19_u1_def] >> rpt gen_tac >> strip_tac >>
      fs[fagt_11_11_aux_1] >> gvs[fagt_11_11_aux_6, fagt_11_11_aux_7] >>
      metis_tac[fagt_11_16_aux_po, fagt_11_16_aux_pb]) >>
  rewrite_tac[fagt_6_29_u1_comp_def] >> rpt gen_tac >> strip_tac >>
  fs[fagt_11_11_aux_1] >> gvs[] >>
  metis_tac[fagt_11_16_aux_comp, fagt_11_16_aux_dcmp]
QED

(* aux for 11.16: item 2 in AGSIG-Alg, for injectivity on the sorts of S_G not in S_D *)
Theorem fagt_11_16_aux_algdec:
  !(GSIG : ('o,'s) alg_sig) DSIG.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG ==>
    has_M_Mprime_po_pb_decomp
      (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
      (agsig_M GSIG DSIG) (agsig_inj GSIG DSIG (GSIG.sorts DIFF DSIG.sorts))
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat)` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  `is_category (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))` by
    metis_tac[fagt_11_11_aux_3] >>
  `is_adhesive_hlr_category
     (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
     (agsig_M GSIG DSIG)` by metis_tac[fagt_11_11_aux_17] >>
  drule fagt_5_29_aux_adh_weak >> strip_tac >>
  rewrite_tac[fagt_5_27_def] >> rpt gen_tac >> strip_tac >>
  rename1 `is_pullback _ (B,E,D,Fz) (w,v) (r,s)` >>
  (* 1 *)
  `is_pushout (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
     (A,B,Cc,D) (k,l) (u,s)` by
    (qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
     qpat_x_assum `is_pushout _ _ _ _` mp_tac >>
     qpat_x_assum `w IN agsig_inj _ _ _` mp_tac >>
     qpat_x_assum `l IN agsig_M _ _` mp_tac >>
     qpat_x_assum `_ = _` mp_tac >> qpat_x_assum `_ = _` mp_tac >>
     fs[fagt_11_11_aux_1] >> rpt strip_tac >> gvs[] >>
     fs[fagt_11_11_aux_6, fagt_11_11_aux_7, agsig_inj_def] >>
     once_rewrite_tac[fagt_2_27_aux_6] >>
     irule fagt_10_15_c1_aux_alg >> asm_rewrite_tac[] >>
     qexistsl_tac [`E`,`Fz`,`f''`,`f'''''`,`f''''''`] >> asm_rewrite_tac[] >>
     fs[IN_DIFF] >> metis_tac[fagt_2_27_aux_6]) >>
  asm_rewrite_tac[] >> conj_tac
  (* 2 *)
  >- (qspecl_then [`tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat)`,
                   `A`,`B`,`Cc`,`D`,`E`,`Fz`,`k`,`l`,`u`,`s`,`r`,`w`,`v`]
        mp_tac (cj 3 fagt_2_20) >>
      asm_rewrite_tac[]) >>
  (* 3 *)
  qspecl_then [`tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat)`,
               `agsig_M GSIG DSIG`,`A`,`Cc`,`B`,`D`,`l`,`k`,`s`,`u`]
    mp_tac (cj 1 fagt_4_26) >>
  asm_rewrite_tac[] >>
  metis_tac[fagt_2_27_aux_6, fagt_2_27_aux_5]
QED

(* aux for 11.16: an injective map from its injectivity on the fibres of a typing *)
Theorem fagt_11_16_aux_fib:
  !(X : 'a set) (Y : 'a set) (f : 'a -> 'a) (ty1 : 'a -> 'c) ty2 T g.
    (!x. x IN X ==> f x IN Y /\ ty2 (f x) = ty1 x /\ ty1 x IN T) /\
    (!t. t IN T ==> INJ (g t) {x | x IN X /\ ty1 x = t} {y | y IN Y /\ ty2 y = t}) /\
    (!t x. t IN T /\ x IN X /\ ty1 x = t ==> g t x = f x) ==>
    INJ f X Y
Proof
  rpt strip_tac >> fs[INJ_DEF] >> rpt strip_tac >- metis_tac[] >>
  `ty1 x' = ty1 x` by metis_tac[] >>
  `ty1 x IN T` by metis_tac[] >>
  first_x_assum drule >> strip_tac >> metis_tac[]
QED

(* aux for 11.16: f in M'_2 of AGraphs_ATG iff F(f) is injective on the sorts of S_G not in S_D *)
Theorem fagt_11_16_aux_f2:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P Q M.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (M IN agM2 DSIG Sd zc TG <=>
     (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
       agsig_inj (agsig_G TG) (dsig_lift DSIG)
         ((agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts DIFF (dsig_lift DSIG).sorts))
Proof
rpt gen_tac >> strip_tac >>
  `fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom (fobj DSIG TG P) (fobj DSIG TG Q)` by metis_tac[fagt_11_3_c2] >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  eq_tac >> strip_tac >>
  simp_tac (srw_ss()) [agsig_inj_def, IN_DIFF] >> rpt strip_tac >>
  TRY (first_assum ACCEPT_TAC) >> TRY (metis_tac[fagt_10_15_c1_aux_inj] >> NO_TAC) >>
  (* reverse: injectivity on each fibre gives injectivity of each component *)
  qpat_x_assum `_ IN agsig_inj _ _ _` mp_tac >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >> gvs[] >>
  simp_tac (srw_ss()) [agsig_inj_def, IN_DIFF] >> strip_tac >>
  `wf_egraph TG /\ is_egmor G1 TG (FST t1) /\ is_egmor G2 TG (FST t2)` by metis_tac[fagt_11_3_c1_aux_typ] >>
  `!t. t IN TG.VG \/ t IN TG.EG \/ t IN TG.ENA \/ t IN TG.EEA ==>
       t IN (agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts /\ t NOTIN (dsig_lift DSIG).sorts` by
    (simp[agsig_G_def, dsig_lift_def] >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  simp[agM2_def] >>
  qpat_x_assum `!s. s IN (agsig_G TG).sorts /\ _ ==> _` mp_tac >>
  simp[fobj_def, falg_def, fmor_def] >> strip_tac >>
  fs[fagt_8_1_egmor_def] >>
  rpt conj_tac >> irule (INST_TYPE [``:'c`` |-> ``:'s``] fagt_11_16_aux_fib)
  >| [qexistsl_tac [`TG.VG`,`\t x. if x IN fcar TG G1 D1 (FST t1) t then fmap TG fG fD t x else ARB`,`(FST t1).fVG`,`(FST t2).fVG`],
      qexistsl_tac [`TG.EG`,`\t x. if x IN fcar TG G1 D1 (FST t1) t then fmap TG fG fD t x else ARB`,`(FST t1).fEG`,`(FST t2).fEG`],
      qexistsl_tac [`TG.ENA`,`\t x. if x IN fcar TG G1 D1 (FST t1) t then fmap TG fG fD t x else ARB`,`(FST t1).fENA`,`(FST t2).fENA`],
      qexistsl_tac [`TG.EEA`,`\t x. if x IN fcar TG G1 D1 (FST t1) t then fmap TG fG fD t x else ARB`,`(FST t1).fEEA`,`(FST t2).fEEA`]] >>
  rpt conj_tac >> TRY (metis_tac[] >> NO_TAC) >> rpt strip_tac >>
  qspecl_then [`DSIG`,`TG`,`G1`,`D1`,`FST t1`,`t`] mp_tac fagt_11_3_c1_aux_car >>
  qspecl_then [`DSIG`,`TG`,`G2`,`D2`,`FST t2`,`t`] mp_tac fagt_11_3_c1_aux_car >>
  asm_rewrite_tac[] >> rpt strip_tac >> gvs[] >>
  rpt (FIRST [
    (first_x_assum (qspec_then `t` mp_tac) >> impl_tac >- metis_tac[] >>
     qpat_x_assum `fcar TG G1 D1 (FST t1) t = _` (fn th => rewrite_tac[th]) >>
     qpat_x_assum `fcar TG G2 D2 (FST t2) t = _` (fn th => rewrite_tac[th]) >>
     simp[] >> NO_TAC),
    (simp[fmap_def] >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[])])
QED

(* aux for 11.16: f in M'_1 of AGraphs_ATG iff F(f) is injective on all sorts *)
Theorem fagt_11_16_aux_f0:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) P Q M.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (M IN agM0 DSIG Sd zc TG <=>
     (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
       agsig_inj (agsig_G TG) (dsig_lift DSIG)
         ((agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts UNION (dsig_lift DSIG).sorts))
Proof
  rpt gen_tac >> strip_tac >>
  `fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom (fobj DSIG TG P) (fobj DSIG TG Q)` by metis_tac[fagt_11_3_c2] >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  `(M IN agM2 DSIG Sd zc TG <=>
     (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
       agsig_inj (agsig_G TG) (dsig_lift DSIG)
         ((agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts DIFF (dsig_lift DSIG).sorts))` by
    (irule fagt_11_16_aux_f2 >> asm_rewrite_tac[]) >>
  drule_all fagt_11_3_c2_aux_mor >> strip_tac >> gvs[] >>
  `is_attr_graph DSIG Sd G1 D1 /\ is_attr_graph DSIG Sd G2 D2` by
    fs[fagt_8_7_def, fagt_8_6_def] >>
  `is_alg DSIG D1 /\ is_alg DSIG D2 /\ Sd SUBSET DSIG.sorts` by fs[fagt_8_4_def] >>
  `!s x. s IN DSIG.sorts ==>
      fcar TG G1 D1 (FST t1) s = D1.carrier s /\ fcar TG G2 D2 (FST t2) s = D2.carrier s /\
      fmap TG fG fD s x = fD s x` by
    (rpt gen_tac >> strip_tac >> simp[fcar_def, fmap_def] >>
     fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  simp[agM0_def, inj_amor_def] >> eq_tac >> strip_tac
  >| [
    (* forward: graph sorts from agM2, data sorts from the data morphism *)
    qpat_x_assum `_ IN agM2 _ _ _ _ <=> _` (mp_tac o iffLR) >>
    impl_tac >- (simp_tac (srw_ss()) [agM2_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
    simp_tac (srw_ss()) [agsig_inj_def, IN_DIFF, IN_UNION] >> strip_tac >>
    rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >>
    Cases_on `s IN DSIG.sorts` >>
    TRY (qpat_x_assum `!s x. s IN DSIG.sorts ==> _` (qspec_then `s` mp_tac) >>
         asm_rewrite_tac[FORALL_AND_THM] >> strip_tac >>
         simp_tac (srw_ss()) [fmor_def, fobj_def, falg_def] >> asm_rewrite_tac[] >>
         qpat_x_assum `!s. INJ (fD s) _ _` (qspec_then `s` mp_tac) >>
         simp[INJ_DEF] >> NO_TAC) >>
    TRY (qpat_x_assum `!s. s IN (agsig_G TG).sorts /\ _ ==> _` irule >>
         asm_simp_tac (srw_ss()) [dsig_lift_def] >> NO_TAC) >>
    fs[dsig_lift_def],
    (* reverse: graph parts from agM2, data nodes through the carriers *)
    `(((G1,D1),t1),(fG,fD),(G2,D2),t2) IN agM2 DSIG Sd zc TG` by
      (qpat_x_assum `_ IN agM2 _ _ _ _ <=> _` (fn th => rewrite_tac[th]) >>
       irule (REWRITE_RULE [SUBSET_DEF] fagt_11_16_aux_sub) >>
       qexists_tac `(agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts UNION (dsig_lift DSIG).sorts` >>
       rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[SUBSET_DEF]) >>
    `!s. INJ (fD s) (D1.carrier s) (D2.carrier s)` by
      (gen_tac >> Cases_on `s IN DSIG.sorts`
       >- (qpat_x_assum `_ IN agsig_inj _ _ _` mp_tac >>
           simp_tac (srw_ss()) [agsig_inj_def, IN_UNION] >> strip_tac >>
           first_x_assum (qspec_then `s` mp_tac) >>
           impl_tac >- simp[dsig_lift_def] >>
           qpat_x_assum `!s x. s IN DSIG.sorts ==> _` (qspec_then `s` mp_tac) >>
           asm_rewrite_tac[FORALL_AND_THM] >> strip_tac >>
           simp_tac (srw_ss()) [fmor_def, fobj_def, falg_def] >> asm_rewrite_tac[] >>
           simp[INJ_DEF]) >>
       `D1.carrier s = {}` by fs[fagt_B_7_def] >> simp[]) >>
    qpat_x_assum `_ IN agM2 _ _ _ _` mp_tac >>
    simp_tac (srw_ss()) [agM2_def] >> strip_tac >> asm_rewrite_tac[] >>
    `G1.VD = BIGUNION (IMAGE D1.carrier Sd) /\ G2.VD = BIGUNION (IMAGE D2.carrier Sd) /\
     !s1 s2. s1 IN Sd /\ s2 IN Sd /\ s1 <> s2 ==> DISJOINT (D2.carrier s1) (D2.carrier s2)` by
      fs[fagt_8_4_def] >>
    `!s x. x IN D1.carrier s ==> fD s x IN D2.carrier s` by fs[fagt_B_8_def] >>
    asm_rewrite_tac[] >>
    simp_tac (srw_ss()) [INJ_DEF, PULL_EXISTS] >> rpt strip_tac
    >- (qpat_x_assum `!s x. s IN Sd /\ _ ==> fG.fVD x = _` (qspecl_then [`x'`,`x`] mp_tac) >>
        asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >> metis_tac[])
    >> `fG.fVD x = fD x' x /\ fG.fVD y = fD x'' y` by metis_tac[] >>
    Cases_on `x' = x''`
    >- (gvs[] >> metis_tac[INJ_DEF]) >>
    `DISJOINT (D2.carrier x') (D2.carrier x'')` by metis_tac[] >>
    fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]]
QED

(* aux for 11.16: items 1 and 3 in AGraphs_ATG, from the corresponding class of AGSIG-Alg *)
Theorem fagt_11_16_aux_ag13:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) Mp X.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    (!P Q M. M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
       (M IN Mp <=>
        (fobj DSIG TG P, (fmor TG M, fobj DSIG TG Q)) IN
          agsig_inj (agsig_G TG) (dsig_lift DSIG) X)) ==>
    closed_under_po_pb_along_M (AGraphs_ATG DSIG Sd zc TG)
      (agraphs_atg_M DSIG Sd zc TG) Mp /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_11_aux_31 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)` by simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  `is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG)` by
    metis_tac[fagt_11_3_c0] >>
  `!P Q M. P IN (AGraphs_ATG DSIG Sd zc TG).obj /\ Q IN (AGraphs_ATG DSIG Sd zc TG).obj /\
           M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
           (ffun DSIG Sd zc TG).fmor P Q M = fmor TG M` by simp[ffun_def] >>
  `!P. P IN (AGraphs_ATG DSIG Sd zc TG).obj ==> (ffun DSIG Sd zc TG).fobj P = fobj DSIG TG P` by
    simp[ffun_def] >>
  `!P Q M. M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
           fmor TG M IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat).hom (fobj DSIG TG P) (fobj DSIG TG Q)` by
    metis_tac[fagt_11_3_c2] >>
  conj_tac
  >- (rewrite_tac[fagt_9_19_u1_def] >> rpt gen_tac >> strip_tac >> conj_tac >> strip_tac
      >- (`A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ B IN (AGraphs_ATG DSIG Sd zc TG).obj /\
           Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\ D IN (AGraphs_ATG DSIG Sd zc TG).obj` by
            fs[fagt_2_16_def] >>
          `is_pushout (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat) (fobj DSIG TG A,fobj DSIG TG B,fobj DSIG TG Cc,fobj DSIG TG D)
             (fmor TG m,fmor TG f) (fmor TG n,fmor TG g)` by
            (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,
                          `(ffun DSIG Sd zc TG).fobj`,`(ffun DSIG Sd zc TG).fmor`,
                          `A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac fagt_11_11_aux_25 >>
             asm_simp_tac bool_ss []) >>
          `(fobj DSIG TG A,(fmor TG m,fobj DSIG TG B)) IN agsig_M (agsig_G TG) (dsig_lift DSIG)` by
            metis_tac[fagt_11_11_aux_29] >>
          `(fobj DSIG TG A,(fmor TG f,fobj DSIG TG Cc)) IN agsig_inj (agsig_G TG) (dsig_lift DSIG) X` by
            metis_tac[] >>
          `(fobj DSIG TG B,(fmor TG g,fobj DSIG TG D)) IN agsig_inj (agsig_G TG) (dsig_lift DSIG) X` by
            (irule (INST_TYPE [``:'a`` |-> ``:'s``, ``:'o`` |-> ``:'o + 's agsig_op``] fagt_11_16_aux_po) >>
             metis_tac[]) >>
          metis_tac[]) >>
      `A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ B IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       Cc IN (AGraphs_ATG DSIG Sd zc TG).obj /\ D IN (AGraphs_ATG DSIG Sd zc TG).obj` by
        fs[fagt_2_22_def] >>
      `is_pullback (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat) (fobj DSIG TG A,fobj DSIG TG B,fobj DSIG TG Cc,fobj DSIG TG D)
         (fmor TG n,fmor TG g) (fmor TG m,fmor TG f)` by
        (qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`(AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)`,
                      `(ffun DSIG Sd zc TG).fobj`,`(ffun DSIG Sd zc TG).fmor`,
                      `A`,`B`,`Cc`,`D`,`n`,`g`,`m`,`f`] mp_tac fagt_11_11_aux_26 >>
         asm_simp_tac bool_ss []) >>
      `(fobj DSIG TG B,(fmor TG g,fobj DSIG TG D)) IN agsig_inj (agsig_G TG) (dsig_lift DSIG) X` by
        metis_tac[] >>
      `(fobj DSIG TG A,(fmor TG f,fobj DSIG TG Cc)) IN agsig_inj (agsig_G TG) (dsig_lift DSIG) X` by
        (irule (INST_TYPE [``:'a`` |-> ``:'s``, ``:'o`` |-> ``:'o + 's agsig_op``] fagt_11_16_aux_pb) >>
         metis_tac[]) >>
      metis_tac[]) >>
  rewrite_tac[fagt_6_29_u1_comp_def] >> rpt gen_tac >> strip_tac >>
  rename1 `g IN (AGraphs_ATG DSIG Sd zc TG).hom B C` >>
  `(AGraphs_ATG DSIG Sd zc TG).comp A B C g f IN (AGraphs_ATG DSIG Sd zc TG).hom A C` by
    metis_tac[fagt_8_14_aux_cat_comp] >>
  `fmor TG ((AGraphs_ATG DSIG Sd zc TG).comp A B C g f) =
   (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) : ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat).comp (fobj DSIG TG A) (fobj DSIG TG B) (fobj DSIG TG C) (fmor TG g) (fmor TG f)` by
    metis_tac[fagt_11_3_c2] >>
  conj_tac >> strip_tac
  >- (`(fobj DSIG TG A,(fmor TG ((AGraphs_ATG DSIG Sd zc TG).comp A B C g f),fobj DSIG TG C)) IN
        agsig_inj (agsig_G TG) (dsig_lift DSIG) X` suffices_by metis_tac[] >>
      qpat_x_assum `fmor TG _ = _` SUBST1_TAC >> irule fagt_11_16_aux_comp >> metis_tac[]) >>
  `(fobj DSIG TG A,(fmor TG f,fobj DSIG TG B)) IN agsig_inj (agsig_G TG) (dsig_lift DSIG) X`
    suffices_by metis_tac[] >>
  qspecl_then [`agsig_G TG`,`dsig_lift DSIG`,`fobj DSIG TG A`,`fobj DSIG TG B`,
               `fobj DSIG TG C`,`fmor TG f`,`fmor TG g`,`X`] mp_tac fagt_11_16_aux_dcmp >>
  impl_tac >- metis_tac[] >> simp_tac bool_ss []
QED

(* Lem 11.16 p234 l28 | deps: Ex 9.22, Constr 9.22-u2, Lem 11.8, Lem 11.9, Thm 4.26, Def 5.27, Fact 2.20, Def 11.5, Thm 11.3, Thm 11.11, Assum 9.19-u1, Assum 6.29-u1 | proof: own *)
Theorem fagt_11_16:
  (!(GSIG : ('o,'s) alg_sig) DSIG Mp.
     INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
     (Mp = agsig_inj GSIG DSIG (GSIG.sorts UNION DSIG.sorts) \/
      Mp = agsig_inj GSIG DSIG (GSIG.sorts DIFF DSIG.sorts)) ==>
     closed_under_po_pb_along_M
       (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
       (agsig_M GSIG DSIG) Mp /\
     has_M_Mprime_po_pb_decomp
       (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
       (agsig_M GSIG DSIG) Mp /\
     mprime_comp_decomp_closed
       (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat)) Mp) /\
  (!(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) Mp.
     INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
     (!s. s IN DSIG.sorts ==> zc s = s) /\
     DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
     DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
     DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
     (Mp = agM0 DSIG Sd zc TG \/ Mp = agM2 DSIG Sd zc TG) ==>
     closed_under_po_pb_along_M (AGraphs_ATG DSIG Sd zc TG)
       (agraphs_atg_M DSIG Sd zc TG) Mp /\
     has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG)
       (agraphs_atg_M DSIG Sd zc TG) Mp /\
     mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp)
Proof
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `has_M_Mprime_po_pb_decomp
         (tag_cat (AGSIG_Alg GSIG DSIG : ('s -> 'a -> 'a, ('a,'o,'s) alg) cat))
         (agsig_M GSIG DSIG) (agsig_inj GSIG DSIG (GSIG.sorts DIFF DSIG.sorts))` by
        metis_tac[fagt_11_16_aux_algdec] >>
      `agsig_inj GSIG DSIG (GSIG.sorts UNION DSIG.sorts) SUBSET
       agsig_inj GSIG DSIG (GSIG.sorts DIFF DSIG.sorts)` by
        (irule fagt_11_16_aux_sub >> simp[SUBSET_DEF]) >>
      metis_tac[fagt_11_16_aux_alg13, fagt_10_15_c1_aux_mono]) >>
  rpt gen_tac >> strip_tac >>
  `has_M_Mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG)
     (agraphs_atg_M DSIG Sd zc TG) Mp` by
    (qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_10_15_c1 >>
     asm_rewrite_tac[] >> strip_tac >> gvs[]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `Mp = _` SUBST_ALL_TAC >>
  irule fagt_11_16_aux_ag13 >> asm_rewrite_tac[] >>
  FIRST [
    qexists_tac `(agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts UNION (dsig_lift DSIG).sorts` >>
    rpt strip_tac >> irule fagt_11_16_aux_f0 >> asm_rewrite_tac[] >> metis_tac[] >> NO_TAC,
    qexists_tac `(agsig_G TG : ('o + 's agsig_op,'s) alg_sig).sorts DIFF (dsig_lift DSIG).sorts` >>
    rpt strip_tac >> irule fagt_11_16_aux_f2 >> asm_rewrite_tac[] >> metis_tac[] >> NO_TAC]
QED
