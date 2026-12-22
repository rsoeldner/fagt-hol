Theory catA_23

Ancestors agraph11_9 catA_19 catA_28c3 catA_1 catA_1b graph2_2b graph2_2 algB_9 algB_8 algB_7 algB_1 pred_set pair list

(* aux for A.23: part 4, product *)
Theorem fagt_A_23_aux_prod:
  !(C : ('o1,'m1) cat) (E : ('o2,'m2) cat)
    A B Cc D f g f' g' A' B' Cc' D' h k h' k'.
    is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    is_pullback E (A',B',Cc',D') (h,k) (h',k') ==>
    is_pullback (prod_cat C E) ((A,A'),(B,B'),(Cc,Cc'),(D,D'))
      ((f,h),(g,k)) ((f',h'),(g',k'))
Proof
  rpt strip_tac >>
  fs[fagt_A_22_def] >>
  rw[fagt_A_4_def, FORALL_PROD, EXISTS_PROD, IN_CROSS] >>
  first_x_assum (qspecl_then [`SND X`,`SND h''`,`SND k''`] mp_tac) >>
  first_x_assum (qspecl_then [`FST X`,`FST h''`,`FST k''`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  impl_tac >- simp[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM, FORALL_PROD, EXISTS_PROD, FST, SND] >>
  conj_tac
  >- (qexistsl_tac [`x`,`x'`] >> asm_simp_tac bool_ss [PAIR] >>
      Cases_on `h''` >> Cases_on `k''` >> fs[])
  >> rpt gen_tac >> strip_tac >>
  Cases_on `h''` >> Cases_on `k''` >>
  RULE_ASSUM_TAC (REWRITE_RULE [PAIR_EQ, FST, SND]) >>
  REWRITE_TAC [PAIR_EQ] >> metis_tac[]
QED

(* aux for A.23: part 4, slice; the pullback in C with the composite to X *)
Theorem fagt_A_23_aux_slice:
  !(C : ('o,'m) cat) X A B Cc D f g f' g' b c d.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    X IN C.obj /\ b IN C.hom B X /\ c IN C.hom Cc X /\ d IN C.hom D X /\
    C.comp Cc D X d f = c /\ C.comp B D X d g = b ==>
    is_pullback (slice_cat C X)
      ((A,C.comp A B X b f'),(B,b),(Cc,c),(D,d))
      (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
      (((A,C.comp A B X b f'),(f',(B,b))), ((A,C.comp A B X b f'),(g',(Cc,c))))
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  `C.comp A B X b f' IN C.hom A X` by metis_tac[] >>
  `C.comp A Cc X c g' = C.comp A B X b f'` by
    (qpat_x_assum `C.comp Cc D X d f = c` (SUBST1_TAC o SYM) >>
     qpat_x_assum `C.comp B D X d g = b` (SUBST1_TAC o SYM) >>
     metis_tac[]) >>
  REWRITE_TAC [fagt_A_22_def, fagt_A_28_c3_aux_2, fagt_A_28_c3_aux_3,
               fagt_A_28_c3_aux_4, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> ASM_REWRITE_TAC [] >>
  simp_tac bool_ss [FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (qpat_x_assum `(_,_) = (_,_)` (strip_assume_tac o REWRITE_RULE [PAIR_EQ])) >>
  rpt (first_x_assum (fn th =>
    let val (l, _) = dest_eq (concl th)
    in if is_var l andalso String.isPrefix "p_" (fst (dest_var l))
       then SUBST_ALL_TAC th else NO_TAC end)) >>
  rpt (first_x_assum (fn th =>
    let val (_, r) = dest_eq (concl th)
    in if is_var r andalso String.isPrefix "p_" (fst (dest_var r))
       then SUBST_ALL_TAC (SYM th) else NO_TAC end)) >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  first_assum (qspecl_then [`p_1`,`m`,`m'`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  `!v. v IN C.hom p_1 A ==>
       C.comp p_1 A X (C.comp A B X b f') v =
       C.comp p_1 B X b (C.comp p_1 A B f' v)` by metis_tac[] >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `((p_1,C.comp p_1 Cc X c m'),(x,(A,C.comp A B X b f')))` >>
      REWRITE_TAC [FST, SND, PAIR_EQ] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  REWRITE_TAC [PAIR_EQ] >> metis_tac[]
QED

(* aux for A.23: part 4, coslice; the map from X induced by the pullback *)
Theorem fagt_A_23_aux_coslice:
  !(C : ('o,'m) cat) X A B Cc D f g f' g' b c d.
    is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
    X IN C.obj /\ b IN C.hom X B /\ c IN C.hom X Cc /\ d IN C.hom X D /\
    C.comp X Cc D f c = d /\ C.comp X B D g b = d ==>
    ?a. a IN C.hom X A /\ C.comp X A B f' a = b /\ C.comp X A Cc g' a = c /\
        is_pullback (coslice_cat C X)
          ((A,a),(B,b),(Cc,c),(D,d))
          (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
          (((A,a),(f',(B,b))), ((A,a),(g',(Cc,c))))
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_assum `is_pullback _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_A_22_def]) >>
  first_assum (qspecl_then [`X`,`b`,`c`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  qexists_tac `x` >> ASM_REWRITE_TAC [] >>
  REWRITE_TAC [fagt_A_22_def, fagt_A_19_aux_co_obj, fagt_A_19_aux_co_hom,
               fagt_A_19_aux_co_comp, FST, SND, PAIR_EQ] >>
  simp_tac bool_ss [] >> ASM_REWRITE_TAC [] >>
  simp_tac bool_ss [FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (qpat_x_assum `(_,_) = (_,_)` (strip_assume_tac o REWRITE_RULE [PAIR_EQ])) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  first_assum (qspecl_then [`p_1`,`m`,`m'`] mp_tac) >>
  impl_tac >- ASM_REWRITE_TAC [] >>
  disch_then (strip_assume_tac o CONV_RULE (HO_REWR_CONV EXISTS_UNIQUE_THM)) >>
  rename1 `C.comp p_1 A B f' u = m` >>
  `C.comp X p_1 A u p_2 IN C.hom X A` by metis_tac[] >>
  `C.comp X A B f' (C.comp X p_1 A u p_2) = C.comp X p_1 B m p_2 /\
   C.comp X A Cc g' (C.comp X p_1 A u p_2) = C.comp X p_1 Cc m' p_2` by
    metis_tac[] >>
  `C.comp X p_1 A u p_2 = x` by metis_tac[] >>
  CONV_TAC (HO_REWR_CONV EXISTS_UNIQUE_THM) >> conj_tac
  >- (qexists_tac `((p_1,p_2),(u,(A,x)))` >>
      REWRITE_TAC [FST, SND, PAIR_EQ] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [FST, SND, PAIR_EQ]) >>
  REWRITE_TAC [PAIR_EQ] >> metis_tac[]
QED

(* aux for A.23: part 3, the operations of the componentwise pullback algebra *)
Theorem fagt_A_23_aux_alg:
  !p (SIG : ('o,'s) alg_sig) (B : ('a,'o,'s) alg) Cc D g f.
    pb_inj p /\ is_hom SIG B D g /\ is_hom SIG Cc D f ==>
    is_pullback (Alg SIG) (pba p SIG B Cc g f, B, Cc, D) (f,g)
      (pba_m p B Cc g f, pba_f p B Cc g f) /\
    (!s. (pba p SIG B Cc g f).carrier s =
         pb_set p (Cc.carrier s) (B.carrier s) (f s) (g s)) /\
    (!w s op xs ys.
       op IN SIG.ops (w,s) /\ LENGTH xs = LENGTH w /\ LENGTH ys = LENGTH w /\
       (!i. i < LENGTH w ==>
            EL i xs IN Cc.carrier (EL i w) /\ EL i ys IN B.carrier (EL i w) /\
            f (EL i w) (EL i xs) = g (EL i w) (EL i ys)) ==>
       (pba p SIG B Cc g f).opfn op (MAP p (ZIP (xs,ys))) =
       p (Cc.opfn op xs, B.opfn op ys))
Proof
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- (irule fagt_11_9_aux_pba >> simp[])
  >- simp[pba_def]
  >> rpt strip_tac >> simp[pba_def] >>
  `!i. i < LENGTH w ==>
       EL i (MAP p (ZIP (xs,ys))) IN
       pb_set p (Cc.carrier (EL i w)) (B.carrier (EL i w)) (f (EL i w)) (g (EL i w))` by
    (rpt strip_tac >> simp[EL_MAP, EL_ZIP, pb_set_def] >> metis_tac[]) >>
  IF_CASES_TAC >- (
    `MAP (\a. FST (pb_dec p a)) (MAP p (ZIP (xs,ys))) = xs /\
     MAP (\a. SND (pb_dec p a)) (MAP p (ZIP (xs,ys))) = ys` by
      simp[LIST_EQ_REWRITE, EL_MAP, EL_ZIP, pb_dec_p] >>
    simp[]) >>
  fs[] >> metis_tac[LENGTH_MAP, LENGTH_ZIP]
QED

(* Fact A.23 p337 l14 | deps: Def A.22, Fact 2.23, Fact A.19, Def 2.22, Def A.8, A.8-u1, Def A.4, Def A.5, Def A.7, Def B.7, Def B.8, Def B.9 | proof: own *)
Theorem fagt_A_23:
  (!(p : 'a # 'a -> 'a) C B D f g.
     pb_inj p /\ f IN Sets.hom C D /\ g IN Sets.hom B D ==>
     is_pullback Sets (pb_set p C B f g, B, C, D) (f,g)
       (pb_pr2 p (pb_set p C B f g), pb_pr1 p (pb_set p C B f g))) /\
  (!pv pe B C D f g.
     pb_inj pv /\ pb_inj pe /\ wf_graph B /\ wf_graph C /\ wf_graph D /\
     is_gmor C D f /\ is_gmor B D g ==>
     is_pullback Graphs (pgraph pv pe C B f g, B, C, D) (f,g)
       (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)) /\
  (!pv pe (B : ('e,'v) graph) C D (TG : ('e,'v) graph) f g tB tC tD.
     pb_inj pv /\ pb_inj pe /\ wf_graph B /\ wf_graph C /\ wf_graph D /\ wf_graph TG /\
     is_typed_gmor TG C tC D tD f /\ is_typed_gmor TG B tB D tD g ==>
     is_pullback (GraphsTG TG)
       ((pgraph pv pe C B f g, gmor_comp (pgraph pv pe C B f g) tB (pgpr2 pv pe C B f g)),
        (B,tB), (C,tC), (D,tD)) (f,g) (pgpr2 pv pe C B f g, pgpr1 pv pe C B f g)) /\
  (!p (SIG : ('o,'s) alg_sig) (B : ('a,'o,'s) alg) Cc D g f.
     pb_inj p /\ f IN (Alg SIG).hom Cc D /\ g IN (Alg SIG).hom B D ==>
     is_pullback (Alg SIG) (pba p SIG B Cc g f, B, Cc, D) (f,g)
       (pba_m p B Cc g f, pba_f p B Cc g f) /\
     (!s. (pba p SIG B Cc g f).carrier s =
          pb_set p (Cc.carrier s) (B.carrier s) (f s) (g s)) /\
     (!w s op xs ys.
        op IN SIG.ops (w,s) /\ LENGTH xs = LENGTH w /\ LENGTH ys = LENGTH w /\
        (!i. i < LENGTH w ==>
             EL i xs IN Cc.carrier (EL i w) /\ EL i ys IN B.carrier (EL i w) /\
             f (EL i w) (EL i xs) = g (EL i w) (EL i ys)) ==>
        (pba p SIG B Cc g f).opfn op (MAP p (ZIP (xs,ys))) =
        p (Cc.opfn op xs, B.opfn op ys))) /\
  (!(C : ('o1,'m1) cat) (E : ('o2,'m2) cat)
      A B Cc D f g f' g' A' B' Cc' D' h k h' k'.
      is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
      is_pullback E (A',B',Cc',D') (h,k) (h',k') ==>
      is_pullback (prod_cat C E) ((A,A'),(B,B'),(Cc,Cc'),(D,D'))
        ((f,h),(g,k)) ((f',h'),(g',k'))) /\
  (!(C : ('o,'m) cat) X A B Cc D f g f' g' b c d.
      is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
      X IN C.obj /\ b IN C.hom B X /\ c IN C.hom Cc X /\ d IN C.hom D X /\
      C.comp Cc D X d f = c /\ C.comp B D X d g = b ==>
      is_pullback (slice_cat C X)
        ((A,C.comp A B X b f'),(B,b),(Cc,c),(D,d))
        (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
        (((A,C.comp A B X b f'),(f',(B,b))), ((A,C.comp A B X b f'),(g',(Cc,c))))) /\
  (!(C : ('o,'m) cat) X A B Cc D f g f' g' b c d.
      is_category C /\ is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
      X IN C.obj /\ b IN C.hom X B /\ c IN C.hom X Cc /\ d IN C.hom X D /\
      C.comp X Cc D f c = d /\ C.comp X B D g b = d ==>
      ?a. a IN C.hom X A /\ C.comp X A B f' a = b /\ C.comp X A Cc g' a = c /\
          is_pullback (coslice_cat C X)
            ((A,a),(B,b),(Cc,c),(D,d))
            (((Cc,c),(f,(D,d))), ((B,b),(g,(D,d))))
            (((A,a),(f',(B,b))), ((A,a),(g',(Cc,c)))))
Proof
  rpt conj_tac
  >- metis_tac[fagt_2_23]
  >- (rpt strip_tac >> irule (CONJUNCT1 (CONJUNCT2 fagt_2_23)) >> simp[])
  >- (rpt strip_tac >> irule (CONJUNCT2 (CONJUNCT2 fagt_2_23)) >> simp[])
  >- (rpt gen_tac >> strip_tac >> irule fagt_A_23_aux_alg >> fs[fagt_B_9_def])
  >- ACCEPT_TAC fagt_A_23_aux_prod
  >- ACCEPT_TAC fagt_A_23_aux_slice
  >> ACCEPT_TAC fagt_A_23_aux_coslice
QED
