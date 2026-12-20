Theory agraph11_9

Ancestors catA_3 agraph11_5 algB_11_2 algB_9 algB_8 algB_7 algB_1 graph2_2b graph2_2 catA_1 pred_set list

(* aux for 11.9 *)
Definition pba_def:
  pba p (SIG : ('o,'s) alg_sig) (B : ('a,'o,'s) alg) (C : ('a,'o,'s) alg) g n =
    <| carrier := (\s. pb_set p (C.carrier s) (B.carrier s) (n s) (g s)) ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                  (!i. i < LENGTH w ==>
                       EL i args IN pb_set p (C.carrier (EL i w)) (B.carrier (EL i w))
                                             (n (EL i w)) (g (EL i w)))
         then p (C.opfn op (MAP (\a. FST (pb_dec p a)) args),
                 B.opfn op (MAP (\a. SND (pb_dec p a)) args))
         else ARB) |>
End

(* aux for 11.9 *)
Definition pba_f_def:
  pba_f p (B : ('a,'o,'s) alg) (C : ('a,'o,'s) alg) g n =
    (\s a. pb_pr1 p (pb_set p (C.carrier s) (B.carrier s) (n s) (g s)) a)
End

(* aux for 11.9 *)
Definition pba_m_def:
  pba_m p (B : ('a,'o,'s) alg) (C : ('a,'o,'s) alg) g n =
    (\s a. pb_pr2 p (pb_set p (C.carrier s) (B.carrier s) (n s) (g s)) a)
End

(* aux for 11.9 *)
Theorem fagt_11_9_aux_comp:
  (Alg SIG).comp A B Cc g f = (\s x. if x IN A.carrier s then g s (f s x) else ARB) /\
  (Alg SIG).obj = {A | is_alg SIG A} /\
  (Alg SIG).hom A B = {h | is_hom SIG A B h}
Proof
  rw[fagt_B_9_def]
QED

(* aux for 11.9: componentwise square in Sets with the unique-element property *)
Theorem fagt_11_9_aux_sets:
  !(A : 'a set) B C D f g f' g'.
    f IN Sets.hom C D /\ g IN Sets.hom B D /\
    f' IN Sets.hom A B /\ g' IN Sets.hom A C /\
    (!a. a IN A ==> g (f' a) = f (g' a)) ==>
    (is_pullback Sets (A,B,C,D) (f,g) (f',g') <=>
     !b c. b IN B /\ c IN C /\ g b = f c ==> ?!a. a IN A /\ f' a = b /\ g' a = c)
Proof
  assume_tac (CONJUNCT1 fagt_2_23) >> fs[]
QED

(* aux for 11.9: the induced map, componentwise by choice *)
Definition apb_med_def:
  apb_med (X : ('b,'o,'s) alg) (A : ('a,'o,'s) alg) (m : 's -> 'a -> 'c) f (h : 's -> 'b -> 'c) k =
    (\s y. if y IN X.carrier s
           then @a. a IN A.carrier s /\ m s a = h s y /\ f s a = k s y
           else ARB)
End

(* aux for 11.9 *)
Theorem fagt_11_9_aux_med:
  is_hom SIG X B h /\ is_hom SIG X Cc k /\ is_hom SIG A B m /\ is_hom SIG A Cc f /\
  (!s y. y IN X.carrier s ==>
         ?a. a IN A.carrier s /\ m s a = h s y /\ f s a = k s y) /\
  (!s a a'. a IN A.carrier s /\ a' IN A.carrier s /\
            m s a = m s a' /\ f s a = f s a' ==> a = a') ==>
  is_hom SIG X A (apb_med X A m f h k) /\
  (!s y. y IN X.carrier s ==>
         m s (apb_med X A m f h k s y) = h s y /\
         f s (apb_med X A m f h k s y) = k s y)
Proof
  strip_tac >>
  `!s y. y IN X.carrier s ==>
         apb_med X A m f h k s y IN A.carrier s /\
         m s (apb_med X A m f h k s y) = h s y /\
         f s (apb_med X A m f h k s y) = k s y` by
    (rpt gen_tac >> strip_tac >> simp[apb_med_def] >>
     SELECT_ELIM_TAC >> metis_tac[]) >>
  `is_alg SIG X /\ is_alg SIG A` by fs[fagt_B_8_def] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fagt_B_8_def]) >> fs[] >>
  simp[fagt_B_8_def] >> conj_tac >- simp[apb_med_def] >>
  rpt strip_tac >>
  qabbrev_tac `x = apb_med X A m f h k` >>
  `X.opfn op args IN X.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
  qabbrev_tac `xs = GENLIST (\i. x (EL i w) (EL i args)) (LENGTH w)` >>
  `LENGTH xs = LENGTH w` by simp[Abbr`xs`] >>
  `!i. i < LENGTH w ==> EL i xs IN A.carrier (EL i w)` by simp[Abbr`xs`, EL_GENLIST] >>
  `A.opfn op xs IN A.carrier s` by
    (qpat_x_assum `is_alg SIG A` mp_tac >> rw[fagt_B_7_def] >>
     first_x_assum irule >> metis_tac[]) >>
  `m s (A.opfn op xs) = B.opfn op (GENLIST (\i. h (EL i w) (EL i args)) (LENGTH w))` by
    (qpat_x_assum `!w s op args. _ ==> m s (A.opfn op args) = _`
       (qspecl_then [`w`,`s`,`op`,`xs`] mp_tac) >>
     simp[] >> disch_then SUBST1_TAC >> AP_TERM_TAC >>
     simp[Abbr`xs`, GENLIST_FUN_EQ, EL_GENLIST] >> metis_tac[]) >>
  `f s (A.opfn op xs) = Cc.opfn op (GENLIST (\i. k (EL i w) (EL i args)) (LENGTH w))` by
    (qpat_x_assum `!w s op args. _ ==> f s (A.opfn op args) = _`
       (qspecl_then [`w`,`s`,`op`,`xs`] mp_tac) >>
     simp[] >> disch_then SUBST1_TAC >> AP_TERM_TAC >>
     simp[Abbr`xs`, GENLIST_FUN_EQ, EL_GENLIST] >> metis_tac[]) >>
  first_x_assum irule >> qexists_tac `s` >> simp[] >> metis_tac[]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_hom:
  is_hom SIG A B h ==>
  (!s x. x IN A.carrier s ==> h s x IN B.carrier s) /\
  (!s x. x NOTIN A.carrier s ==> h s x = ARB)
Proof
  rw[fagt_B_8_def]
QED

(* aux for 11.9: commutation in Alg, componentwise *)
Theorem fagt_11_9_aux_comm:
  is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n ==>
  ((Alg SIG).comp A B D g m = (Alg SIG).comp A Cc D n f <=>
   !s a. a IN A.carrier s ==> g s (m s a) = n s (f s a))
Proof
  rw[fagt_B_9_def, FUN_EQ_THM] >> eq_tac >> rw[] >>
  first_x_assum (qspecl_then [`s`,`a`] mp_tac) >> simp[]
QED

(* aux for 11.9: steps 1-4, componentwise pullback gives a pullback *)
Theorem fagt_11_9_aux_suff:
  is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
  (!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)) /\
  (!s b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
           ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c) ==>
  is_pullback (Alg SIG) (A,B,Cc,D) (n,g) (m,f)
Proof
  strip_tac >>
  `is_alg SIG A /\ is_alg SIG B /\ is_alg SIG Cc /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  simp[fagt_2_22_def] >>
  `(Alg SIG).comp A B D g m = (Alg SIG).comp A Cc D n f` by
    metis_tac[fagt_11_9_aux_comm] >>
  simp[fagt_B_9_def] >> rpt strip_tac >>
  `!s y. y IN X.carrier s ==> g s (h s y) = n s (k s y)` by
    (rpt strip_tac >> fs[FUN_EQ_THM] >>
     first_x_assum (qspecl_then [`s`,`y`] mp_tac) >> simp[]) >>
  `!s y. y IN X.carrier s ==> h s y IN B.carrier s /\ k s y IN Cc.carrier s` by
    fs[fagt_B_8_def] >>
  `!s y. y IN X.carrier s ==> ?a. a IN A.carrier s /\ m s a = h s y /\ f s a = k s y` by
    metis_tac[EXISTS_UNIQUE_THM] >>
  `!s a a'. a IN A.carrier s /\ a' IN A.carrier s /\ m s a = m s a' /\ f s a = f s a' ==> a = a'` by
    (rpt strip_tac >>
     `m s a IN B.carrier s /\ f s a IN Cc.carrier s` by fs[fagt_B_8_def] >>
     metis_tac[EXISTS_UNIQUE_THM]) >>
  `!s y. y NOTIN X.carrier s ==> h s y = ARB /\ k s y = ARB` by
    (qpat_x_assum `is_hom SIG X B h` mp_tac >> qpat_x_assum `is_hom SIG X Cc k` mp_tac >>
     rpt (pop_assum kall_tac) >> rw[fagt_B_8_def]) >>
  rw[EXISTS_UNIQUE_THM]
  >- (qexists_tac `apb_med X A m f h k` >> drule_all fagt_11_9_aux_med >> strip_tac >>
      asm_rewrite_tac[] >> conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
      CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >> COND_CASES_TAC >> metis_tac[])
  >> CONV_TAC FUN_EQ_CONV >> qx_gen_tac `s` >> CONV_TAC FUN_EQ_CONV >> qx_gen_tac `y` >>
  imp_res_tac fagt_11_9_aux_hom >>
  Cases_on `y IN X.carrier s` >> simp[] >>
  first_x_assum irule >> qexists_tac `s` >> simp[] >>
  rpt (qpat_x_assum `(\s x. _) = _`
         (fn th => assume_tac (BETA_RULE (AP_THM (AP_THM th ``s:'b``) ``y:'c``)))) >>
  rfs[]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_dec:
  pb_inj p /\ x IN pb_set p Cs Bs f g ==>
  FST (pb_dec p x) IN Cs /\ SND (pb_dec p x) IN Bs /\
  f (FST (pb_dec p x)) = g (SND (pb_dec p x)) /\
  pb_pr1 p (pb_set p Cs Bs f g) x = FST (pb_dec p x) /\
  pb_pr2 p (pb_set p Cs Bs f g) x = SND (pb_dec p x)
Proof
  strip_tac >> simp[pb_pr1_def, pb_pr2_def] >>
  qpat_x_assum `x IN _` mp_tac >> simp[pb_set_def] >> strip_tac >>
  simp[pb_dec_p]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_map:
  !f l. MAP f l = GENLIST (\i. f (EL i l)) (LENGTH l)
Proof
  rw[LIST_EQ_REWRITE, EL_MAP, EL_GENLIST]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_alg_op:
  is_alg SIG A /\ op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
  A.opfn op args IN A.carrier s
Proof
  strip_tac >>
  qpat_x_assum `is_alg _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >> simp[]
QED

(* aux for 11.9: step 5, the operations of the constructed algebra *)
Theorem fagt_11_9_aux_op:
  pb_inj p /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
  op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==> EL i args IN (pba p SIG B Cc g n).carrier (EL i w)) ==>
  (pba p SIG B Cc g n).opfn op args =
    p (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args),
       B.opfn op (MAP (\a. SND (pb_dec p a)) args)) /\
  Cc.opfn op (MAP (\a. FST (pb_dec p a)) args) IN Cc.carrier s /\
  B.opfn op (MAP (\a. SND (pb_dec p a)) args) IN B.carrier s /\
  n s (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args)) =
  g s (B.opfn op (MAP (\a. SND (pb_dec p a)) args)) /\
  (pba p SIG B Cc g n).opfn op args IN (pba p SIG B Cc g n).carrier s
Proof
  strip_tac >>
  `!i. i < LENGTH w ==>
       FST (pb_dec p (EL i args)) IN Cc.carrier (EL i w) /\
       SND (pb_dec p (EL i args)) IN B.carrier (EL i w) /\
       n (EL i w) (FST (pb_dec p (EL i args))) = g (EL i w) (SND (pb_dec p (EL i args)))` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule >> simp[pba_def] >>
     strip_tac >> drule_all fagt_11_9_aux_dec >> simp[]) >>
  `(pba p SIG B Cc g n).opfn op args =
    p (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args),
       B.opfn op (MAP (\a. SND (pb_dec p a)) args))` by
    (simp[pba_def] >> rw[] >> fs[pba_def] >> metis_tac[]) >>
  `is_alg SIG B /\ is_alg SIG Cc /\ is_alg SIG D` by fs[fagt_B_8_def] >>
  `Cc.opfn op (MAP (\a. FST (pb_dec p a)) args) IN Cc.carrier s` by
    (irule fagt_11_9_aux_alg_op >> qexistsl_tac [`SIG`,`w`] >> simp[EL_MAP]) >>
  `B.opfn op (MAP (\a. SND (pb_dec p a)) args) IN B.carrier s` by
    (irule fagt_11_9_aux_alg_op >> qexistsl_tac [`SIG`,`w`] >> simp[EL_MAP]) >>
  `n s (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args)) =
   g s (B.opfn op (MAP (\a. SND (pb_dec p a)) args))` by
    (qpat_x_assum `is_hom SIG Cc D n` mp_tac >> qpat_x_assum `is_hom SIG B D g` mp_tac >>
     simp[fagt_B_8_def] >> rpt strip_tac >>
     qpat_x_assum `!w s op args. _ ==> n s (Cc.opfn op args) = _`
       (qspecl_then [`w`,`s`,`op`,`MAP (\a. FST (pb_dec p a)) args`] mp_tac) >>
     qpat_x_assum `!w s op args. _ ==> g s (B.opfn op args) = _`
       (qspecl_then [`w`,`s`,`op`,`MAP (\a. SND (pb_dec p a)) args`] mp_tac) >>
     simp[EL_MAP] >> rpt strip_tac >> AP_TERM_TAC >> simp[GENLIST_FUN_EQ, EL_MAP]) >>
  simp[] >> simp[pba_def, pb_set_def] >> metis_tac[]
QED

(* aux for 11.9: step 5, the constructed object is an algebra *)
Theorem fagt_11_9_aux_alg:
  pb_inj p /\ is_hom SIG B D g /\ is_hom SIG Cc D n ==>
  is_alg SIG (pba p SIG B Cc g n)
Proof
  strip_tac >>
  `is_alg SIG B /\ is_alg SIG Cc` by fs[fagt_B_8_def] >>
  simp[fagt_B_7_def] >> rpt conj_tac
  >- (rpt strip_tac >> simp[pba_def, pb_set_def, EXTENSION] >>
      `B.carrier s = {}` by fs[fagt_B_7_def] >> simp[])
  >- (rpt strip_tac >> drule_all fagt_11_9_aux_op >> simp[])
  >> rpt strip_tac >> simp[pba_def] >> rw[] >> fs[pba_def] >> metis_tac[]
QED

(* aux for 11.9: step 6, the projections are homomorphisms *)
Theorem fagt_11_9_aux_proj:
  pb_inj p /\ is_hom SIG B D g /\ is_hom SIG Cc D n ==>
  is_hom SIG (pba p SIG B Cc g n) Cc (pba_f p B Cc g n) /\
  is_hom SIG (pba p SIG B Cc g n) B (pba_m p B Cc g n)
Proof
  strip_tac >>
  `is_alg SIG (pba p SIG B Cc g n)` by metis_tac[fagt_11_9_aux_alg] >>
  `is_alg SIG B /\ is_alg SIG Cc` by fs[fagt_B_8_def] >>
  simp[fagt_B_8_def, pba_f_def, pba_m_def] >>
  `!s x. x IN (pba p SIG B Cc g n).carrier s ==>
         x IN pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)` by simp[pba_def] >>
  rpt conj_tac >> rpt strip_tac
  >- (fs[pba_def] >> metis_tac[pb_pr_in])
  >- (fs[pba_def] >> simp[pb_pr1_def])
  >- (drule_all fagt_11_9_aux_op >> strip_tac >> simp[] >>
      `p (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args),
          B.opfn op (MAP (\a. SND (pb_dec p a)) args)) IN
       pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)` by metis_tac[] >>
      simp[pb_pr1_def, pb_dec_p] >>
      AP_TERM_TAC >> simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
      `EL x args IN pb_set p (Cc.carrier (EL x w)) (B.carrier (EL x w)) (n (EL x w)) (g (EL x w))` by
        fs[pba_def] >>
      simp[pb_pr1_def])
  >- (fs[pba_def] >> metis_tac[pb_pr_in])
  >- (fs[pba_def] >> simp[pb_pr2_def])
  >> drule_all fagt_11_9_aux_op >> strip_tac >> simp[] >>
  `p (Cc.opfn op (MAP (\a. FST (pb_dec p a)) args),
      B.opfn op (MAP (\a. SND (pb_dec p a)) args)) IN
   pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)` by metis_tac[] >>
  simp[pb_pr2_def, pb_dec_p] >>
  AP_TERM_TAC >> simp[LIST_EQ_REWRITE, EL_MAP] >> rpt strip_tac >>
  `EL x args IN pb_set p (Cc.carrier (EL x w)) (B.carrier (EL x w)) (n (EL x w)) (g (EL x w))` by
    fs[pba_def] >>
  simp[pb_pr2_def]
QED

(* aux for 11.9: steps 5-6, the construction is a pullback *)
Theorem fagt_11_9_aux_pba:
  pb_inj p /\ is_hom SIG B D g /\ is_hom SIG Cc D n ==>
  is_pullback (Alg SIG) (pba p SIG B Cc g n, B, Cc, D) (n,g)
    (pba_m p B Cc g n, pba_f p B Cc g n)
Proof
  strip_tac >>
  `is_hom SIG (pba p SIG B Cc g n) Cc (pba_f p B Cc g n) /\
   is_hom SIG (pba p SIG B Cc g n) B (pba_m p B Cc g n)` by
    metis_tac[fagt_11_9_aux_proj] >>
  `!s a. a IN (pba p SIG B Cc g n).carrier s ==>
         g s (pba_m p B Cc g n s a) = n s (pba_f p B Cc g n s a)` by
    (rpt strip_tac >> fs[pba_def, pba_m_def, pba_f_def] >>
     drule_all pb_pr_eq >> simp[]) >>
  `!s b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
           ?!a. a IN (pba p SIG B Cc g n).carrier s /\
                pba_m p B Cc g n s a = b /\ pba_f p B Cc g n s a = c` by
    (rpt strip_tac >> simp[EXISTS_UNIQUE_THM, pba_def, pba_m_def, pba_f_def] >>
     `n s c = g s b` by simp[] >>
     conj_tac >- (qexists_tac `p (c,b)` >>
                  `p (c,b) IN pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)` by
                    (simp[pb_set_def] >> metis_tac[]) >>
                  simp[pb_pr1_def, pb_pr2_def, pb_dec_p]) >>
     rpt strip_tac >> imp_res_tac pb_pr_inv >> metis_tac[]) >>
  irule fagt_11_9_aux_suff >> simp[]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_compeq:
  (Alg SIG).comp X Y Z g f = h ==>
  !s x. x IN X.carrier s ==> g s (f s x) = h s x
Proof
  rw[fagt_B_9_def] >> simp[]
QED

(* aux for 11.9: step 7, a pullback in Alg is a componentwise pullback *)
Theorem fagt_11_9_aux_nec:
  pb_inj (p : 'a # 'a -> 'a) /\
  is_pullback (Alg SIG) ((A : ('a,'o,'s) alg),B,Cc,D) (n,g) (m,f) ==>
  !s b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
          ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c
Proof
  strip_tac >>
  `is_hom SIG B D g /\ is_hom SIG Cc D n /\ is_hom SIG A B m /\ is_hom SIG A Cc f` by
    fs[fagt_2_22_def, fagt_B_9_def] >>
  qabbrev_tac `P = pba p SIG B Cc g n` >>
  `is_pullback (Alg SIG) (P,B,Cc,D) (n,g) (pba_m p B Cc g n, pba_f p B Cc g n)` by
    (simp[Abbr`P`] >> irule fagt_11_9_aux_pba >> simp[]) >>
  `?d. iso (Alg SIG) A P d /\
       (Alg SIG).comp A P B (pba_m p B Cc g n) d = m /\
       (Alg SIG).comp A P Cc (pba_f p B Cc g n) d = f` by
    (irule (CONJUNCT1 fagt_2_27) >> simp[fagt_A_3_c6] >> metis_tac[]) >>
  `?j. j IN (Alg SIG).hom P A /\ (Alg SIG).comp P A P d j = (Alg SIG).id P /\
       (Alg SIG).comp A P A j d = (Alg SIG).id A /\ d IN (Alg SIG).hom A P` by
    (fs[fagt_A_9_def] >> metis_tac[]) >>
  `is_hom SIG A P d /\ is_hom SIG P A j` by fs[fagt_B_9_def] >>
  `!s x. x IN A.carrier s ==> d s x IN P.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN P.carrier s ==> j s x IN A.carrier s` by fs[fagt_B_8_def] >>
  `!s x. x IN A.carrier s ==> j s (d s x) = x` by
    (rpt strip_tac >> drule fagt_11_9_aux_compeq >> disch_then drule >>
     simp[fagt_B_9_def]) >>
  `!s x. x IN A.carrier s ==> pba_m p B Cc g n s (d s x) = m s x /\
                              pba_f p B Cc g n s (d s x) = f s x` by
    metis_tac[fagt_11_9_aux_compeq] >>
  `!s y. y IN P.carrier s ==> d s (j s y) = y` by
    (rpt strip_tac >>
     qpat_x_assum `(Alg SIG).comp P A P d j = _` assume_tac >>
     drule fagt_11_9_aux_compeq >> disch_then drule >> simp[fagt_B_9_def]) >>
  rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
  >- (`p (c,b) IN P.carrier s /\ pba_m p B Cc g n s (p (c,b)) = b /\
       pba_f p B Cc g n s (p (c,b)) = c` by
        (simp[Abbr`P`, pba_def, pba_m_def, pba_f_def] >> metis_tac[pb_pr_p]) >>
      qexists_tac `j s (p (c,b))` >> metis_tac[])
  >> rpt strip_tac >>
  `d s a = d s a'` suffices_by metis_tac[] >>
  `d s a IN (pba p SIG B Cc g n).carrier s /\ d s a' IN (pba p SIG B Cc g n).carrier s` by
    metis_tac[] >>
  `pba_m p B Cc g n s (d s a) = pba_m p B Cc g n s (d s a') /\
   pba_f p B Cc g n s (d s a) = pba_f p B Cc g n s (d s a')` by metis_tac[] >>
  qpat_x_assum `d s a IN _` (assume_tac o SIMP_RULE std_ss [pba_def]) >>
  qpat_x_assum `d s a' IN _` (assume_tac o SIMP_RULE std_ss [pba_def]) >>
  RULE_ASSUM_TAC (SIMP_RULE std_ss [pba_m_def, pba_f_def]) >>
  `d s a = p (pb_pr1 p (pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)) (d s a),
              pb_pr2 p (pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)) (d s a))` by
    (irule pb_pr_inv >> simp[] >> fs[pba_def]) >>
  `d s a' = p (pb_pr1 p (pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)) (d s a'),
               pb_pr2 p (pb_set p (Cc.carrier s) (B.carrier s) (n s) (g s)) (d s a'))` by
    (irule pb_pr_inv >> simp[] >> fs[pba_def]) >>
  metis_tac[]
QED

(* aux for 11.9 *)
Theorem fagt_11_9_aux_hom_sets:
  is_hom SIG A B h ==> !s. h s IN Sets.hom (A.carrier s) (B.carrier s)
Proof
  rw[fagt_B_8_def, Sets_def]
QED

(* aux for 11.9: componentwise pullback in Sets, as unique elements *)
Theorem fagt_11_9_aux_cw:
  is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
  (!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)) ==>
  ((!s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                         (n s, g s) (m s, f s)) <=>
   (!s b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
            ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c))
Proof
  strip_tac >>
  `!s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                        (n s, g s) (m s, f s) <=>
       !b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
             ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c` by
    (gen_tac >> irule fagt_11_9_aux_sets >> metis_tac[fagt_11_9_aux_hom_sets]) >>
  metis_tac[]
QED

(* aux for 11.9: step 8, pullbacks in Sets preserve injective and bijective maps *)
Theorem fagt_11_9_aux_inj:
  !A B C D m f g n.
  (!a. a IN A ==> m a IN B /\ f a IN C) /\ (!c. c IN C ==> n c IN D) /\
  (!b. b IN B ==> g b IN D) /\ (!a. a IN A ==> g (m a) = n (f a)) /\
  (!b c. b IN B /\ c IN C /\ g b = n c ==> ?!a. a IN A /\ m a = b /\ f a = c) ==>
  (INJ n C D ==> INJ m A B) /\ (BIJ n C D ==> BIJ m A B)
Proof
  rpt gen_tac >> strip_tac >>
  `INJ n C D ==> INJ m A B` by
    (rw[INJ_DEF] >>
     `n (f x) = n (f y)` by metis_tac[] >>
     `f x = f y` by metis_tac[] >>
     `m x IN B /\ f x IN C /\ g (m x) = n (f x)` by metis_tac[] >>
     metis_tac[EXISTS_UNIQUE_THM]) >>
  rw[BIJ_DEF] >> fs[BIJ_DEF] >>
  simp[SURJ_DEF] >> TRY (conj_tac >- fs[INJ_DEF]) >>
  rpt strip_tac >>
  `g x IN D` by metis_tac[] >>
  `?c. c IN C /\ n c = g x` by (qpat_x_assum `SURJ n C D` mp_tac >>
                               simp[SURJ_DEF] >> metis_tac[]) >>
  `?!a. a IN A /\ m a = x /\ f a = c` by metis_tac[] >>
  fs[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* Lem 11.9 p228 l16 | deps: Fact 2.23, Fact 2.27, Def 11.5, Def 11.2, Def A.22 | proof: book *)
Theorem fagt_11_9:
  (INFINITE univ(:'a) ==>
   !GSIG DSIG (B : ('a,'o,'s) alg) Cc D g n.
     g IN (AGSIG_Alg GSIG DSIG).hom B D /\ n IN (AGSIG_Alg GSIG DSIG).hom Cc D ==>
     ?A m f. is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f)) /\
  (!GSIG DSIG (A : ('a,'o,'s) alg) B Cc D m f g n.
     m IN (AGSIG_Alg GSIG DSIG).hom A B /\ f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
     g IN (AGSIG_Alg GSIG DSIG).hom B D /\ n IN (AGSIG_Alg GSIG DSIG).hom Cc D /\
     (AGSIG_Alg GSIG DSIG).comp A B D g m = (AGSIG_Alg GSIG DSIG).comp A Cc D n f ==>
     ((!s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                            (n s, g s) (m s, f s)) ==>
      is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f)) /\
     (INFINITE univ(:'a) /\ is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f) ==>
      !s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                           (n s, g s) (m s, f s))) /\
  (INFINITE univ(:'a) ==>
   !GSIG DSIG (A : ('a,'o,'s) alg) B Cc D m f g n.
     is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f) /\
     (!s. s IN GSIG.sorts ==> INJ (n s) (Cc.carrier s) (D.carrier s)) /\
     (!s. s IN DSIG.sorts ==> BIJ (n s) (Cc.carrier s) (D.carrier s)) ==>
     m IN agsig_M GSIG DSIG /\
     (!s. s IN GSIG.sorts ==> INJ (m s) (A.carrier s) (B.carrier s)) /\
     (!s. s IN DSIG.sorts ==> BIJ (m s) (A.carrier s) (B.carrier s)))
Proof
  `!(SIG : ('o,'s) alg_sig) (A : ('a,'o,'s) alg) B Cc D m f g n.
     is_hom SIG A B m /\ is_hom SIG A Cc f /\ is_hom SIG B D g /\ is_hom SIG Cc D n /\
     (Alg SIG).comp A B D g m = (Alg SIG).comp A Cc D n f ==>
     !s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)` by
    metis_tac[fagt_11_9_aux_comm] >>
  rpt conj_tac
  (* 5, 6 *)
  >- (rpt strip_tac >>
      `?p : 'a # 'a -> 'a. pb_inj p` by metis_tac[pb_exists_p] >>
      fs[fagt_11_2_cat_def] >>
      `is_hom (agsig_union GSIG DSIG) B D g /\ is_hom (agsig_union GSIG DSIG) Cc D n` by
        fs[fagt_B_9_def] >>
      qexistsl_tac [`pba p (agsig_union GSIG DSIG) B Cc g n`,
                    `pba_m p B Cc g n`, `pba_f p B Cc g n`] >>
      irule fagt_11_9_aux_pba >> simp[])
  (* 1-4, 7 *)
  >- (rpt gen_tac >> simp[fagt_11_2_cat_def] >> strip_tac >>
      `is_hom (agsig_union GSIG DSIG) A B m /\ is_hom (agsig_union GSIG DSIG) A Cc f /\
       is_hom (agsig_union GSIG DSIG) B D g /\ is_hom (agsig_union GSIG DSIG) Cc D n` by
        fs[fagt_B_9_def] >>
      `!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)` by metis_tac[] >>
      drule_all fagt_11_9_aux_cw >> strip_tac >> conj_tac
      >- (strip_tac >> irule fagt_11_9_aux_suff >> metis_tac[])
      >> strip_tac >>
      `?p : 'a # 'a -> 'a. pb_inj p` by metis_tac[pb_exists_p] >>
      metis_tac[fagt_11_9_aux_nec])
  (* 8 *)
  >> strip_tac >> rpt gen_tac >> strip_tac >> fs[fagt_11_2_cat_def] >>
  `?p : 'a # 'a -> 'a. pb_inj p` by metis_tac[pb_exists_p] >>
  `is_hom (agsig_union GSIG DSIG) A B m /\ is_hom (agsig_union GSIG DSIG) A Cc f /\
   is_hom (agsig_union GSIG DSIG) B D g /\ is_hom (agsig_union GSIG DSIG) Cc D n /\
   (Alg (agsig_union GSIG DSIG)).comp A B D g m =
   (Alg (agsig_union GSIG DSIG)).comp A Cc D n f` by
    fs[fagt_2_22_def, fagt_B_9_def] >>
  `!s a. a IN A.carrier s ==> g s (m s a) = n s (f s a)` by metis_tac[] >>
  `!s b c. b IN B.carrier s /\ c IN Cc.carrier s /\ g s b = n s c ==>
           ?!a. a IN A.carrier s /\ m s a = b /\ f s a = c` by
    (mp_tac (Q.INST [`SIG` |-> `agsig_union GSIG DSIG`] (SPEC_ALL fagt_11_9_aux_nec)) >>
     simp[]) >>
  `!s. (INJ (n s) (Cc.carrier s) (D.carrier s) ==> INJ (m s) (A.carrier s) (B.carrier s)) /\
       (BIJ (n s) (Cc.carrier s) (D.carrier s) ==> BIJ (m s) (A.carrier s) (B.carrier s))` by
    (gen_tac >>
     qspecl_then [`A.carrier s`,`B.carrier s`,`Cc.carrier s`,`D.carrier s`,
                  `m s`,`f s`,`g s`,`n s`] mp_tac fagt_11_9_aux_inj >>
     impl_tac >- (fs[fagt_B_8_def] >> metis_tac[]) >> simp[]) >>
  `!s. s IN GSIG.sorts ==> INJ (m s) (A.carrier s) (B.carrier s)` by metis_tac[] >>
  `!s. s IN DSIG.sorts ==> BIJ (m s) (A.carrier s) (B.carrier s)` by metis_tac[] >>
  rw[fagt_11_5_def] >> qexistsl_tac [`A`,`B`] >>
  simp[fagt_11_2_cat_def, fagt_B_9_def]
QED
