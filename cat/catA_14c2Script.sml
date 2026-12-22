Theory catA_14c2

Ancestors algB_9 algB_8 algB_7 algB_1 catA_1 graph2_2b pred_set list

(* aux for A.14-c2: first injection of B into the glued double of B *)
Definition cinl_def:
  cinl (p : 'a # 'a -> 'a) (t0 : 'a) (B : ('a,'o,'s) alg) =
    \s b. if b IN B.carrier s then p (b,t0) else ARB
End

(* aux for A.14-c2: second injection, glued to the first on the image of h *)
Definition cinr_def:
  cinr (p : 'a # 'a -> 'a) (t0 : 'a) (t2 : 'a) (A : ('a,'o,'s) alg)
       (B : ('a,'o,'s) alg) (h : 's -> 'a -> 'a) =
    \s b. if b IN B.carrier s then
            p (b, if b IN IMAGE (h s) (A.carrier s) then t0 else t2)
          else ARB
End

(* aux for A.14-c2 *)
Definition ccar_def:
  ccar p t0 t2 (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) h s =
    IMAGE (cinl p t0 B s) (B.carrier s) UNION
    IMAGE (cinr p t0 t2 A B h s) (B.carrier s)
End

(* aux for A.14-c2 *)
Definition copfn_def:
  copfn p t0 t2 SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) h op args =
    if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
             !i. i < LENGTH w ==> EL i args IN ccar p t0 t2 A B h (EL i w)
    then
      (if EXISTS (\c. SND (pb_dec p c) = t2) args
       then cinr p t0 t2 A B h (@s. ?w. op IN SIG.ops (w,s))
              (B.opfn op (MAP (\c. FST (pb_dec p c)) args))
       else p (B.opfn op (MAP (\c. FST (pb_dec p c)) args), t0))
    else ARB
End

(* aux for A.14-c2 *)
Definition calg_def:
  calg p t0 t2 SIG (A : ('a,'o,'s) alg) (B : ('a,'o,'s) alg) h =
    <| carrier := ccar p t0 t2 A B h ;
       opfn := copfn p t0 t2 SIG A B h |>
End

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_prof:
  !SIG op w s w' s'.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ op IN SIG.ops (w',s') ==>
    w = w' /\ s = s'
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `(w,s) <> (w',s')` by (CCONTR_TAC >> fs[]) >>
  fs[fagt_B_1_def] >>
  last_x_assum (qspecl_then [`w`,`s`,`w'`,`s'`] mp_tac) >>
  simp[] >> rw[DISJOINT_ALT] >> metis_tac[]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_sel:
  !SIG op w s.
    wf_sig SIG /\ op IN SIG.ops (w,s) ==> (@s'. ?w'. op IN SIG.ops (w',s')) = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  metis_tac[fagt_A_14_c2_aux_prof]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_dec:
  !p t0 t2 (A : ('a,'o,'s) alg) B h s c.
    pb_inj p /\ t0 <> t2 /\ c IN ccar p t0 t2 A B h s ==>
    FST (pb_dec p c) IN B.carrier s /\
    (SND (pb_dec p c) = t2 ==> FST (pb_dec p c) NOTIN IMAGE (h s) (A.carrier s)) /\
    (SND (pb_dec p c) <> t2 ==> FST (pb_dec p c) IN IMAGE (h s) (A.carrier s) \/
                                c = cinl p t0 B s (FST (pb_dec p c)))
Proof
  rpt gen_tac >> strip_tac >> fs[ccar_def] >>
  fs[cinl_def, cinr_def, pb_dec_p] >> rw[] >> fs[pb_dec_p]
QED

(* aux for A.14-c2: the image of a homomorphism is closed under operations *)
Theorem fagt_A_14_c2_aux_sub:
  !SIG (A : ('a,'o,'s) alg) B h op w s args.
    is_hom SIG A B h /\ op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN IMAGE (h (EL i w)) (A.carrier (EL i w))) ==>
    B.opfn op args IN IMAGE (h s) (A.carrier s)
Proof
  rpt strip_tac >>
  `?f. !i. i < LENGTH w ==>
         EL i args = h (EL i w) (f i) /\ f i IN A.carrier (EL i w)` by
    (qexists_tac `\i. @a. EL i args = h (EL i w) a /\ a IN A.carrier (EL i w)` >>
     rpt strip_tac >> simp[] >> SELECT_ELIM_TAC >> fs[IN_IMAGE] >> metis_tac[]) >>
  qabbrev_tac `as = GENLIST f (LENGTH w)` >>
  `LENGTH as = LENGTH w` by simp[Abbr `as`] >>
  `!i. i < LENGTH w ==> EL i as IN A.carrier (EL i w)` by simp[Abbr `as`] >>
  qpat_x_assum `is_hom _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  qpat_x_assum `is_alg SIG A`
    (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  `A.opfn op as IN A.carrier s` by metis_tac[] >>
  `h s (A.opfn op as) =
     B.opfn op (GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w))` by
    metis_tac[] >>
  `GENLIST (\i. h (EL i w) (EL i as)) (LENGTH w) = args` by
    (irule LIST_EQ >> simp[Abbr `as`]) >>
  simp[IN_IMAGE] >> metis_tac[]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_alg:
  !p t0 t2 SIG (A : ('a,'o,'s) alg) B h.
    pb_inj p /\ t0 <> t2 /\ wf_sig SIG /\ is_hom SIG A B h ==>
    is_alg SIG (calg p t0 t2 SIG A B h)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG B` by fs[fagt_B_8_def] >>
  simp[fagt_B_7_def, calg_def] >> rpt conj_tac
  >- (rpt strip_tac >> fs[fagt_B_7_def] >> simp[ccar_def])
  >- (rpt strip_tac >> simp[copfn_def] >>
      reverse IF_CASES_TAC >- metis_tac[] >>
      qabbrev_tac `bs = MAP (\c. FST (pb_dec p c)) args` >>
      `LENGTH bs = LENGTH w` by simp[Abbr `bs`] >>
      `!i. i < LENGTH w ==> EL i bs IN B.carrier (EL i w)` by
        (rpt strip_tac >> simp[Abbr `bs`, EL_MAP] >>
         metis_tac[fagt_A_14_c2_aux_dec]) >>
      `B.opfn op bs IN B.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      `(@s'. ?w'. op IN SIG.ops (w',s')) = s` by
        metis_tac[fagt_A_14_c2_aux_sel] >>
      rw[ccar_def]
      >- (disj2_tac >> simp[IN_IMAGE] >> metis_tac[])
      >> disj1_tac >> simp[IN_IMAGE, cinl_def] >> metis_tac[])
  >> rpt strip_tac >> simp[copfn_def] >> IF_CASES_TAC >> metis_tac[]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_inl:
  !p t0 t2 SIG (A : ('a,'o,'s) alg) B h.
    pb_inj p /\ t0 <> t2 /\ wf_sig SIG /\ is_hom SIG A B h ==>
    is_hom SIG B (calg p t0 t2 SIG A B h) (cinl p t0 B)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG B` by fs[fagt_B_8_def] >>
  `is_alg SIG (calg p t0 t2 SIG A B h)` by metis_tac[fagt_A_14_c2_aux_alg] >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (rpt strip_tac >> simp[calg_def, ccar_def] >> metis_tac[IN_IMAGE])
  >- simp[cinl_def]
  >> rpt strip_tac >>
  `GENLIST (\i. cinl p t0 B (EL i w) (EL i args)) (LENGTH w) =
   MAP (\b. p (b,t0)) args` by
    (irule LIST_EQ >> simp[EL_MAP, cinl_def]) >>
  `!i. i < LENGTH w ==>
       EL i (MAP (\b. p (b,t0)) args) IN ccar p t0 t2 A B h (EL i w)` by
    (rw[EL_MAP, ccar_def] >> disj1_tac >> simp[IN_IMAGE, cinl_def] >>
     qexists_tac `EL i args` >> simp[]) >>
  `B.opfn op args IN B.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
  simp[calg_def, copfn_def] >>
  reverse IF_CASES_TAC >- metis_tac[LENGTH_MAP] >>
  simp[EXISTS_MAP, pb_dec_p, MAP_MAP_o, combinTheory.o_DEF, cinl_def] >>
  `MAP (\x. x) args = args` by simp[MAP_ID] >>
  simp[]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_inr:
  !p t0 t2 SIG (A : ('a,'o,'s) alg) B h.
    pb_inj p /\ t0 <> t2 /\ wf_sig SIG /\ is_hom SIG A B h ==>
    is_hom SIG B (calg p t0 t2 SIG A B h) (cinr p t0 t2 A B h)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG B` by fs[fagt_B_8_def] >>
  `is_alg SIG (calg p t0 t2 SIG A B h)` by metis_tac[fagt_A_14_c2_aux_alg] >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (rpt strip_tac >> simp[calg_def, ccar_def] >> metis_tac[IN_IMAGE])
  >- simp[cinr_def]
  >> rpt strip_tac >>
  qabbrev_tac `G = GENLIST (\i. cinr p t0 t2 A B h (EL i w) (EL i args)) (LENGTH w)` >>
  `LENGTH G = LENGTH w` by simp[Abbr `G`] >>
  `MAP (\c. FST (pb_dec p c)) G = args` by
    (irule LIST_EQ >> rw[Abbr `G`, EL_MAP, cinr_def, pb_dec_p]) >>
  `!i. i < LENGTH w ==> EL i G IN ccar p t0 t2 A B h (EL i w)` by
    (rw[Abbr `G`, ccar_def] >> disj2_tac >> simp[IN_IMAGE] >> metis_tac[]) >>
  `B.opfn op args IN B.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
  `(@s'. ?w'. op IN SIG.ops (w',s')) = s` by
    metis_tac[fagt_A_14_c2_aux_sel] >>
  simp[calg_def, copfn_def] >>
  reverse IF_CASES_TAC >- metis_tac[] >>
  IF_CASES_TAC >- simp[] >>
  `!i. i < LENGTH w ==> EL i args IN IMAGE (h (EL i w)) (A.carrier (EL i w))` by
    (rpt strip_tac >> fs[NOT_EXISTS, EVERY_EL] >>
     first_x_assum (qspec_then `i` mp_tac) >>
     simp[Abbr `G`, cinr_def, pb_dec_p] >> rw[]) >>
  `B.opfn op args IN IMAGE (h s) (A.carrier s)` by
    metis_tac[fagt_A_14_c2_aux_sub] >>
  simp[cinr_def] >> rw[] >> fs[IN_IMAGE] >> metis_tac[]
QED

(* aux for A.14-c2 *)
Theorem fagt_A_14_c2_aux_eq:
  !p t0 t2 SIG (A : ('a,'o,'s) alg) B h Cc.
    is_hom SIG A B h ==>
    (Alg SIG).comp A B Cc (cinl p t0 B) h =
    (Alg SIG).comp A B Cc (cinr p t0 t2 A B h) h
Proof
  rpt gen_tac >> strip_tac >>
  simp[fagt_B_9_def, FUN_EQ_THM] >> qx_genl_tac [`s`, `a`] >>
  rw[] >>
  `h s a IN B.carrier s` by fs[fagt_B_8_def] >>
  `h s a IN IMAGE (h s) (A.carrier s)` by (simp[IN_IMAGE] >> metis_tac[]) >>
  simp[cinl_def, cinr_def] >> rw[] >> metis_tac[]
QED

(* Claim A.14-c2 p333 l12 | deps: Def A.12, Fact 2.15, Def 2.13, Ex A.3, Def B.8, Def B.9 | proof: own *)
Theorem fagt_A_14_c2:
  (!SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     is_hom SIG A B h /\ (!s. SURJ (h s) (A.carrier s) (B.carrier s)) ==>
     epi (Alg SIG) A B h) /\
  (INFINITE univ(:'a) ==>
   !SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     wf_sig SIG ==>
     (epi (Alg SIG) A B h <=>
      is_hom SIG A B h /\ !s. SURJ (h s) (A.carrier s) (B.carrier s)))
Proof
  `!SIG (A : ('a,'o,'s) alg) B (h : 's -> 'a -> 'a).
     is_hom SIG A B h /\ (!s. SURJ (h s) (A.carrier s) (B.carrier s)) ==>
     epi (Alg SIG) A B h` by
    (rpt strip_tac >> fs[fagt_A_12_epi_def, fagt_B_9_def] >>
     `is_alg SIG A /\ is_alg SIG B` by fs[fagt_B_8_def] >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `_ = _` (assume_tac o SIMP_RULE std_ss [FUN_EQ_THM]) >>
     simp[FUN_EQ_THM] >> qx_genl_tac [`s`, `b`] >>
     Cases_on `b IN B.carrier s`
     >- (`?a. a IN A.carrier s /\ h s a = b` by metis_tac[SURJ_DEF] >>
         first_x_assum (qspecl_then [`s`, `a`] mp_tac) >> simp[]) >>
     fs[fagt_B_8_def]) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> eq_tac >- (
    strip_tac >> drule pb_exists_p >> strip_tac >>
    `?t0 t2 : 'a. t0 <> t2` by
      (CCONTR_TAC >> fs[] >>
       `univ(:'a) = {ARB}` by simp[EXTENSION] >> fs[]) >>
    `is_hom SIG A B h` by fs[fagt_A_12_epi_def, fagt_B_9_def] >>
    simp[] >> gen_tac >> simp[SURJ_DEF] >> conj_tac
    >- fs[fagt_B_8_def] >>
    rpt strip_tac >>
    `cinl p t0 B = cinr p t0 t2 A B h` by
      (qpat_x_assum `epi _ _ _ _` mp_tac >>
       simp[fagt_A_12_epi_def] >> strip_tac >> first_x_assum irule >>
       qexists_tac `calg p t0 t2 SIG A B h` >>
       `is_alg SIG (calg p t0 t2 SIG A B h)` by
         metis_tac[fagt_A_14_c2_aux_alg] >>
       `is_hom SIG B (calg p t0 t2 SIG A B h) (cinl p t0 B)` by
         metis_tac[fagt_A_14_c2_aux_inl] >>
       `is_hom SIG B (calg p t0 t2 SIG A B h) (cinr p t0 t2 A B h)` by
         metis_tac[fagt_A_14_c2_aux_inr] >>
       `(Alg SIG).comp A B (calg p t0 t2 SIG A B h) (cinl p t0 B) h =
        (Alg SIG).comp A B (calg p t0 t2 SIG A B h) (cinr p t0 t2 A B h) h` by
         metis_tac[fagt_A_14_c2_aux_eq] >>
       fs[fagt_B_9_def]) >>
    `x IN IMAGE (h s) (A.carrier s)` by
      (CCONTR_TAC >>
       qpat_x_assum `cinl _ _ _ = _`
         (mp_tac o C AP_THM ``x:'a`` o C AP_THM ``s:'s``) >>
       simp[cinl_def, cinr_def] >>
       `~?x'. x = h s x' /\ x' IN A.carrier s` by fs[IN_IMAGE] >>
       simp[] >> fs[pb_inj_def] >> strip_tac >> res_tac >> fs[]) >>
    fs[IN_IMAGE] >> metis_tac[]) >>
  metis_tac[]
QED
