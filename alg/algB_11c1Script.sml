Theory algB_11c1

Ancestors algB_11 algB_9 algB_8 algB_7 algB_1 catA_4 catA_1 pred_set list

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_1:
  !(SIG : ('s,'o) alg_sig) w s op.
    wf_sig SIG /\ op IN SIG.ops (w,s) ==>
    set w SUBSET SIG.sorts /\ s IN SIG.sorts /\
    (!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s)
Proof
  rpt gen_tac >> disch_tac >>
  pop_assum strip_assume_tac >>
  qpat_assum `wf_sig SIG`
    (strip_assume_tac o REWRITE_RULE [fagt_B_1_def]) >>
  `set w SUBSET SIG.sorts` by
    (CCONTR_TAC >>
     `SIG.ops (w,s) = EMPTY` by metis_tac[] >>
     metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  `s IN SIG.sorts` by
    (CCONTR_TAC >>
     `SIG.ops (w,s) = EMPTY` by metis_tac[] >>
     metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  `!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s` by
    (rpt gen_tac >> disch_tac >>
     `(w,s) = (w',s')` by
       (CCONTR_TAC >>
        `DISJOINT (SIG.ops (w,s)) (SIG.ops (w',s'))` by metis_tac[] >>
        `SIG.ops (w,s) INTER SIG.ops (w',s') = EMPTY`
          by metis_tac[pred_setTheory.DISJOINT_DEF] >>
        metis_tac[pred_setTheory.IN_INTER, pred_setTheory.NOT_IN_EMPTY]) >>
     metis_tac[pairTheory.FST, pairTheory.SND]) >>
  rpt conj_tac >> fs[]
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_3:
  !(SIG : ('s,'o) alg_sig) w s op args.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ args = w ==>
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==>
       EL i args IN (if EL i w IN SIG.sorts then {EL i w} else EMPTY))
Proof
  rpt gen_tac >> disch_tac >>
  pop_assum strip_assume_tac >>
  `set w SUBSET SIG.sorts /\ s IN SIG.sorts /\
   (!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s)` by
    metis_tac[fagt_B_11_c1_aux_1] >>
  conj_tac
  >- fs[]
  >- (rpt strip_tac >>
      `EL i w IN set w` by fs[listTheory.EL_MEM] >>
      `EL i w IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
      `EL i args = EL i w` by metis_tac[] >>
      fs[pred_setTheory.IN_SING])
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_2:
  !(SIG : ('s,'o) alg_sig).
    wf_sig SIG ==> is_alg SIG (final_alg SIG)
Proof
  rpt strip_tac >>
  qpat_assum `wf_sig SIG`
    (strip_assume_tac o REWRITE_RULE [fagt_B_1_def]) >>
  `!w s op. op IN SIG.ops (w,s) ==>
      set w SUBSET SIG.sorts /\ s IN SIG.sorts /\
      (!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s)` by
    (rpt strip_tac >> metis_tac[fagt_B_11_c1_aux_1]) >>
  rw[fagt_B_7_def, fagt_B_11_def]
  >- (`set w SUBSET SIG.sorts /\ s IN SIG.sorts /\
        (!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s)`
        by metis_tac[] >>
      `args = w` by
        (`!i. i < LENGTH w ==> EL i args = EL i w` by
           (rpt strip_tac >>
            `EL i w IN set w` by fs[listTheory.EL_MEM] >>
            `EL i w IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
            `(if EL i w IN SIG.sorts then {EL i w} else EMPTY) = {EL i w}`
              by fs[] >>
            `EL i args IN {EL i w}` by metis_tac[] >>
            fs[pred_setTheory.IN_SING]) >>
         rw[listTheory.LIST_EQ_REWRITE] >> metis_tac[]) >>
      `!y. (op IN SIG.ops (args,y)) <=> (y = s)` by
        (rpt gen_tac >> eq_tac >> rpt strip_tac
         >- (metis_tac[])
         >- (metis_tac[])) >>
      `(@s'. op IN SIG.ops (args,s')) = s`
        by metis_tac[boolTheory.SELECT_UNIQUE] >>
      `?s0. op IN SIG.ops (args,s0)` by metis_tac[] >>
      `(if ?s0. op IN SIG.ops (args,s0)
        then @s'. op IN SIG.ops (args,s') else ARB) = s`
        by metis_tac[] >>
      `s IN SIG.sorts` by metis_tac[] >>
      fs[fagt_B_11_def, pred_setTheory.IN_SING])
  >- (rpt strip_tac >>
      `~(?w s. op IN SIG.ops (w,s) /\ args = w)` by
        (rpt strip_tac >>
         metis_tac[fagt_B_11_c1_aux_3]) >>
      fs[fagt_B_11_def])
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_4:
  !(SIG : ('s,'o) alg_sig) w s op args.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ args = w ==>
    (final_alg SIG).opfn op args = s
Proof
  rpt gen_tac >> disch_tac >>
  pop_assum strip_assume_tac >>
  `!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s` by
    metis_tac[fagt_B_11_c1_aux_1] >>
  fs[fagt_B_11_def] >>
  `!y. (op IN SIG.ops (w,y)) <=> (y = s)` by
    (rpt gen_tac >> eq_tac >> rpt strip_tac
     >- metis_tac[]
     >- metis_tac[]) >>
  `(@s''. op IN SIG.ops (w,s'')) = s`
    by metis_tac[boolTheory.SELECT_UNIQUE] >>
  `?s0. op IN SIG.ops (w,s0)` by (qexists_tac `s` >> metis_tac[]) >>
  fs[]
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_5:
  !(SIG : ('s,'o) alg_sig) A.
    wf_sig SIG /\ is_alg SIG A ==>
    is_hom SIG A (final_alg SIG)
      (\s x. if x IN A.carrier s then s else ARB)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `is_alg SIG (final_alg SIG)` by metis_tac[fagt_B_11_c1_aux_2] >>
  `!s x. x IN A.carrier s ==> s IN SIG.sorts` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     rpt strip_tac >> CCONTR_TAC >>
     `A.carrier s = EMPTY` by metis_tac[] >>
     metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
      (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
      A.opfn op args IN A.carrier s` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >> metis_tac[]) >>
  rw[fagt_B_8_def]
  >- (rpt strip_tac >>
      `s IN SIG.sorts` by metis_tac[] >>
      fs[fagt_B_11_def, pred_setTheory.IN_SING])
  >- (rpt strip_tac >>
      `A.opfn op args IN A.carrier s` by metis_tac[] >>
      `(if A.opfn op args IN A.carrier s then s else ARB) = s` by fs[] >>
      `!i. i < LENGTH w ==>
          (if EL i args IN A.carrier (EL i w) then EL i w else ARB) = EL i w`
        by (rpt strip_tac >> `EL i args IN A.carrier (EL i w)` by metis_tac[] >> fs[]) >>
      `GENLIST (\i. if EL i args IN A.carrier (EL i w) then EL i w else ARB)
               (LENGTH w) = w` by
        (rw[listTheory.LIST_EQ_REWRITE, listTheory.LENGTH_GENLIST] >>
         rpt strip_tac >> simp[listTheory.EL_GENLIST] >> metis_tac[]) >>
      `(final_alg SIG).opfn op
          (GENLIST (\i. if EL i args IN A.carrier (EL i w) then EL i w else ARB)
                   (LENGTH w)) = s` by metis_tac[fagt_B_11_c1_aux_4] >>
      metis_tac[])
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_6:
  !(SIG : ('s,'o) alg_sig) A h.
    wf_sig SIG /\ is_alg SIG A /\
    is_hom SIG A (final_alg SIG) h ==>
    h = (\s x. if x IN A.carrier s then s else ARB)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_hom SIG A (final_alg SIG) h`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  `!s x. x IN A.carrier s ==> s IN SIG.sorts` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     rpt strip_tac >> CCONTR_TAC >>
     `A.carrier s = EMPTY` by metis_tac[] >>
     metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  rw[FUN_EQ_THM] >> rpt strip_tac >>
  Cases_on `x IN A.carrier s`
  >- (`s IN SIG.sorts` by metis_tac[] >>
      `(final_alg SIG).carrier s = {s}` by fs[fagt_B_11_def] >>
      `h s x IN {s}` by metis_tac[] >>
      fs[pred_setTheory.IN_SING])
  >- (`h s x = ARB` by metis_tac[] >> fs[])
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_7:
  !(SIG : ('s,'o) alg_sig) A.
    is_alg SIG A ==>
    is_hom SIG A A (\s x. if x IN A.carrier s then x else ARB)
Proof
  rpt gen_tac >> disch_tac >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
      (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
      A.opfn op args IN A.carrier s` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >> metis_tac[]) >>
  rw[fagt_B_8_def] >>
  `A.opfn op args IN A.carrier s` by metis_tac[] >>
  `GENLIST (\i. if EL i args IN A.carrier (EL i w) then EL i args else ARB)
          (LENGTH w) = args` by
    (rw[listTheory.LIST_EQ_REWRITE, listTheory.LENGTH_GENLIST] >>
     rpt strip_tac >> simp[listTheory.EL_GENLIST] >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_8:
  !(SIG : ('s,'o) alg_sig) A B C g f.
    is_hom SIG A B f /\ is_hom SIG B C g ==>
    is_hom SIG A C
      (\s x. if x IN A.carrier s then g s (f s x) else ARB)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_hom SIG A B f`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  qpat_x_assum `is_hom SIG B C g`
    (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  rw[fagt_B_8_def] >>
  `A.opfn op args IN A.carrier s` by
    (qpat_assum `is_alg SIG A`
       (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >> metis_tac[]) >>
  `!i. i < LENGTH w ==>
      (if EL i args IN A.carrier (EL i w)
       then g (EL i w) (f (EL i w) (EL i args)) else ARB) =
      g (EL i w) (f (EL i w) (EL i args))` by
    (rpt strip_tac >> `EL i args IN A.carrier (EL i w)` by metis_tac[] >> fs[]) >>
  `GENLIST (\i. if EL i args IN A.carrier (EL i w)
                then g (EL i w) (f (EL i w) (EL i args)) else ARB)
           (LENGTH w) =
   GENLIST (\i. g (EL i w) (f (EL i w) (EL i args))) (LENGTH w)` by
    (rw[listTheory.GENLIST_FUN_EQ] >> metis_tac[]) >>
  `!i. i < LENGTH w ==> f (EL i w) (EL i args) IN B.carrier (EL i w)` by metis_tac[] >>
  `LENGTH (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w)) = LENGTH w`
    by simp[listTheory.LENGTH_GENLIST] >>
  `!i. i < LENGTH w ==>
      EL i (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w)) IN
      B.carrier (EL i w)` by
    (rpt strip_tac >> simp[listTheory.EL_GENLIST] >> metis_tac[]) >>
  `GENLIST (\i. g (EL i w)
        (EL i (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w))))
      (LENGTH w) =
   GENLIST (\i. g (EL i w) (f (EL i w) (EL i args))) (LENGTH w)` by
    (rw[listTheory.GENLIST_FUN_EQ] >> simp[listTheory.EL_GENLIST]) >>
  `g s (B.opfn op (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w))) =
   C.opfn op (GENLIST (\i. g (EL i w)
        (EL i (GENLIST (\i. f (EL i w) (EL i args)) (LENGTH w))))
      (LENGTH w))` by metis_tac[] >>
  metis_tac[]
QED

(* aux for B.11-c1 *)
Theorem fagt_B_11_c1_aux_9:
  !(SIG : ('s,'o) alg_sig).
    wf_sig SIG ==> is_final (Alg SIG) (final_alg SIG)
Proof
  rpt gen_tac >> disch_tac >>
  `is_alg SIG (final_alg SIG)` by metis_tac[fagt_B_11_c1_aux_2] >>
  rw[fagt_A_32_u1_def, fagt_B_9_def] >>
  rpt strip_tac >>
  `is_hom SIG A (final_alg SIG)
     (\s x. if x IN A.carrier s then s else ARB)` by
    metis_tac[fagt_B_11_c1_aux_5] >>
  `!h. is_hom SIG A (final_alg SIG) h ==>
     h = (\s x. if x IN A.carrier s then s else ARB)` by
    (rpt gen_tac >> disch_tac >> metis_tac[fagt_B_11_c1_aux_6]) >>
  rw[boolTheory.EXISTS_UNIQUE_THM] >>
  qexists_tac `\s x. if x IN A.carrier s then s else ARB` >> fs[]
QED

(* Claim B.11-c1 p357 l8 | deps: Def B.11, Def B.8, Def B.9 | proof: book *)
Theorem fagt_B_11_c1:
  (!(SIG : ('s,'o) alg_sig) A.
     wf_sig SIG /\ is_alg SIG A ==>
     is_hom SIG A (final_alg SIG)
       (\s x. if x IN A.carrier s then s else ARB) /\
     (!h. is_hom SIG A (final_alg SIG) h ==>
          h = (\s x. if x IN A.carrier s then s else ARB))) /\
  (!(SIG : ('s,'o) alg_sig).
     wf_sig SIG ==> is_final (Alg SIG) (final_alg SIG)) /\
  (!(SIG : ('s,'o) alg_sig) Z.
     wf_sig SIG /\ is_final (Alg SIG) Z ==>
     isomorphic (Alg SIG) Z (final_alg SIG))
Proof
  conj_tac
  >- (rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
      `is_hom SIG A (final_alg SIG)
         (\s x. if x IN A.carrier s then s else ARB)`
        by metis_tac[fagt_B_11_c1_aux_5] >>
      `!h. is_hom SIG A (final_alg SIG) h ==>
         h = (\s x. if x IN A.carrier s then s else ARB)` by
        (rpt gen_tac >> disch_tac >> metis_tac[fagt_B_11_c1_aux_6]) >>
      conj_tac >> fs[])
  >- (conj_tac
      >- metis_tac[fagt_B_11_c1_aux_9]
      >- (rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
          `is_final (Alg SIG) (final_alg SIG)`
            by metis_tac[fagt_B_11_c1_aux_9] >>
          fs[fagt_A_32_u1_def, fagt_B_9_def,
             boolTheory.EXISTS_UNIQUE_THM] >>
          `?k. is_hom SIG Z (final_alg SIG) k` by metis_tac[] >>
          `?k. is_hom SIG (final_alg SIG) Z k` by metis_tac[] >>
          qabbrev_tac `ii = @k. is_hom SIG Z (final_alg SIG) k` >>
          qabbrev_tac `jj = @k. is_hom SIG (final_alg SIG) Z k` >>
          `is_hom SIG Z (final_alg SIG) ii` by
            (rw[Abbr `ii`, boolTheory.SELECT_THM] >> metis_tac[]) >>
          `is_hom SIG (final_alg SIG) Z jj` by
            (rw[Abbr `jj`, boolTheory.SELECT_THM] >> metis_tac[]) >>
          `is_hom SIG (final_alg SIG) (final_alg SIG)
             ((Alg SIG).comp (final_alg SIG) Z (final_alg SIG) ii jj)` by
            (qspecl_then [`SIG`,`final_alg SIG`,`Z`,`final_alg SIG`,`ii`,`jj`]
               mp_tac fagt_B_11_c1_aux_8 >>
             impl_tac >- metis_tac[] >> strip_tac >>
             fs[fagt_B_9_def]) >>
          `is_hom SIG Z Z ((Alg SIG).comp Z (final_alg SIG) Z jj ii)` by
            (qspecl_then [`SIG`,`Z`,`final_alg SIG`,`Z`,`jj`,`ii`]
               mp_tac fagt_B_11_c1_aux_8 >>
             impl_tac >- metis_tac[] >> strip_tac >>
             fs[fagt_B_9_def]) >>
          `is_hom SIG (final_alg SIG) (final_alg SIG)
             ((Alg SIG).id (final_alg SIG))` by
            (qspecl_then [`SIG`,`final_alg SIG`]
               mp_tac fagt_B_11_c1_aux_7 >>
             impl_tac >- metis_tac[] >> strip_tac >>
             fs[fagt_B_9_def]) >>
          `is_hom SIG Z Z ((Alg SIG).id Z)` by
            (qspecl_then [`SIG`,`Z`] mp_tac fagt_B_11_c1_aux_7 >>
             impl_tac >- metis_tac[] >> strip_tac >>
             fs[fagt_B_9_def]) >>
          `!h h'. is_hom SIG (final_alg SIG) (final_alg SIG) h /\
                  is_hom SIG (final_alg SIG) (final_alg SIG) h' ==>
                  h = h'` by metis_tac[] >>
          `!h h'. is_hom SIG Z Z h /\ is_hom SIG Z Z h' ==> h = h'`
            by metis_tac[] >>
          `(Alg SIG).comp (final_alg SIG) Z (final_alg SIG) ii jj =
             (Alg SIG).id (final_alg SIG)` by metis_tac[] >>
          `(Alg SIG).comp Z (final_alg SIG) Z jj ii =
             (Alg SIG).id Z` by metis_tac[] >>
          `Z IN (Alg SIG).obj` by (rw[fagt_B_9_def] >> metis_tac[]) >>
          `(final_alg SIG) IN (Alg SIG).obj`
            by (rw[fagt_B_9_def] >> metis_tac[]) >>
          `ii IN (Alg SIG).hom Z (final_alg SIG)`
            by (rw[fagt_B_9_def] >> metis_tac[]) >>
          `jj IN (Alg SIG).hom (final_alg SIG) Z`
            by (rw[fagt_B_9_def] >> metis_tac[]) >>
          `jj IN (Alg SIG).hom (final_alg SIG) Z /\
             (Alg SIG).comp (final_alg SIG) Z (final_alg SIG) ii jj =
               (Alg SIG).id (final_alg SIG) /\
             (Alg SIG).comp Z (final_alg SIG) Z jj ii = (Alg SIG).id Z`
            by metis_tac[] >>
          `iso (Alg SIG) Z (final_alg SIG) ii` by
            (PURE_REWRITE_TAC [fagt_A_9_def] >> metis_tac[]) >>
          RULE_ASSUM_TAC (PURE_REWRITE_RULE [fagt_B_9_def]) >>
          PURE_REWRITE_TAC [fagt_A_9_obj_def] >>
          qexists_tac `ii` >> metis_tac[]))
QED
