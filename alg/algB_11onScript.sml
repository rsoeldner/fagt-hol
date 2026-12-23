Theory algB_11on

Ancestors algB_11c1 algB_11 algB_9 algB_8 algB_7 algB_1 catA_4 catA_1 pred_set list

(* Def B.11 p356 l46, variant: final algebra with representative map c (Z is only fixed up to iso) | deps: Def B.11 | proof: ours *)
Definition final_alg_on_def:
  final_alg_on (c : 's -> 'a) (SIG : ('o,'s) alg_sig) : ('a,'o,'s) alg =
    <| carrier := (\(s : 's). if s IN SIG.sorts then {c s} else EMPTY) ;
       opfn := (\op args.
         if ?w s. op IN SIG.ops (w, s) /\ args = MAP c w
         then c (@s. ?w. op IN SIG.ops (w, s) /\ args = MAP c w)
         else ARB) |>
End

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_carrier:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig) s.
    s IN SIG.sorts ==> (final_alg_on c SIG).carrier s = {c s}
Proof
  simp[final_alg_on_def]
QED

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_opfn:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig) w s op.
    wf_sig SIG /\ op IN SIG.ops (w,s) ==>
    (final_alg_on c SIG).opfn op (MAP c w) = c s
Proof
  rpt strip_tac >>
  `!w' s'. op IN SIG.ops (w',s') ==> w' = w /\ s' = s` by
    metis_tac[fagt_B_11_c1_aux_1] >>
  simp[final_alg_on_def] >>
  rw[]
  >- (AP_TERM_TAC >> match_mp_tac boolTheory.SELECT_UNIQUE >>
      gen_tac >> eq_tac >> rpt strip_tac >> metis_tac[])
  >- metis_tac[]
QED

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_args:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig) w s op args.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN (final_alg_on c SIG).carrier (EL i w)) ==>
    args = MAP c w
Proof
  rpt strip_tac >>
  `set w SUBSET SIG.sorts` by metis_tac[fagt_B_11_c1_aux_1] >>
  rw[listTheory.LIST_EQ_REWRITE] >>
  `EL x w IN set w` by fs[listTheory.EL_MEM] >>
  `EL x w IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
  `EL x args IN {c (EL x w)}` by metis_tac[final_alg_on_carrier] >>
  fs[listTheory.EL_MAP]
QED

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_is_alg:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig).
    wf_sig SIG ==> is_alg SIG (final_alg_on c SIG)
Proof
  rpt strip_tac >>
  rw[fagt_B_7_def]
  >- simp[final_alg_on_def]
  >- (`args = MAP c w` by metis_tac[final_alg_on_args] >>
      `(final_alg_on c SIG).opfn op args = c s` by
        metis_tac[final_alg_on_opfn] >>
      `s IN SIG.sorts` by metis_tac[fagt_B_11_c1_aux_1] >>
      simp[final_alg_on_carrier])
  >- (`~(?w0 s0. op IN SIG.ops (w0,s0) /\ args = MAP c w0)` by
        (CCONTR_TAC >> fs[] >>
         `set w0 SUBSET SIG.sorts` by metis_tac[fagt_B_11_c1_aux_1] >>
         first_x_assum (qspecl_then [`w0`,`s0`] mp_tac) >>
         simp[] >> gen_tac >> Cases_on `i < LENGTH w0` >> simp[] >>
         `MEM (EL i w0) w0` by metis_tac[listTheory.EL_MEM] >>
         `EL i w0 IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
         simp[final_alg_on_carrier, listTheory.EL_MAP]) >>
      simp[final_alg_on_def])
QED

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_hom:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig) A.
    wf_sig SIG /\ is_alg SIG A ==>
    is_hom SIG A (final_alg_on c SIG)
      (\s x. if x IN A.carrier s then c s else ARB)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  `is_alg SIG (final_alg_on c SIG)` by metis_tac[final_alg_on_is_alg] >>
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
      simp[final_alg_on_carrier])
  >- (rpt strip_tac >>
      `A.opfn op args IN A.carrier s` by metis_tac[] >>
      `!i. i < LENGTH w ==>
          (if EL i args IN A.carrier (EL i w) then c (EL i w) else ARB) =
          c (EL i w)`
        by (rpt strip_tac >> `EL i args IN A.carrier (EL i w)` by metis_tac[] >> fs[]) >>
      `GENLIST (\i. if EL i args IN A.carrier (EL i w) then c (EL i w) else ARB)
               (LENGTH w) = MAP c w` by
        (rw[listTheory.LIST_EQ_REWRITE, listTheory.LENGTH_GENLIST] >>
         rpt strip_tac >> simp[listTheory.EL_GENLIST, listTheory.EL_MAP] >>
         metis_tac[]) >>
      `(final_alg_on c SIG).opfn op (MAP c w) = c s` by
        metis_tac[final_alg_on_opfn] >>
      fs[])
QED

(* aux for the final algebra with representative map c *)
Theorem final_alg_on_hom_unique:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig) A h.
    wf_sig SIG /\ is_alg SIG A /\
    is_hom SIG A (final_alg_on c SIG) h ==>
    h = (\s x. if x IN A.carrier s then c s else ARB)
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_hom SIG A (final_alg_on c SIG) h`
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
      `h s x IN {c s}` by metis_tac[final_alg_on_carrier] >>
      fs[pred_setTheory.IN_SING])
  >- (`h s x = ARB` by metis_tac[] >> fs[])
QED

(* Claim B.11-c1 variant: final_alg_on c SIG is final in Alg SIG | deps: Def B.11, Def B.9 | proof: ours *)
Theorem final_alg_on_final:
  !(c : 's -> 'a) (SIG : ('o,'s) alg_sig).
    wf_sig SIG ==> is_final (Alg SIG) (final_alg_on c SIG)
Proof
  rpt gen_tac >> disch_tac >>
  `is_alg SIG (final_alg_on c SIG)` by metis_tac[final_alg_on_is_alg] >>
  rw[fagt_A_32_u1_def, fagt_B_9_def] >>
  rpt strip_tac >>
  `is_hom SIG A (final_alg_on c SIG)
     (\s x. if x IN A.carrier s then c s else ARB)` by
    metis_tac[final_alg_on_hom] >>
  `!h. is_hom SIG A (final_alg_on c SIG) h ==>
     h = (\s x. if x IN A.carrier s then c s else ARB)` by
    (rpt gen_tac >> disch_tac >> metis_tac[final_alg_on_hom_unique]) >>
  rw[boolTheory.EXISTS_UNIQUE_THM] >>
  qexists_tac `\s x. if x IN A.carrier s then c s else ARB` >> fs[]
QED

(* aux for the final algebra with representative map c: the identity map recovers final_alg *)
Theorem final_alg_on_id:
  !(SIG : ('o,'s) alg_sig). final_alg_on (\x. x) SIG = final_alg SIG
Proof
  rw[final_alg_on_def, fagt_B_11_def, listTheory.MAP_ID, combinTheory.I_THM] >>
  simp[]
QED
