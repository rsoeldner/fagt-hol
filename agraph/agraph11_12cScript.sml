Theory agraph11_12c

Ancestors agraph11_12b agraph11_12t agraph11_12u1 agraph8_6 agraph8_4 agraph8_1 catA_43c1 catA_4 catA_3 catA_1 algB_9 algB_8 algB_7 algB_1 graph2_2 pred_set pair

(* aux for 11.12: the two functors *)
Definition ag1112_F_def:
  ag1112_F SIG Sd =
    <| fobj := (\P. if P IN (AGraphs SIG Sd).obj then ag1112_to Sd P else ARB);
       fmor := (\P Q f. if P IN (AGraphs SIG Sd).obj /\ Q IN (AGraphs SIG Sd).obj /\
                           f IN (AGraphs SIG Sd).hom P Q
                        then ag1112_tom Sd P f else ARB) |>
End

(* aux for 11.12 *)
Definition ag1112_G_def:
  ag1112_G SIG Sd =
    <| fobj := (\X. if X IN (ag1112_C SIG Sd).obj then ag1112_from Sd X else ARB);
       fmor := (\X Y f. if X IN (ag1112_C SIG Sd).obj /\ Y IN (ag1112_C SIG Sd).obj /\
                           f IN (ag1112_C SIG Sd).hom X Y
                        then ag1112_fromm Sd X f else ARB) |>
End

(* aux for 11.12: from after to is the identity on objects *)
Theorem fagt_11_12_aux_19:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg).
    P IN (AGraphs SIG Sd).obj ==> ag1112_from Sd (ag1112_to Sd P) = P
Proof
  rpt gen_tac >> PairCases_on `P` >> simp[fagt_8_6_def] >> strip_tac >>
  drule fagt_11_12_aux_13 >> strip_tac >>
  `wf_egraph P0 /\ P0.VD = BIGUNION (IMAGE P1.carrier Sd)` by fs[fagt_8_4_def] >>
  simp[ag1112_to_def, ag1112_from_def, egraph_component_equality,
       FUN_EQ_THM] >>
  fs[fagt_8_1_def] >> rw[] >> metis_tac[SND]
QED

(* aux for 11.12: to after from is the identity on objects *)
Theorem fagt_11_12_aux_20:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)).
    X IN (ag1112_C SIG Sd).obj ==> ag1112_to Sd (ag1112_from Sd X) = X
Proof
  rpt gen_tac >> PairCases_on `X` >> strip_tac >>
  drule fagt_11_12_aux_16 >> strip_tac >>
  fs[fagt_11_12_aux_9] >>
  `!e. e IN X0.ENA ==> X0.targetNA e IN X0.VD` by fs[fagt_8_1_def] >>
  `!e. e IN X0.EEA ==> X0.targetEA e IN X0.VD` by fs[fagt_8_1_def] >>
  `(!e. e NOTIN X0.ENA ==> (ARB, SND (X0.targetNA e)) = X0.targetNA e) /\
   (!e. e NOTIN X0.EEA ==> (ARB, SND (X0.targetEA e)) = X0.targetEA e)` by
    (fs[ag1112_rep_def] >> rpt strip_tac >> res_tac >>
     metis_tac[PAIR]) >>
  qpat_x_assum `X0.VD = _` (assume_tac o GSYM) >>
  simp[ag1112_to_def, ag1112_from_def, egraph_component_equality,
       FUN_EQ_THM] >>
  rw[] >> Cases_on `x` >> gvs[]
QED

(* aux for 11.12: the same on morphisms *)
Theorem fagt_11_12_aux_21:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg) Q f.
    f IN (AGraphs SIG Sd).hom P Q ==>
    ag1112_fromm Sd (ag1112_to Sd P) (ag1112_tom Sd P f) = f
Proof
  rpt gen_tac >> PairCases_on `P` >> PairCases_on `Q` >> PairCases_on `f` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`P0`,`P1`] mp_tac fagt_11_12_aux_13 >> simp[] >>
  strip_tac >>
  `BIGUNION (IMAGE P1.carrier Sd) = P0.VD` by fs[fagt_8_4_def] >>
  `!v. v NOTIN P0.VD ==> f0.fVD v = ARB` by fs[fagt_8_1_egmor_def] >>
  simp[ag1112_to_def, ag1112_tom_def, ag1112_fromm_def,
       egmor_component_equality] >>
  ASM_REWRITE_TAC [FUN_EQ_THM] >> BETA_TAC >>
  gen_tac >> Cases_on `x IN P0.VD` >> ASM_REWRITE_TAC []
  >- (`?s. s IN Sd /\ x IN P1.carrier s /\ ag1112_tag Sd P1.carrier x = (s,x)` by
        metis_tac[] >>
      ASM_REWRITE_TAC [FST] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 11.12 *)
Theorem fagt_11_12_aux_22:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)) Y f.
    X IN (ag1112_C SIG Sd).obj /\ Y IN (ag1112_C SIG Sd).obj /\
    f IN (ag1112_C SIG Sd).hom X Y ==>
    ag1112_tom Sd (ag1112_from Sd X) (ag1112_fromm Sd X f) = f
Proof
  rpt gen_tac >> PairCases_on `X` >> PairCases_on `Y` >> PairCases_on `f` >>
  strip_tac >>
  qpat_x_assum `_ IN (ag1112_C _ _).hom _ _` mp_tac >>
  simp[fagt_11_12_aux_10] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X0`,`X1`,`X2`] mp_tac fagt_11_12_aux_16 >> simp[] >>
  strip_tac >>
  `!v. v NOTIN X0.VD ==> f0.fVD v = ARB` by
    (qpat_x_assum `is_egmor _ _ _` mp_tac >>
     REWRITE_TAC [fagt_8_1_egmor_def] >> metis_tac[]) >>
  qpat_x_assum `is_egmor _ _ _` kall_tac >>
  simp[ag1112_from_def, ag1112_tom_def, ag1112_fromm_def,
       egmor_component_equality, FUN_EQ_THM, FORALL_PROD] >>
  rpt gen_tac >> rw[] >> gvs[] >>
  TRY (first_x_assum (qspec_then `(p_1,p_2)` mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[FST, SND]
QED

(* aux for 11.12: the functor preserves composition and identities *)
Theorem fagt_11_12_aux_23:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg)
     Q R f g.
    f IN (AGraphs SIG Sd).hom P Q /\ g IN (AGraphs SIG Sd).hom Q R ==>
    ag1112_tom Sd P ((AGraphs SIG Sd).comp P Q R g f) =
    (ag1112_C SIG Sd).comp (ag1112_to Sd P) (ag1112_to Sd Q) (ag1112_to Sd R)
      (ag1112_tom Sd Q g) (ag1112_tom Sd P f)
Proof
  rpt gen_tac >> PairCases_on `P` >> PairCases_on `Q` >> PairCases_on `R` >>
  PairCases_on `f` >> PairCases_on `g` >>
  simp[fagt_8_6_def, fagt_8_4_mor_def] >> strip_tac >>
  `!s x. x IN P1.carrier s ==> f1 s x IN Q1.carrier s` by fs[fagt_B_8_def] >>
  simp[ag1112_to_def, ag1112_tom_def, fagt_11_12_aux_11, egmor_comp_def,
       egmor_component_equality, FUN_EQ_THM, FORALL_PROD] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 11.12 *)
Theorem fagt_11_12_aux_24:
  !(SIG : ('o,'s) alg_sig) Sd (P : ('eea,'eg,'ena,'a,'vg) egraph # ('a,'o,'s) alg).
    ag1112_tom Sd P ((AGraphs SIG Sd).id P) = (ag1112_C SIG Sd).id (ag1112_to Sd P)
Proof
  rpt gen_tac >> PairCases_on `P` >>
  simp[fagt_8_6_def, ag1112_to_def, ag1112_tom_def, fagt_11_12_aux_11,
       egmor_id_def, egmor_component_equality, FUN_EQ_THM, FORALL_PROD] >>
  rw[] >> gvs[]
QED

(* aux for 11.12: the inverse functor preserves composition and identities *)
Theorem fagt_11_12_aux_25:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)) Y Z f g.
    X IN (ag1112_C SIG Sd).obj /\ Y IN (ag1112_C SIG Sd).obj /\
    Z IN (ag1112_C SIG Sd).obj /\
    f IN (ag1112_C SIG Sd).hom X Y /\ g IN (ag1112_C SIG Sd).hom Y Z ==>
    ag1112_fromm Sd X ((ag1112_C SIG Sd).comp X Y Z g f) =
    (AGraphs SIG Sd).comp (ag1112_from Sd X) (ag1112_from Sd Y) (ag1112_from Sd Z)
      (ag1112_fromm Sd Y g) (ag1112_fromm Sd X f)
Proof
  rpt gen_tac >> PairCases_on `X` >> PairCases_on `Y` >> PairCases_on `Z` >>
  PairCases_on `f` >> PairCases_on `g` >> strip_tac >>
  rpt (qpat_x_assum `_ IN (ag1112_C _ _).hom _ _` mp_tac) >>
  simp[fagt_11_12_aux_10] >> rpt strip_tac >>
  qspecl_then [`SIG`,`Sd`,`X0`,`X1`,`X2`] mp_tac fagt_11_12_aux_16 >>
  qspecl_then [`SIG`,`Sd`,`Y0`,`Y1`,`Y2`] mp_tac fagt_11_12_aux_16 >>
  simp[] >> rpt strip_tac >>
  `!s x. x IN X1.carrier s ==> f1 s x IN Y1.carrier s` by fs[fagt_B_8_def] >>
  rpt (qpat_x_assum `is_egmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `_ IN (ag1112_C _ _).obj` kall_tac) >>
  simp[ag1112_from_def, ag1112_fromm_def, fagt_11_12_aux_11, fagt_8_6_def,
       egmor_comp_def, egmor_component_equality] >>
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  Cases_on `?s. s IN Sd /\ v IN X1.carrier s`
  >- (pop_assum strip_assume_tac >>
      `ag1112_tag Sd X1.carrier v = (s,v) /\ f1 s v IN Y1.carrier s /\
       ag1112_tag Sd Y1.carrier (f1 s v) = (s, f1 s v)` by metis_tac[] >>
      ASM_REWRITE_TAC [FST] >> rw[] >> metis_tac[]) >>
  `~(?s. v IN s /\ ?x. (!x'. s x' <=> X1.carrier x x') /\ x IN Sd)` by
    (strip_tac >> fs[IN_DEF] >> metis_tac[]) >>
  ASM_REWRITE_TAC []
QED

(* aux for 11.12 *)
Theorem fagt_11_12_aux_26:
  !(SIG : ('o,'s) alg_sig) Sd
     (X : ('eea,'eg,'ena,'s # 'a,'vg) egraph # ('a,'o,'s) alg #
          (num -> 's # 'a -> 's # 'a)).
    X IN (ag1112_C SIG Sd).obj ==>
    ag1112_fromm Sd X ((ag1112_C SIG Sd).id X) = (AGraphs SIG Sd).id (ag1112_from Sd X)
Proof
  rpt gen_tac >> PairCases_on `X` >> strip_tac >>
  drule fagt_11_12_aux_16 >> strip_tac >>
  simp[ag1112_from_def, ag1112_fromm_def, fagt_11_12_aux_11, fagt_8_6_def,
       egmor_id_def, egmor_component_equality] >>
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  Cases_on `?s. s IN Sd /\ v IN X1.carrier s`
  >- (pop_assum strip_assume_tac >>
      `ag1112_tag Sd X1.carrier v = (s,v)` by metis_tac[] >>
      ASM_REWRITE_TAC [FST] >> rw[] >> metis_tac[]) >>
  `~(?s. v IN s /\ ?x. (!x'. s x' <=> X1.carrier x x') /\ x IN Sd)` by
    (strip_tac >> fs[IN_DEF] >> metis_tac[]) >>
  ASM_REWRITE_TAC []
QED
