Theory agraph10_4c3c

Ancestors agraph10_4c3a agraph9_6u1 agraph9_6u1a agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 agraph4_11c10 agraph4_11c10b algB_11c1 algB_8 graph2_2b graph2_2 catA_1 pred_set

(* aux for 10.4-c3: two inclusions of sets into a common set have their intersection as pullback *)
Theorem fagt_10_4_c3_aux_spb:
  !(X : 'a set) Y Z.
    X SUBSET Z /\ Y SUBSET Z ==>
    is_pullback Sets (X INTER Y, X, Y, Z)
      ((\x. if x IN Y then x else ARB), (\x. if x IN X then x else ARB))
      ((\x. if x IN X INTER Y then x else ARB), (\x. if x IN X INTER Y then x else ARB))
Proof
  rpt strip_tac >> qspecl_then [`X`,`Y`,`Z`] mp_tac fagt_2_24_c1_sets_inter >>
  simp[set_incl_def]
QED

(* aux for 10.4-c3: fagt_10_4_c3_aux_spb with the intersection written as a conjunction *)
Theorem fagt_10_4_c3_aux_spb2:
  !(X : 'a set) Y Z.
    X SUBSET Z /\ Y SUBSET Z ==>
    is_pullback Sets (X INTER Y, X, Y, Z)
      ((\x. if x IN Y then x else ARB), (\x. if x IN X then x else ARB))
      ((\x. if x IN X /\ x IN Y then x else ARB), (\x. if x IN X /\ x IN Y then x else ARB))
Proof
  rpt strip_tac >> qspecl_then [`X`,`Y`,`Z`] mp_tac fagt_10_4_c3_aux_spb >>
  ASM_REWRITE_TAC[IN_INTER]
QED

(* aux for 10.4-c3: the inclusion of an mm_gr graph into a larger one *)
Definition c1043_inc_def:
  c1043_inc Fm ty V E NA EA V' E' NA' EA' =
    (c1043_ob mm_D Fm ty V E NA EA,
     (c1043_mor mm_D (mm_gr mm_D Fm V E NA EA) (\v. v) (\e. e) (\e. e) (\e. e) (\x. x),
      c1043_ob mm_D Fm ty V' E' NA' EA'))
End

(* aux for 10.4-c3: inclusions of mm_gr graphs over D with the same maps have the intersection as pullback *)
Theorem fagt_10_4_c3_aux_pb:
  !Fm ty V E NA EA V1 E1 NA1 EA1 V2 E2 NA2 EA2 V0 E0 NA0 EA0.
    mm_ok mm_D Fm ty V E NA EA /\ mm_ok mm_D Fm ty V1 E1 NA1 EA1 /\
    mm_ok mm_D Fm ty V2 E2 NA2 EA2 /\ mm_ok mm_D Fm ty V0 E0 NA0 EA0 /\
    V1 SUBSET V /\ E1 SUBSET E /\ NA1 SUBSET NA /\ EA1 SUBSET EA /\
    V2 SUBSET V /\ E2 SUBSET E /\ NA2 SUBSET NA /\ EA2 SUBSET EA /\
    V0 = V1 INTER V2 /\ E0 = E1 INTER E2 /\ NA0 = NA1 INTER NA2 /\ EA0 = EA1 INTER EA2 ==>
    is_pullback (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (c1043_ob mm_D Fm ty V0 E0 NA0 EA0, c1043_ob mm_D Fm ty V1 E1 NA1 EA1,
       c1043_ob mm_D Fm ty V2 E2 NA2 EA2, c1043_ob mm_D Fm ty V E NA EA)
      (c1043_inc Fm ty V2 E2 NA2 EA2 V E NA EA, c1043_inc Fm ty V1 E1 NA1 EA1 V E NA EA)
      (c1043_inc Fm ty V0 E0 NA0 EA0 V1 E1 NA1 EA1, c1043_inc Fm ty V0 E0 NA0 EA0 V2 E2 NA2 EA2)
Proof
  rpt gen_tac >> strip_tac >>
  `?sG tG sNA tNA sEA tEA. Fm = (sG,tG,sNA,tNA,sEA,tEA)` by metis_tac[pairTheory.PAIR] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `is_alg mm_sig mm_D` by simp[fagt_9_6_u1_aux_alg] >>
  `is_hom mm_sig mm_D mm_D (\s x. if x IN mm_D.carrier s then x else ARB)` by
    simp[fagt_B_11_c1_aux_7] >>
  `V1 INTER V2 SUBSET V1 /\ E1 INTER E2 SUBSET E1 /\ NA1 INTER NA2 SUBSET NA1 /\
   EA1 INTER EA2 SUBSET EA1 /\ V1 INTER V2 SUBSET V2 /\ E1 INTER E2 SUBSET E2 /\
   NA1 INTER NA2 SUBSET NA2 /\ EA1 INTER EA2 SUBSET EA2` by simp[INTER_SUBSET] >>
  `!V E NA EA V' E' NA' EA'.
     mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
     mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) ty V' E' NA' EA' /\
     V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
     is_typed_attr_gmor mm_sig mm_SD I mm_TG
       (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, mm_D)
       (mm_ty mm_D ty (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V E NA EA))
       (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA', mm_D)
       (mm_ty mm_D ty (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA'))
       (c1043_mor mm_D (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
          (\v. v) (\e. e) (\e. e) (\e. e) (\x. x))` by
    (rpt strip_tac >> irule fagt_10_4_c3_aux_mor >>
     simp[fagt_9_6_u1_aux_disj] >> fs[SUBSET_DEF, mm_ok_def]) >>
  REWRITE_TAC[c1043_inc_def, c1043_ob_def] >>
  `!V E NA EA V' E' NA' EA'.
     mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) ty V E NA EA /\
     mm_ok mm_D (sG,tG,sNA,tNA,sEA,tEA) ty V' E' NA' EA' /\
     V SUBSET V' /\ E SUBSET E' /\ NA SUBSET NA' /\ EA SUBSET EA' ==>
     c1043_mor mm_D (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V E NA EA)
       (\v. v) (\e. e) (\e. e) (\e. e) (\x. x) IN
     (AGraphs mm_sig mm_SD).hom (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V E NA EA, mm_D)
       (mm_gr mm_D (sG,tG,sNA,tNA,sEA,tEA) V' E' NA' EA', mm_D)` by
    (rpt strip_tac >> first_x_assum drule_all >> simp[fagt_8_7_mor_def]) >>
  `!X Y Z. X SUBSET Z /\ Y SUBSET Z ==>
     is_pullback Sets (X INTER Y, X, Y, Z)
      ((\x. if x IN Y then x else ARB), (\x. if x IN X then x else ARB))
      ((\x. if x IN X INTER Y then x else ARB), (\x. if x IN X INTER Y then x else ARB))` by
    metis_tac[fagt_10_4_c3_aux_spb] >>
  `!(U : mm_el set). is_pullback Sets (U, U, U, U)
      ((\x. if x IN U then x else ARB), (\x. if x IN U then x else ARB))
      ((\x. if x IN U then x else ARB), (\x. if x IN U then x else ARB))` by
    (gen_tac >> qspecl_then [`U`,`U`,`U`] mp_tac fagt_10_4_c3_aux_spb >> simp[]) >>
  irule fagt_4_11_c10_aux_36 >>
  rpt conj_tac >> TRY (first_assum irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC >> NO_TAC) >>
  irule fagt_4_11_c10_aux_57 >>
  rpt conj_tac >>
  TRY (first_assum irule >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC >> NO_TAC) >>
  TRY (simp[fagt_8_6_def, egmor_comp_def, c1043_mor_def, mm_gr_def, FUN_EQ_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  SIMP_TAC (srw_ss()) [c1043_mor_def, mm_gr_def] >>
  TRY (irule fagt_10_4_c3_aux_spb2 >> ASM_REWRITE_TAC[] >> NO_TAC) >>
  first_assum (qspec_then `BIGUNION (IMAGE mm_D.carrier mm_SD)` mp_tac) >>
  SIMP_TAC (srw_ss()) []
QED
