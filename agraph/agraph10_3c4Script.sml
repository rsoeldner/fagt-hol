Theory agraph10_3c4

Ancestors algB_8 algB_7 algB_1 pred_set list rich_list pair

(* membership of a pair in the pullback carrier of sort s *)
Definition pb_in_def:
  pb_in A B fD gD s p <=>
    FST p IN A.carrier s /\ SND p IN B.carrier s /\ fD s (FST p) = gD s (SND p)
End

(* Constr 10.3-c4 p209 l17 | deps: Def 8.4, Def B.7, Def B.8 | proof: own *)
Definition fagt_10_3_c4_def:
  fagt_10_3_c4 SIG A B fD gD =
    <| carrier := (\s. {p | pb_in A B fD gD s p}) ;
       opfn := (\op args.
         if (?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                   (!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)))
         then (A.opfn op (MAP FST args), B.opfn op (MAP SND args)) else ARB) |>
End

Definition pb_alg_proj1_def:
  pb_alg_proj1 SIG A B fD gD =
    (\s p. if pb_in A B fD gD s p then FST p else ARB)
End

Definition pb_alg_proj2_def:
  pb_alg_proj2 SIG A B fD gD =
    (\s p. if pb_in A B fD gD s p then SND p else ARB)
End

(* aux for 10.3-c4 *)
Theorem fagt_10_3_c4_aux_opfn:
  op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)) ==>
  (fagt_10_3_c4 SIG A B fD gD).opfn op args =
  (A.opfn op (MAP FST args), B.opfn op (MAP SND args))
Proof
  strip_tac >> simp[fagt_10_3_c4_def] >> rw[] >> metis_tac[]
QED

(* aux for 10.3-c4 *)
Theorem fagt_10_3_c4_aux_args:
  LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)) ==>
  LENGTH (MAP FST args) = LENGTH w /\ LENGTH (MAP SND args) = LENGTH w /\
  (!i. i < LENGTH w ==> EL i (MAP FST args) IN A.carrier (EL i w)) /\
  (!i. i < LENGTH w ==> EL i (MAP SND args) IN B.carrier (EL i w)) /\
  (!i. i < LENGTH w ==> fD (EL i w) (EL i (MAP FST args)) = gD (EL i w) (EL i (MAP SND args)))
Proof
  strip_tac >> simp[] >> rpt conj_tac >> rpt strip_tac >>
  first_x_assum drule >> simp[EL_MAP, pb_in_def]
QED

(* Constr 10.3-c4 p209 l17 | deps: Def 8.4, Def B.7, Def B.8 | proof: own *)
Theorem fagt_10_3_c4:
  is_hom SIG A C fD /\ is_hom SIG B C gD ==>
  is_alg SIG (fagt_10_3_c4 SIG A B fD gD) /\
  is_hom SIG (fagt_10_3_c4 SIG A B fD gD) A (pb_alg_proj1 SIG A B fD gD) /\
  is_hom SIG (fagt_10_3_c4 SIG A B fD gD) B (pb_alg_proj2 SIG A B fD gD)
Proof
  strip_tac >>
  `is_alg SIG A /\ is_alg SIG B` by fs[fagt_B_8_def] >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
     (!i. i < LENGTH w ==> EL i args IN A.carrier (EL i w)) ==>
     fD s (A.opfn op args) = C.opfn op (GENLIST (\i. fD (EL i w) (EL i args)) (LENGTH w))` by
    fs[fagt_B_8_def] >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
     (!i. i < LENGTH w ==> EL i args IN B.carrier (EL i w)) ==>
     gD s (B.opfn op args) = C.opfn op (GENLIST (\i. gD (EL i w) (EL i args)) (LENGTH w))` by
    fs[fagt_B_8_def] >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
     (!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)) ==>
     pb_in A B fD gD s (A.opfn op (MAP FST args), B.opfn op (MAP SND args))` by
    (rpt strip_tac >>
     `LENGTH (MAP FST args) = LENGTH w /\ LENGTH (MAP SND args) = LENGTH w /\
      (!i. i < LENGTH w ==> EL i (MAP FST args) IN A.carrier (EL i w)) /\
      (!i. i < LENGTH w ==> EL i (MAP SND args) IN B.carrier (EL i w)) /\
      (!i. i < LENGTH w ==> fD (EL i w) (EL i (MAP FST args)) = gD (EL i w) (EL i (MAP SND args)))`
       by metis_tac[fagt_10_3_c4_aux_args] >>
     `fD s (A.opfn op (MAP FST args)) =
      C.opfn op (GENLIST (\i. fD (EL i w) (EL i (MAP FST args))) (LENGTH w))` by
       (first_x_assum (qspecl_then [`w`,`s`,`op`,`MAP FST args`] mp_tac) >>
        simp[] >> disch_then irule >> simp[]) >>
     `gD s (B.opfn op (MAP SND args)) =
      C.opfn op (GENLIST (\i. gD (EL i w) (EL i (MAP SND args))) (LENGTH w))` by
       (qpat_x_assum `!w s op args. _ ==> gD _ _ = _`
          (qspecl_then [`w`,`s`,`op`,`MAP SND args`] mp_tac) >>
        simp[] >> disch_then irule >> simp[]) >>
     `GENLIST (\i. fD (EL i w) (EL i (MAP FST args))) (LENGTH w) =
      GENLIST (\i. gD (EL i w) (EL i (MAP SND args))) (LENGTH w)` by
       (irule listTheory.GENLIST_CONG >> rpt strip_tac >> simp[]) >>
     `A.opfn op (MAP FST args) IN A.carrier s` by
       (qpat_x_assum `is_alg SIG A` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
        first_x_assum (qspecl_then [`w`,`s`,`op`,`MAP FST args`] mp_tac) >> simp[]) >>
     `B.opfn op (MAP SND args) IN B.carrier s` by
       (qpat_x_assum `is_alg SIG B` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
        first_x_assum (qspecl_then [`w`,`s`,`op`,`MAP SND args`] mp_tac) >> simp[]) >>
     simp[pb_in_def] >> metis_tac[]) >>
  `is_alg SIG (fagt_10_3_c4 SIG A B fD gD)` by
    (simp[fagt_B_7_def] >> rpt conj_tac
     >- (rpt strip_tac >> `A.carrier s = {}` by fs[fagt_B_7_def] >>
         simp[fagt_10_3_c4_def, EXTENSION, pb_in_def])
     >- (rpt strip_tac >>
         `!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)` by
           (rpt strip_tac >> first_x_assum drule >> simp[fagt_10_3_c4_def]) >>
         `(fagt_10_3_c4 SIG A B fD gD).opfn op args =
          (A.opfn op (MAP FST args), B.opfn op (MAP SND args))` by
           metis_tac[fagt_10_3_c4_aux_opfn] >>
         pop_assum SUBST1_TAC >>
         `pb_in A B fD gD s (A.opfn op (MAP FST args), B.opfn op (MAP SND args))` by
           metis_tac[] >>
         simp[fagt_10_3_c4_def])
     >- (rpt strip_tac >> simp[fagt_10_3_c4_def] >> rw[] >>
         rename1 `op IN SIG.ops (w1,s1)` >>
         first_x_assum (qspecl_then [`w1`,`s1`] mp_tac) >> simp[] >>
         strip_tac >>
         first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
         fs[fagt_10_3_c4_def])) >>
  `!s x. x IN (fagt_10_3_c4 SIG A B fD gD).carrier s <=> pb_in A B fD gD s x` by
    simp[fagt_10_3_c4_def] >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
     (!i. i < LENGTH w ==> EL i args IN (fagt_10_3_c4 SIG A B fD gD).carrier (EL i w)) ==> T` by simp[] >>
  simp[] >> conj_tac >> simp[fagt_B_8_def] >>
  rpt conj_tac >> rpt strip_tac >>
  TRY (fs[pb_in_def, pb_alg_proj1_def, pb_alg_proj2_def] >> NO_TAC) >>
  TRY (rw[pb_alg_proj1_def, pb_alg_proj2_def] >> fs[pb_in_def] >> NO_TAC) >>
  `!i. i < LENGTH w ==> pb_in A B fD gD (EL i w) (EL i args)` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `(fagt_10_3_c4 SIG A B fD gD).opfn op args =
   (A.opfn op (MAP FST args), B.opfn op (MAP SND args))` by
    metis_tac[fagt_10_3_c4_aux_opfn] >>
  `pb_in A B fD gD s (A.opfn op (MAP FST args), B.opfn op (MAP SND args))` by
    metis_tac[] >>
  `GENLIST (\i. pb_alg_proj1 SIG A B fD gD (EL i w) (EL i args)) (LENGTH w) = MAP FST args` by
    (irule listTheory.LIST_EQ >> simp[listTheory.EL_MAP] >>
     rpt strip_tac >> simp[pb_alg_proj1_def]) >>
  `GENLIST (\i. pb_alg_proj2 SIG A B fD gD (EL i w) (EL i args)) (LENGTH w) = MAP SND args` by
    (irule listTheory.LIST_EQ >> simp[listTheory.EL_MAP] >>
     rpt strip_tac >> simp[pb_alg_proj2_def]) >>
  gvs[pb_alg_proj1_def, pb_alg_proj2_def]
QED
