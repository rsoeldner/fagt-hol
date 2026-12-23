Theory case13_24a

Ancestors case13_24 case13_24u1 case13_23 case13_12 case13_12u1 case13_11 case13_10 case13_9 case13_8 case13_4 case13_1 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 relation pred_set

(* aux for 13.24: the homomorphism into the final algebra *)
Definition fagt_13_24_aux_fin_def:
  f1324_fin D = (\s x. if x IN D.carrier s then s else ARB)
End

(* aux for 13.24: a homomorphism into the final algebra is f1324_fin *)
Theorem fagt_13_24_aux_9:
  !SIG D h. is_hom SIG D (final_alg SIG) h ==> h = f1324_fin D
Proof
  rw[fagt_B_8_def, fagt_13_24_aux_fin_def, FUN_EQ_THM] >>
  Cases_on `x' IN D.carrier x` >> simp[] >>
  `x IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
  first_x_assum drule >> simp[fagt_B_11_def]
QED

(* aux for 13.24: f1324_fin is a homomorphism when the final algebra is an algebra *)
Theorem fagt_13_24_aux_10:
  !SIG D. is_alg SIG D /\ is_alg SIG (final_alg SIG) ==>
          is_hom SIG D (final_alg SIG) (f1324_fin D)
Proof
  rw[fagt_B_8_def, fagt_13_24_aux_fin_def]
  >- (`s IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      simp[fagt_B_11_def])
  >- (`!i. i < LENGTH w ==> EL i w IN SIG.sorts` by
        (rpt strip_tac >> spose_not_then assume_tac >> res_tac >>
         fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      `D.opfn op args IN D.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      `GENLIST (\i. if EL i args IN D.carrier (EL i w) then EL i w else ARB) (LENGTH w) = w` by
        (irule listTheory.LIST_EQ >> simp[]) >>
      simp[] >>
      `(final_alg SIG).opfn op w IN (final_alg SIG).carrier s` by
        (qpat_x_assum `is_alg SIG (final_alg SIG)` mp_tac >>
         simp[fagt_B_7_def] >> strip_tac >> first_x_assum irule >>
         qexists_tac `w` >> simp[fagt_B_11_def]) >>
      `s IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      fs[fagt_B_11_def])
QED

(* aux for 13.24: the lift of a clan morphism is a typing over the closure, and the only one *)
Theorem fagt_13_24_aux_11:
  !SIG Sd TG Ig A G D ty.
    is_clan_morphism SIG Sd TG Ig A G D ty /\
    (!v. v NOTIN G.VG ==> ty.fVG v = ARB) /\
    (!v. v NOTIN G.VD ==> ty.fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> ty.fEG e = ARB) /\
    (!e. e NOTIN G.ENA ==> ty.fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> ty.fEEA e = ARB) ==>
    is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg SIG)
      (FST (atgi_lift SIG Sd TG Ig A G D ty)) (SND (atgi_lift SIG Sd TG Ig A G D ty)) /\
    egmor_comp G (FST (fagt_13_9 SIG)) (FST (atgi_lift SIG Sd TG Ig A G D ty)) = ty /\
    (!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg SIG) (FST f) (SND f) /\
         egmor_comp G (FST (fagt_13_9 SIG)) (FST f) = ty ==>
         f = atgi_lift SIG Sd TG Ig A G D ty)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG D /\ is_alg SIG (final_alg SIG)` by
    fs[fagt_13_8_def, fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def] >>
  `is_hom SIG D (final_alg SIG) (f1324_fin D)` by metis_tac[fagt_13_24_aux_10] >>
  `!s x. x NOTIN D.carrier s ==> f1324_fin D s x = ARB` by simp[fagt_13_24_aux_fin_def] >>
  drule_all fagt_13_12 >> simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  `!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg SIG) (FST f) (SND f) /\
       egmor_comp G (FST (fagt_13_9 SIG)) (FST f) = ty ==>
       (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
       (!s x. x IN D.carrier s ==> SND (fagt_13_9 SIG) s (SND f s x) = f1324_fin D s x)` by
    (gen_tac >> strip_tac >>
     `SND f' = f1324_fin D` by (irule fagt_13_24_aux_9 >> fs[fagt_8_4_mor_def] >> metis_tac[]) >>
     `!s x. x IN D.carrier s ==> s IN (final_alg SIG).carrier s` by
       (rpt strip_tac >> qpat_x_assum `is_hom _ _ _ (f1324_fin D)` mp_tac >>
        simp[fagt_B_8_def, fagt_13_24_aux_fin_def] >> metis_tac[]) >>
     rw[fagt_13_24_aux_fin_def, fagt_13_9_def] >> metis_tac[]) >>
  `is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg SIG)
     (FST (atgi_lift SIG Sd TG Ig A G D ty)) (SND (atgi_lift SIG Sd TG Ig A G D ty)) /\
   (!s x. x NOTIN D.carrier s ==> SND (atgi_lift SIG Sd TG Ig A G D ty) s x = ARB) /\
   egmor_comp G (FST (fagt_13_9 SIG)) (FST (atgi_lift SIG Sd TG Ig A G D ty)) = ty` by
    (rewrite_tac[fagt_13_24_u1_lift_def] >> SELECT_ELIM_TAC >> simp[] >>
     qexists_tac `f` >> simp[]) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED
