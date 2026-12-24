Theory case13_24b

Ancestors algB_11on case13_24a agraph8_12 catA_1 graph2_2 case13_20 case13_17 case13_16 agraph9_8 graph2_2 agraph8_11c1 case13_13 case13_24u1 case13_23 case13_12 case13_12u1 case13_11 case13_10 case13_9 case13_8 case13_4 case13_1 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 algB_7 relation pred_set

(* aux for 13.24: the homomorphism into the final algebra *)
Definition fagt_13_24_aux_fin_def:
  f1324_fin zc D = (\s x. if x IN D.carrier s then zc s else ARB)
End

(* aux for 13.24: a homomorphism into the final algebra is f1324_fin zc *)
Theorem fagt_13_24_aux_9:
  !SIG zc D h. is_hom SIG D (final_alg_on zc SIG) h ==> h = f1324_fin zc D
Proof
  rw[fagt_B_8_def, fagt_13_24_aux_fin_def, FUN_EQ_THM] >>
  Cases_on `x' IN D.carrier x` >> simp[] >>
  `x IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
  first_x_assum drule >> simp[final_alg_on_carrier]
QED

(* aux for 13.24: f1324_fin zc is a homomorphism when the final algebra is an algebra *)
Theorem fagt_13_24_aux_10:
  !SIG zc D. is_alg SIG D /\ is_alg SIG (final_alg_on zc SIG) ==>
          is_hom SIG D (final_alg_on zc SIG) (f1324_fin zc D)
Proof
  rw[fagt_B_8_def, fagt_13_24_aux_fin_def]
  >- (`s IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      simp[final_alg_on_carrier])
  >- (`!i. i < LENGTH w ==> EL i w IN SIG.sorts` by
        (rpt strip_tac >> spose_not_then assume_tac >> res_tac >>
         fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      `D.opfn op args IN D.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      `GENLIST (\i. if EL i args IN D.carrier (EL i w) then zc (EL i w) else ARB) (LENGTH w) = MAP zc w` by
        (irule listTheory.LIST_EQ >> simp[listTheory.EL_MAP]) >>
      simp[] >>
      `(final_alg_on zc SIG).opfn op (MAP zc w) IN (final_alg_on zc SIG).carrier s` by
        (qpat_x_assum `is_alg SIG (final_alg_on zc SIG)` mp_tac >>
         simp[fagt_B_7_def] >> strip_tac >> first_x_assum irule >>
         qexists_tac `w` >> simp[listTheory.EL_MAP, final_alg_on_carrier]) >>
      `s IN SIG.sorts` by (spose_not_then assume_tac >> fs[fagt_B_7_def] >> metis_tac[NOT_IN_EMPTY]) >>
      metis_tac[final_alg_on_carrier, IN_SING])
QED

(* aux for 13.24: the lift of a clan morphism is a typing over the closure, and the only one *)
Theorem fagt_13_24_aux_11:
  !SIG Sd zc TG Ig A G D ty.
    is_clan_morphism SIG Sd zc TG Ig A G D ty /\
    (!v. v NOTIN G.VG ==> ty.fVG v = ARB) /\
    (!v. v NOTIN G.VD ==> ty.fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> ty.fEG e = ARB) /\
    (!e. e NOTIN G.ENA ==> ty.fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> ty.fEEA e = ARB) ==>
    is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
      (FST (atgi_lift SIG Sd zc TG Ig A G D ty)) (SND (atgi_lift SIG Sd zc TG Ig A G D ty)) /\
    egmor_comp G (FST (fagt_13_9 zc SIG)) (FST (atgi_lift SIG Sd zc TG Ig A G D ty)) = ty /\
    (!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG) (FST f) (SND f) /\
         egmor_comp G (FST (fagt_13_9 zc SIG)) (FST f) = ty ==>
         f = atgi_lift SIG Sd zc TG Ig A G D ty)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg SIG D /\ is_alg SIG (final_alg_on zc SIG)` by
    fs[fagt_13_8_def, fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def] >>
  `is_hom SIG D (final_alg_on zc SIG) (f1324_fin zc D)` by metis_tac[fagt_13_24_aux_10] >>
  `!s x. x NOTIN D.carrier s ==> f1324_fin zc D s x = ARB` by simp[fagt_13_24_aux_fin_def] >>
  drule_all fagt_13_12 >> simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  `!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG) (FST f) (SND f) /\
       egmor_comp G (FST (fagt_13_9 zc SIG)) (FST f) = ty ==>
       (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
       (!s x. x IN D.carrier s ==> SND (fagt_13_9 zc SIG) s (SND f s x) = f1324_fin zc D s x)` by
    (gen_tac >> strip_tac >>
     `SND f' = f1324_fin zc D` by (irule fagt_13_24_aux_9 >> fs[fagt_8_4_mor_def] >> metis_tac[]) >>
     `!s x. x IN D.carrier s ==> zc s IN (final_alg_on zc SIG).carrier s` by
       (rpt strip_tac >> qpat_x_assum `is_hom _ _ _ (f1324_fin zc D)` mp_tac >>
        simp[fagt_B_8_def, fagt_13_24_aux_fin_def] >> metis_tac[]) >>
     rw[fagt_13_24_aux_fin_def, fagt_13_9_def] >> metis_tac[]) >>
  `is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
     (FST (atgi_lift SIG Sd zc TG Ig A G D ty)) (SND (atgi_lift SIG Sd zc TG Ig A G D ty)) /\
   (!s x. x NOTIN D.carrier s ==> SND (atgi_lift SIG Sd zc TG Ig A G D ty) s x = ARB) /\
   egmor_comp G (FST (fagt_13_9 zc SIG)) (FST (atgi_lift SIG Sd zc TG Ig A G D ty)) = ty` by
    (rewrite_tac[fagt_13_24_u1_lift_def] >> SELECT_ELIM_TAC >> simp[] >>
     qexists_tac `f` >> simp[]) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED

(* aux for 13.24: a typing that is ARB off the carriers (ENCODING.md point 2) *)
Definition fagt_13_24_aux_ext_def:
  f1324_ext G ty <=>
    (!v. v NOTIN G.VG ==> ty.fVG v = ARB) /\ (!v. v NOTIN G.VD ==> ty.fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> ty.fEG e = ARB) /\ (!e. e NOTIN G.ENA ==> ty.fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> ty.fEEA e = ARB)
End

(* aux for 13.24: a composite typing is ARB off the carriers *)
Theorem fagt_13_24_aux_12:
  !G ty f. f1324_ext G (egmor_comp G ty f)
Proof
  simp[fagt_13_24_aux_ext_def, egmor_comp_def]
QED

(* aux for 13.24: composition of typings is associative along a morphism *)
Theorem fagt_13_24_aux_16:
  !X Y u g f.
    is_egmor X Y f ==>
    egmor_comp X u (egmor_comp X g f) = egmor_comp X (egmor_comp Y u g) f
Proof
  rw[fagt_8_1_egmor_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 13.24: u_ATG after a typing over the closure *)
Definition fagt_13_24_aux_U_def:
  f1324_U zc SIG X t = egmor_comp X (FST (fagt_13_9 zc SIG)) (FST t)
End

(* aux for 13.24: a typing over the closure after a morphism of AGraphs *)
Definition fagt_13_24_aux_comp_def:
  f1324_comp X t f =
    (egmor_comp (FST X) (FST t) (FST f),
     (\s x. if x IN (SND X).carrier s then SND t s (SND f s x) else ARB))
End

(* aux for 13.24: a typing of an attributed graph over the closure of ATGI *)
Definition fagt_13_24_aux_bty_def:
  f1324_bty SIG Sd zc TG Ig X t <=>
    is_attr_gmor SIG Sd (FST X) (SND X) (abstract_closure Ig TG) (final_alg_on zc SIG)
      (FST t) (SND t)
End

(* aux for 13.24: u_ATG after a typing over the closure is a clan morphism *)
Theorem fagt_13_24_aux_13:
  !SIG Sd zc TG Ig A' X t.
    is_atgi SIG Sd zc TG Ig A' /\ f1324_bty SIG Sd zc TG Ig X t ==>
    is_clan_morphism SIG Sd zc TG Ig A' (FST X) (SND X) (f1324_U zc SIG (FST X) t)
Proof
  rw[fagt_13_24_aux_bty_def, fagt_13_24_aux_U_def] >>
  `is_attr_graph SIG Sd (FST X) (SND X)` by fs[fagt_8_4_mor_def] >>
  `wf_egraph (FST X)` by fs[fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN (SND X).carrier s ==> d IN (FST X).VD` by
    (fs[fagt_8_4_def] >> rw[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  `!s d. s IN Sd /\ d IN (SND X).carrier s ==> (FST t).fVD d = zc s` by
    (rpt strip_tac >>
     `SND t s d IN (final_alg_on zc SIG).carrier s /\ (FST t).fVD d = SND t s d` by
       (fs[fagt_8_4_mor_def, fagt_B_8_def] >> metis_tac[]) >>
     `s IN SIG.sorts` by (fs[fagt_8_4_def, SUBSET_DEF] >> metis_tac[]) >>
     gvs[final_alg_on_carrier]) >>
  fs[fagt_8_1_def] >>
  `is_egmor (FST X) (abstract_closure Ig TG) (FST t)` by fs[fagt_8_4_mor_def] >>
  pop_assum mp_tac >>
  simp[fagt_8_1_egmor_def, fagt_13_4_def] >> strip_tac >>
  simp[fagt_13_8_def, fagt_13_9_def, egmor_comp_def] >>
  rpt conj_tac >> rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

(* aux for 13.24: a typing over the closure is the lift of its clan morphism *)
Theorem fagt_13_24_aux_14:
  !SIG Sd zc TG Ig A' X t.
    is_atgi SIG Sd zc TG Ig A' /\ f1324_bty SIG Sd zc TG Ig X t ==>
    atgi_lift SIG Sd zc TG Ig A' (FST X) (SND X) (f1324_U zc SIG (FST X) t) = t
Proof
  rpt strip_tac >> drule_all fagt_13_24_aux_13 >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A'`,`FST X`,`SND X`,`f1324_U zc SIG (FST X) t`]
    mp_tac fagt_13_24_aux_11 >>
  impl_tac >- simp[fagt_13_24_aux_U_def, egmor_comp_def] >> strip_tac >>
  first_x_assum (qspec_then `t` mp_tac) >>
  fs[fagt_13_24_aux_bty_def, fagt_13_24_aux_U_def]
QED

(* aux for 13.24: the lift of a clan morphism is a typing over the closure, with u_ATG its inverse *)
Theorem fagt_13_24_aux_15:
  !SIG Sd zc TG Ig A' X ty.
    is_clan_morphism SIG Sd zc TG Ig A' (FST X) (SND X) ty /\ f1324_ext (FST X) ty ==>
    f1324_bty SIG Sd zc TG Ig X (atgi_lift SIG Sd zc TG Ig A' (FST X) (SND X) ty) /\
    f1324_U zc SIG (FST X) (atgi_lift SIG Sd zc TG Ig A' (FST X) (SND X) ty) = ty
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A'`,`FST X`,`SND X`,`ty`] mp_tac fagt_13_24_aux_11 >>
  impl_tac >- fs[fagt_13_24_aux_ext_def] >>
  simp[fagt_13_24_aux_bty_def, fagt_13_24_aux_U_def]
QED

(* aux for 13.24: a typing over the closure after a morphism is a typing over the closure *)
Theorem fagt_13_24_aux_17:
  !SIG Sd zc TG Ig X Y f t.
    f IN (AGraphs SIG Sd).hom X Y /\ f1324_bty SIG Sd zc TG Ig Y t ==>
    f1324_bty SIG Sd zc TG Ig X (f1324_comp X t f)
Proof
  rw[fagt_13_24_aux_bty_def, fagt_13_24_aux_comp_def, fagt_8_6_def] >>
  fs[fagt_8_4_mor_def] >>
  `!s x. x IN (SND X).carrier s ==> SND f s x IN (SND Y).carrier s` by fs[fagt_B_8_def] >>
  `!s d. s IN Sd /\ d IN (SND X).carrier s ==> d IN (FST X).VD` by
    (fs[fagt_8_4_def] >> rw[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  `wf_egraph (FST X)` by fs[fagt_8_4_def] >>
  rpt conj_tac
  >- (fs[fagt_8_1_def] >> fs[fagt_8_1_egmor_def, egmor_comp_def])
  >- (irule fagt_8_11_c1_aux_hom >> metis_tac[])
  >- (rw[egmor_comp_def] >> metis_tac[])
QED

(* aux for 13.24: u_ATG commutes with composition *)
Theorem fagt_13_24_aux_18:
  !SIG Sd X Y f t.
    f IN (AGraphs SIG Sd).hom X Y ==>
    f1324_U zc SIG (FST X) (f1324_comp X t f) =
    egmor_comp (FST X) (f1324_U zc SIG (FST Y) t) (FST f)
Proof
  rw[fagt_13_24_aux_U_def, fagt_13_24_aux_comp_def, fagt_8_6_def] >>
  irule fagt_13_24_aux_16 >> fs[fagt_8_4_mor_def]
QED

(* aux for 13.24: lifting commutes with composition, by the uniqueness of Thm 13.12 *)
Theorem fagt_13_24_aux_19:
  !SIG Sd zc TG Ig A' X Y f ty.
    f IN (AGraphs SIG Sd).hom X Y /\
    is_clan_morphism SIG Sd zc TG Ig A' (FST Y) (SND Y) ty /\ f1324_ext (FST Y) ty ==>
    f1324_comp X (atgi_lift SIG Sd zc TG Ig A' (FST Y) (SND Y) ty) f =
    atgi_lift SIG Sd zc TG Ig A' (FST X) (SND X) (egmor_comp (FST X) ty (FST f))
Proof
  rpt gen_tac >> strip_tac >>
  `is_atgi SIG Sd zc TG Ig A'` by fs[fagt_13_8_def] >>
  drule_all fagt_13_24_aux_15 >> strip_tac >>
  drule_all fagt_13_24_aux_17 >> strip_tac >>
  qabbrev_tac `lt = atgi_lift SIG Sd zc TG Ig A' (FST Y) (SND Y) ty` >>
  `atgi_lift SIG Sd zc TG Ig A' (FST X) (SND X) (f1324_U zc SIG (FST X) (f1324_comp X lt f)) =
   f1324_comp X lt f` by (irule fagt_13_24_aux_14 >> simp[]) >>
  `f1324_U zc SIG (FST X) (f1324_comp X lt f) = egmor_comp (FST X) (f1324_U zc SIG (FST Y) lt) (FST f)` by
    (irule fagt_13_24_aux_18 >> metis_tac[]) >>
  metis_tac[]
QED

(* aux for 13.24: the lift of a clan morphism cut down to the carriers *)
Definition fagt_13_24_aux_L_def:
  f1324_L SIG Sd zc TG Ig A X ty =
    atgi_lift SIG Sd zc TG Ig A (FST X) (SND X)
      (egmor_comp (FST X) ty (egmor_id (FST X)))
End

(* aux for 13.24: P-bar, the lifts of the productions of P-hat whose typings are ARB off the carriers *)
Definition fagt_13_24_aux_Pbar_def:
  f1324_Pbar SIG Sd zc TG Ig A P =
    {q | ?L Kg R l r tys NAC tL tK tR NACbar.
       q = ((L,Kg,R,l,r),
            (atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL,
             atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK,
             atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR),
            {(N,DN,n,atgi_lift SIG Sd zc TG Ig A N DN tN) |
               (N,DN,n,tN) IN NACbar /\ f1324_ext N tN}) /\
       ((L,Kg,R,l,r,tys,NAC),(tL,tK,tR),NACbar) IN atgi_phat SIG Sd zc TG Ig A P /\
       f1324_ext (FST L) tL /\ f1324_ext (FST Kg) tK /\ f1324_ext (FST R) tR}
End

(* aux for 13.24: a direct transformation of GG-bar, a double pushout of graphs typed over the closure, with NACs *)
Definition fagt_13_24_aux_bstep_def:
  atgi_bar_step SIG Sd zc TG Ig Mp Pbar (G,tG) (H,tH) <=>
    ?L Kg R l r tL tK tR NACb m D k l' r' m' tD.
      ((L,Kg,R,l,r),(tL,tK,tR),NACb) IN Pbar /\
      gluing_condition_AGraphs SIG Sd L Kg R G l r m /\
      is_pushout (AGraphs SIG Sd) (Kg,L,D,G) (l,k) (l',m) /\
      is_pushout (AGraphs SIG Sd) (Kg,R,D,H) (r,k) (r',m') /\
      f1324_bty SIG Sd zc TG Ig G tG /\ f1324_bty SIG Sd zc TG Ig H tH /\
      f1324_comp L tG m = tL /\ f1324_comp D tG l' = tD /\
      f1324_comp Kg tD k = tK /\ f1324_comp D tH r' = tD /\
      f1324_comp R tH m' = tR /\
      (!N DN n tN o'.
         (N,DN,n,tN) IN NACb /\ o' IN Mp /\
         o' IN (AGraphs SIG Sd).hom (N,DN) G /\
         (AGraphs SIG Sd).comp L (N,DN) G o' n = m /\
         f1324_comp (N,DN) tG o' = tN ==> F)
End

(* aux for 13.24: the language of GG-bar *)
Definition fagt_13_24_aux_blang_def:
  atgi_bar_language SIG Sd zc TG Ig Mp G tG Pbar =
    {(H,tH) | RTC (atgi_bar_step SIG Sd zc TG Ig Mp Pbar) (G,tG) (H,tH)}
End

(* aux for 13.24: membership in P-bar *)
Theorem fagt_13_24_aux_20:
  !SIG Sd zc TG Ig A P L Kg R l r tys NAC tL tK tR NACbar.
    ((L,Kg,R,l,r,tys,NAC),(tL,tK,tR),NACbar) IN atgi_phat SIG Sd zc TG Ig A P /\
    f1324_ext (FST L) tL /\ f1324_ext (FST Kg) tK /\ f1324_ext (FST R) tR ==>
    ((L,Kg,R,l,r),
     (atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL,
      atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK,
      atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR),
     {(N,DN,n,atgi_lift SIG Sd zc TG Ig A N DN tN) |
        (N,DN,n,tN) IN NACbar /\ f1324_ext N tN}) IN f1324_Pbar SIG Sd zc TG Ig A P
Proof
  rw[fagt_13_24_aux_Pbar_def] >> metis_tac[]
QED

(* aux for 13.24: a member of P-bar comes from P-hat *)
Theorem fagt_13_24_aux_21:
  !SIG Sd zc TG Ig A P L Kg R l r tLb tKb tRb NACb.
    ((L,Kg,R,l,r),(tLb,tKb,tRb),NACb) IN f1324_Pbar SIG Sd zc TG Ig A P ==>
    ?tys NAC tL tK tR NACbar.
      tLb = atgi_lift SIG Sd zc TG Ig A (FST L) (SND L) tL /\
      tKb = atgi_lift SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK /\
      tRb = atgi_lift SIG Sd zc TG Ig A (FST R) (SND R) tR /\
      NACb = {(N,DN,n,atgi_lift SIG Sd zc TG Ig A N DN tN) |
                (N,DN,n,tN) IN NACbar /\ f1324_ext N tN} /\
      ((L,Kg,R,l,r,tys,NAC),(tL,tK,tR),NACbar) IN atgi_phat SIG Sd zc TG Ig A P /\
      f1324_ext (FST L) tL /\ f1324_ext (FST Kg) tK /\ f1324_ext (FST R) tR
Proof
  rw[fagt_13_24_aux_Pbar_def] >> metis_tac[]
QED

(* aux for 13.24: the typings of a production of P-hat are concrete clan morphisms *)
Theorem fagt_13_24_aux_22:
  !SIG Sd zc TG Ig A P L Kg R l r tys NAC tL tK tR NACbar.
    ((L,Kg,R,l,r,tys,NAC),(tL,tK,tR),NACbar) IN atgi_phat SIG Sd zc TG Ig A P ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST L) (SND L) tL /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST Kg) (SND Kg) tK /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST R) (SND R) tR /\
    (!N DN n tN. (N,DN,n,tN) IN NACbar ==>
                 is_concrete_clan_morphism SIG Sd zc TG Ig A N DN tN)
Proof
  rpt gen_tac >>
  PairCases_on `L` >> PairCases_on `Kg` >> PairCases_on `R` >>
  PairCases_on `l` >> PairCases_on `r` >>
  simp[fagt_13_24_u1_def, fagt_13_16_concrete] >> strip_tac >> simp[] >>
  rpt gen_tac >> PairCases_on `n` >> metis_tac[]
QED

(* aux for 13.24: cutting a clan morphism down to the carriers *)
Theorem fagt_13_24_aux_23:
  !SIG Sd zc TG Ig A X ty.
    is_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X) ty ==>
    is_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X)
      (egmor_comp (FST X) ty (egmor_id (FST X))) /\
    (f1324_ext (FST X) ty ==> egmor_comp (FST X) ty (egmor_id (FST X)) = ty)
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (`X IN (AGraphs SIG Sd).obj` by fs[fagt_13_8_def, fagt_8_6_def] >>
      `(AGraphs SIG Sd).id X IN (AGraphs SIG Sd).hom X X` by
        simp[REWRITE_RULE [fagt_2_10_def] fagt_8_12_aux_cat] >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`FST X`,`SND X`,`FST X`,`SND X`,
                   `(AGraphs SIG Sd).id X`,`ty`] mp_tac fagt_13_11 >>
      simp[] >> simp[fagt_8_6_def])
  >- (rw[fagt_13_24_aux_ext_def, egmor_comp_def, egmor_id_def,
         egmor_component_equality, FUN_EQ_THM] >> rw[])
QED

(* aux for 13.24: the cut-down lift is a typing over the closure and commutes with composition *)
Theorem fagt_13_24_aux_24:
  !SIG Sd zc TG Ig A Y ty.
    is_clan_morphism SIG Sd zc TG Ig A (FST Y) (SND Y) ty ==>
    f1324_bty SIG Sd zc TG Ig Y (f1324_L SIG Sd zc TG Ig A Y ty) /\
    (f1324_ext (FST Y) ty ==>
     f1324_L SIG Sd zc TG Ig A Y ty = atgi_lift SIG Sd zc TG Ig A (FST Y) (SND Y) ty) /\
    (!X f. f IN (AGraphs SIG Sd).hom X Y ==>
           f1324_comp X (f1324_L SIG Sd zc TG Ig A Y ty) f =
           atgi_lift SIG Sd zc TG Ig A (FST X) (SND X) (egmor_comp (FST X) ty (FST f)))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_13_24_aux_23 >> strip_tac >>
  rewrite_tac[fagt_13_24_aux_L_def] >>
  `f1324_ext (FST Y) (egmor_comp (FST Y) ty (egmor_id (FST Y)))` by
    simp[fagt_13_24_aux_12] >>
  rpt conj_tac
  >- metis_tac[fagt_13_24_aux_15]
  >- (strip_tac >> fs[])
  >- (rpt strip_tac >>
      drule_all fagt_13_24_aux_19 >> disch_then SUBST1_TAC >>
      AP_TERM_TAC >>
      `is_egmor (FST X) (FST Y) (FST f)` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
      pop_assum mp_tac >>
      rw[fagt_8_1_egmor_def, egmor_comp_def, egmor_id_def,
         egmor_component_equality, FUN_EQ_THM] >> rw[])
QED
