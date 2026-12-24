Theory agraph11_3c4

Ancestors agraph11_3c3 agraph11_3c0 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set list

(* aux for 11.3-c4: f_G of G(h), h on each tagged element of a graph sort *)
Definition ginv_G_def:
  ginv_G (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg)
         (h : 's -> 's -> 's) =
    <| fVG := (\a. if a IN tcar TG.VG A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB) ;
       fVD := (\a. if a IN tcar TG.VD A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB) ;
       fEG := (\a. if a IN tcar TG.EG A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB) ;
       fENA := (\a. if a IN tcar TG.ENA A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB) ;
       fEEA := (\a. if a IN tcar TG.EEA A then tagp (tsrt a, h (tsrt a) (telt a)) else ARB) |>
End

(* aux for 11.3-c4: f_D of G(h), h restricted to DSIG *)
Definition ginv_D_def:
  ginv_D (DSIG : ('o, 's) alg_sig) (A : ('s, 'o + 's agsig_op, 's) alg)
         (h : 's -> 's -> 's) =
    \s a. if a IN finv_Dcar DSIG A s then tagp (s, h s (telt a)) else ARB
End

(* aux for 11.3-c4: G on objects, the typed attributed graph of 11.3-c3 *)
Definition gobj_def:
  gobj DSIG TG A = ((finv_G TG A, finv_D DSIG A), finv_t DSIG TG A)
End

(* aux for 11.3-c4: G on morphisms, as a morphism of the slice AGraphs_ATG *)
Definition gmor_def:
  gmor DSIG TG A B h =
    (gobj DSIG TG A, ((ginv_G TG A h, ginv_D DSIG A h), gobj DSIG TG B))
End

(* aux for 11.3-c4: a homomorphism commutes with the graph operations *)
Theorem fagt_11_3_c4_aux_un:
  !DSIG (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg) B h e x.
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG)) A B h /\ x IN A.carrier e ==>
    (e IN TG.EG ==> h (TG.sourceG e) (A.opfn (INR (SrcG e)) [x]) = B.opfn (INR (SrcG e)) [h e x]) /\
    (e IN TG.EG ==> h (TG.targetG e) (A.opfn (INR (TarG e)) [x]) = B.opfn (INR (TarG e)) [h e x]) /\
    (e IN TG.ENA ==> h (TG.sourceNA e) (A.opfn (INR (SrcNA e)) [x]) = B.opfn (INR (SrcNA e)) [h e x]) /\
    (e IN TG.ENA ==> h (TG.targetNA e) (A.opfn (INR (TarNA e)) [x]) = B.opfn (INR (TarNA e)) [h e x]) /\
    (e IN TG.EEA ==> h (TG.sourceEA e) (A.opfn (INR (SrcEA e)) [x]) = B.opfn (INR (SrcEA e)) [h e x]) /\
    (e IN TG.EEA ==> h (TG.targetEA e) (A.opfn (INR (TarEA e)) [x]) = B.opfn (INR (TarEA e)) [h e x])
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
  rpt conj_tac >> strip_tac >> first_x_assum (qspec_then `[e]` mp_tac) >>
  simp[fagt_11_2_def, fagt_11_3_c0_aux_ops] >>
  disch_then (qspec_then `[x]` mp_tac) >>
  simp[] >> impl_tac >> TRY (rpt strip_tac >> `i = 0` by decide_tac >> simp[]) >>
  simp[GENLIST_1]
QED

(* aux for 11.3-c4: f_G of G(h) is a graph morphism *)
Theorem fagt_11_3_c4_aux_egmor:
  !DSIG (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg) B h.
    INFINITE univ(:'s) /\ wf_egraph TG /\
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG)) A B h ==>
    is_egmor (finv_G TG A) (finv_G TG B) (ginv_G TG A h)
Proof
  rpt strip_tac >>
  `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
   is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) B /\
   !s x. x IN A.carrier s ==> h s x IN B.carrier s` by fs[fagt_B_8_def] >>
  drule_then assume_tac fagt_11_3_c4_aux_un >>
  qspecl_then [`DSIG`, `TG`, `A`] assume_tac fagt_11_3_c3_aux_g >>
  qspecl_then [`DSIG`, `TG`, `B`] assume_tac fagt_11_3_c3_aux_g >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  fs[fagt_8_1_def] >>
  simp[fagt_8_1_egmor_def, ginv_G_def, finv_G_def, tcar_def, PULL_EXISTS] >>
  rpt strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 11.3-c4: f_D of G(h) is a DSIG-homomorphism *)
Theorem fagt_11_3_c4_aux_hom:
  !(DSIG : ('o, 's) alg_sig) TG (A : ('s, 'o + 's agsig_op, 's) alg) B h.
    INFINITE univ(:'s) /\ wf_sig DSIG /\
    is_hom (agsig_union (agsig_G TG) (dsig_lift DSIG)) A B h ==>
    is_hom DSIG (finv_D DSIG A) (finv_D DSIG B) (ginv_D DSIG A h)
Proof
  rpt strip_tac >>
  `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
   is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) B` by fs[fagt_B_8_def] >>
  `is_alg DSIG (finv_D DSIG A) /\ is_alg DSIG (finv_D DSIG B)` by
    metis_tac[fagt_11_3_c3_aux_alg] >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[fagt_B_8_def] >> rpt conj_tac
  >- (simp[finv_D_def, ginv_D_def, finv_Dcar_def] >> rw[] >> fs[] >>
      fs[fagt_B_8_def])
  >- simp[finv_D_def, ginv_D_def]
  >> rpt strip_tac >>
  `set w SUBSET DSIG.sorts /\ s IN DSIG.sorts` by
    metis_tac[fagt_11_3_c3_aux_uniq] >>
  `(@s'. ?w'. op IN DSIG.ops (w',s')) = s` by
    metis_tac[fagt_11_3_c3_aux_sel] >>
  `!i. i < LENGTH w ==> ?y. EL i args = tagp (EL i w, y) /\ y IN A.carrier (EL i w)` by
    (rpt strip_tac >> `MEM (EL i w) w` by metis_tac[MEM_EL] >>
     `EL i args IN finv_Dcar DSIG A (EL i w)` by fs[finv_D_def] >>
     rfs[finv_Dcar_def, SUBSET_DEF] >> metis_tac[]) >>
  `!i. i < LENGTH w ==> telt (EL i args) IN A.carrier (EL i w)` by metis_tac[] >>
  `!i. i < LENGTH w ==>
       ginv_D DSIG A h (EL i w) (EL i args) =
       tagp (EL i w, h (EL i w) (telt (EL i args))) /\
       h (EL i w) (telt (EL i args)) IN B.carrier (EL i w)` by
    (rpt strip_tac >> `MEM (EL i w) w` by metis_tac[MEM_EL] >>
     fs[SUBSET_DEF, fagt_B_8_def] >>
     simp[ginv_D_def, finv_Dcar_def] >> metis_tac[]) >>
  `A.opfn (INL op) (MAP telt args) IN A.carrier s` by
    (qpat_x_assum `is_alg _ A` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
     first_x_assum irule >> qexists_tac `w` >>
     simp[fagt_11_2_def, dsig_lift_def, EL_MAP]) >>
  `h s (A.opfn (INL op) (MAP telt args)) =
   B.opfn (INL op) (GENLIST (\i. h (EL i w) (telt (EL i args))) (LENGTH w))` by
    (qpat_x_assum `is_hom _ A B h` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
     first_x_assum (qspecl_then [`w`, `s`, `INL op`, `MAP telt args`] mp_tac) >>
     simp[fagt_11_2_def, dsig_lift_def, EL_MAP] >> strip_tac >> simp[] >>
     AP_TERM_TAC >> simp[GENLIST_FUN_EQ, EL_MAP]) >>
  `MAP telt (GENLIST (\i. ginv_D DSIG A h (EL i w) (EL i args)) (LENGTH w)) =
   GENLIST (\i. h (EL i w) (telt (EL i args))) (LENGTH w)` by
    (irule LIST_EQ >> simp[EL_MAP]) >>
  `(finv_D DSIG A).opfn op args = tagp (s, A.opfn (INL op) (MAP telt args))` by
    (simp[finv_D_def] >> IF_CASES_TAC >> fs[finv_D_def] >> metis_tac[]) >>
  `(finv_D DSIG B).opfn op
     (GENLIST (\i. ginv_D DSIG A h (EL i w) (EL i args)) (LENGTH w)) =
   tagp (s, B.opfn (INL op) (GENLIST (\i. h (EL i w) (telt (EL i args))) (LENGTH w)))` by
    (`!i. i < LENGTH w ==>
          ginv_D DSIG A h (EL i w) (EL i args) IN finv_Dcar DSIG B (EL i w)` by
       (rpt strip_tac >> `MEM (EL i w) w` by metis_tac[MEM_EL] >>
        `EL i w IN DSIG.sorts` by fs[SUBSET_DEF] >>
        simp[finv_Dcar_def] >> metis_tac[]) >>
     simp[finv_D_def] >> IF_CASES_TAC >- simp[] >>
     pop_assum mp_tac >> simp_tac std_ss [] >>
     disch_then (qspecl_then [`w`, `s`] mp_tac) >>
     asm_simp_tac (srw_ss()) [] >>
     disch_then (qx_choose_then `i` strip_assume_tac) >>
     qpat_x_assum `!i. i < LENGTH w ==> ginv_D _ _ _ _ _ IN _`
       (qspec_then `i` mp_tac) >>
     qpat_x_assum `_ NOTIN _` mp_tac >>
     asm_simp_tac (srw_ss()) [EL_GENLIST]) >>
  `tagp (s, A.opfn (INL op) (MAP telt args)) IN finv_Dcar DSIG A s` by
    (simp[finv_Dcar_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> simp[ginv_D_def] >> metis_tac[]
QED

(* Claim 11.3-c4 p223 l3 | deps: Def 8.8, Def B.9, Claim 11.3-c3 | proof: book *)
Theorem fagt_11_3_c4:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) ==>
    (!A B h. h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B ==>
       gmor DSIG TG A B h IN (AGraphs_ATG DSIG Sd zc TG).hom
                               (gobj DSIG TG A) (gobj DSIG TG B)) /\
    (!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       gmor DSIG TG A A ((AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).id A) =
       (AGraphs_ATG DSIG Sd zc TG).id (gobj DSIG TG A)) /\
    (!A B C h k.
       h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B /\
       k IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom B C ==>
       gmor DSIG TG A C ((AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).comp A B C k h) =
       (AGraphs_ATG DSIG Sd zc TG).comp (gobj DSIG TG A) (gobj DSIG TG B)
         (gobj DSIG TG C) (gmor DSIG TG B C k) (gmor DSIG TG A B h))
Proof
  rpt gen_tac >> strip_tac >>
  `!(s:'s) x (s':'s) (x':'s). (tagp (s,x) = tagp (s',x') <=> s = s' /\ x = x') /\
     tsrt (tagp (s,x)) = s /\ telt (tagp (s,x)) = x` by metis_tac[fagt_11_3_c3_aux_tag] >>
  qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac fagt_11_3_c3_aux_atg >> impl_tac >- simp[] >>
  strip_tac >>
  `!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       is_typed_attr_graph DSIG Sd zc TG (finv_G TG A, finv_D DSIG A)
         (finv_t DSIG TG A)` by metis_tac[fagt_11_3_c3] >>
  fs[fagt_11_2_cat_def, fagt_B_9_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
       is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) B /\
       !s x. x IN A.carrier s ==> h s x IN B.carrier s` by fs[fagt_B_8_def] >>
      `is_typed_attr_graph DSIG Sd zc TG (finv_G TG A, finv_D DSIG A) (finv_t DSIG TG A) /\
       is_typed_attr_graph DSIG Sd zc TG (finv_G TG B, finv_D DSIG B) (finv_t DSIG TG B)` by
        metis_tac[] >>
      `is_egmor (finv_G TG A) (finv_G TG B) (ginv_G TG A h)` by
        metis_tac[fagt_11_3_c4_aux_egmor] >>
      `is_hom DSIG (finv_D DSIG A) (finv_D DSIG B) (ginv_D DSIG A h)` by
        metis_tac[fagt_11_3_c4_aux_hom] >>
      fs[fagt_8_7_def, fagt_8_6_def] >>
      simp[fagt_8_8_def, fagt_A_5_def, gmor_def, gobj_def, fagt_8_6_def] >>
      conj_tac
      >- (fs[fagt_8_4_mor_def] >>
          simp[finv_D_def, finv_Dcar_def, ginv_G_def, ginv_D_def, finv_G_def,
               tcar_def, PULL_EXISTS, fagt_11_3_c3_aux_tag] >>
          rw[] >> gvs[] >>
  rpt (qpat_x_assum `_ IN if _ then _ else _` mp_tac) >> rw[] >> gvs[] >>
  metis_tac[])
      >> simp[egmor_comp_def, finv_t_def, ginv_G_def, ginv_D_def, finv_G_def,
              finv_D_def, tcar_def, finv_Dcar_def, FUN_EQ_THM, PULL_EXISTS, fagt_11_3_c3_aux_tag] >>
         rw[] >> gvs[] >>
  rpt (qpat_x_assum `_ IN if _ then _ else _` mp_tac) >> rw[] >> gvs[] >>
  metis_tac[])
  >- (rpt strip_tac >>
      simp[fagt_8_8_def, fagt_A_5_def, gmor_def, gobj_def, fagt_8_6_def,
           egmor_id_def, ginv_G_def, ginv_D_def, finv_G_def, finv_D_def,
           tcar_def, finv_Dcar_def, FUN_EQ_THM, PULL_EXISTS, fagt_11_3_c3_aux_tag] >>
      rw[] >> gvs[] >>
  rpt (qpat_x_assum `_ IN if _ then _ else _` mp_tac) >> rw[] >> gvs[] >>
  metis_tac[])
  >> rpt strip_tac >>
  `!s x. x IN A.carrier s ==> h s x IN B.carrier s` by fs[fagt_B_8_def] >>
  simp[fagt_8_8_def, fagt_A_5_def, gmor_def, gobj_def, fagt_8_6_def,
       egmor_comp_def, ginv_G_def, ginv_D_def, finv_G_def, finv_D_def,
       tcar_def, finv_Dcar_def, FUN_EQ_THM, PULL_EXISTS, fagt_11_3_c3_aux_tag] >>
  rw[] >> gvs[] >>
  rpt (qpat_x_assum `_ IN if _ then _ else _` mp_tac) >> rw[] >> gvs[] >>
  metis_tac[]
QED
