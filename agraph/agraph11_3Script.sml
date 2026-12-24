Theory agraph11_3

Ancestors agraph11_3c6 agraph11_3c5 agraph11_3c4 agraph11_3c3 agraph11_3c2 agraph11_3c1
  agraph11_3c0 agraph8_12 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_9
  algB_8 algB_7 algB_1 catA_4 catA_3 catA_1 pred_set list

(* aux for 11.3: F as a functor record *)
Definition ffun_def:
  ffun DSIG Sd zc TG =
    <| fobj := \P. if P IN (AGraphs_ATG DSIG Sd zc TG).obj then fobj DSIG TG P else ARB;
       fmor := \P Q M.
         if P IN (AGraphs_ATG DSIG Sd zc TG).obj /\ Q IN (AGraphs_ATG DSIG Sd zc TG).obj /\
            M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q
         then fmor TG M else ARB |>
End

(* aux for 11.3: F^-1 as a functor record *)
Definition gfun_def:
  gfun DSIG TG =
    <| fobj := \A. if A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj
                   then gobj DSIG TG A else ARB;
       fmor := \A B h.
         if A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
            B IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
            h IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B
         then gmor DSIG TG A B h else ARB |>
End

(* aux for 11.3: F sends objects to objects *)
Theorem fagt_11_3_aux_fobj:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph) P.
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    P IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
    fobj DSIG TG P IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj
Proof
  rpt strip_tac >>
  `?G D t. P = ((G,D),t)` by metis_tac[pairTheory.PAIR] >>
  gvs[] >>
  `is_typed_attr_graph DSIG Sd zc TG (G,D) t` by
    fs[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`, `G`, `D`, `t`] mp_tac fagt_11_3_c1 >>
  impl_tac >- (simp[DISJOINT_UNION_BOTH] >> metis_tac[DISJOINT_SYM]) >>
  simp[fobj_def]
QED

(* aux for 11.3: F^-1 sends objects to objects *)
Theorem fagt_11_3_aux_gobj:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph) A.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    gobj DSIG TG A IN (AGraphs_ATG DSIG Sd zc TG).obj
Proof
  rpt strip_tac >> drule_all fagt_11_3_c3 >>
  simp[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def, gobj_def]
QED

(* aux for 11.3: a slice of a category is a category *)
Theorem fagt_11_3_aux_slice:
  !C X. is_category C /\ X IN C.obj ==> is_category (slice_cat C X)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rewrite_tac[fagt_2_10_def] >> simp[fagt_A_5_def] >> rpt conj_tac >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* aux for 11.3: AGraphs_ATG is a zc category *)
Theorem fagt_11_3_aux_cat:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) ==> is_category (AGraphs_ATG DSIG Sd zc TG)
Proof
  rpt strip_tac >> simp[fagt_8_8_def] >> irule fagt_11_3_aux_slice >>
  fs[fagt_8_12_aux_cat, fagt_8_7_atg_def, fagt_8_6_def]
QED

(* aux for 11.3: composites stay in the hom-sets of AGraphs_ATG *)
Theorem fagt_11_3_aux_ccl:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph) P Q R N M.
    is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    P IN (AGraphs_ATG DSIG Sd zc TG).obj /\ Q IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    R IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    N IN (AGraphs_ATG DSIG Sd zc TG).hom Q R /\ M IN (AGraphs_ATG DSIG Sd zc TG).hom P Q ==>
    (AGraphs_ATG DSIG Sd zc TG).comp P Q R N M IN (AGraphs_ATG DSIG Sd zc TG).hom P R
Proof
  rpt strip_tac >> drule fagt_11_3_aux_cat >> impl_tac >- first_assum ACCEPT_TAC >>
  rewrite_tac[fagt_2_10_def] >>
  strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 11.3: composites stay in the hom-sets of AGSIG(ATG)-Alg *)
Theorem fagt_11_3_aux_acl:
  !(DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph) A B C g f.
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
    B IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
    C IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
    g IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom B C /\
    f IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A B ==>
    (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).comp A B C g f IN
    (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A C
Proof
  rpt strip_tac >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  first_x_assum irule >> asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 11.3: identities lie in the hom-sets of AGSIG(ATG)-Alg *)
Theorem fagt_11_3_aux_aid:
  !(DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph) A.
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).id A IN
    (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).hom A A
Proof
  rpt strip_tac >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  res_tac
QED

(* aux for 11.3: F is a functor *)
Theorem fagt_11_3_aux_ffun:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    is_functor (AGraphs_ATG DSIG Sd zc TG) (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))
      (ffun DSIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  `!P. P IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
       fobj DSIG TG P IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj` by
    metis_tac[fagt_11_3_aux_fobj] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule fagt_11_3_aux_cat >>
  disch_then (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rw[fagt_A_33_def, ffun_def] >> gvs[] >> rpt IF_CASES_TAC >> gvs[] >>
  imp_res_tac fagt_11_3_aux_ccl >> gvs[]
QED

(* aux for 11.3: F^-1 is a functor *)
Theorem fagt_11_3_aux_gfun:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) ==>
    is_functor (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)) (AGraphs_ATG DSIG Sd zc TG)
      (gfun DSIG TG)
Proof
  rpt gen_tac >> strip_tac >>
  `!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       gobj DSIG TG A IN (AGraphs_ATG DSIG Sd zc TG).obj` by
    metis_tac[fagt_11_3_aux_gobj] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `is_category (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG))` by
    simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  rw[fagt_A_33_def, gfun_def] >> gvs[] >> rpt IF_CASES_TAC >> gvs[] >>
  imp_res_tac fagt_11_3_aux_acl >> imp_res_tac fagt_11_3_aux_aid >> gvs[]
QED

(* Thm 11.3 p223 l3 | deps: Def 11.1, Def 11.2, Claim 11.3-c0, Claim 11.3-c2, Claim 11.3-c4, Claim 11.3-c5, Claim 11.3-c6, Def 8.8, Def A.47 | proof: own *)
Theorem fagt_11_3:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph).
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    is_attr_graph_sig (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG) /\
    is_well_structured (agsig_G TG : ('o + 's agsig_op, 's) alg_sig) (dsig_lift DSIG) /\
    fagt_A_47 (AGraphs_ATG DSIG Sd zc TG)
      (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG) :
         ('s -> 's -> 's, ('s, 'o + 's agsig_op, 's) alg) cat)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c0 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_aux_ffun >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_aux_gfun >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c5 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c6 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c2 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`DSIG`, `Sd`, `zc`, `TG`] mp_tac fagt_11_3_c4 >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `!P. P IN (AGraphs_ATG DSIG Sd zc TG).obj ==>
       fobj DSIG TG P IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj` by
    metis_tac[fagt_11_3_aux_fobj] >>
  `!A. A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
       gobj DSIG TG A IN (AGraphs_ATG DSIG Sd zc TG).obj` by
    metis_tac[fagt_11_3_aux_gobj] >>
  rewrite_tac[fagt_A_47_def] >>
  qexistsl_tac [`ffun DSIG Sd zc TG`, `gfun DSIG TG`,
    `\P. if P IN (AGraphs_ATG DSIG Sd zc TG).obj then gfa DSIG TG P else ARB`,
    `\A. if A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj
         then fbeta DSIG TG A else ARB`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- (rw[fagt_A_35_def, fun_comp_def, id_functor_def, ffun_def, gfun_def] >>
      metis_tac[fagt_A_9_def])
  >- (rw[fagt_A_35_def, fun_comp_def, id_functor_def, ffun_def, gfun_def] >>
      metis_tac[fagt_A_9_def])
  >- (rw[ffun_def, gfun_def] >> metis_tac[])
  >> rw[ffun_def, gfun_def] >> metis_tac[]
QED
