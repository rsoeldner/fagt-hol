Theory agraph11_3c3

Ancestors algB_11on agraph11_3c0 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_9 algB_8 algB_7 algB_1 graph2_2b pred_set list

(* aux for 11.3-c3: injective pairing tagging elements with their sort; needs INFINITE univ(:'s) (ENCODING 5) *)
Definition tagp_def:
  tagp = (@p. pb_inj p) : 's # 's -> 's
End

(* aux for 11.3-c3: the sort of a tagged element *)
Definition tsrt_def:
  tsrt (a : 's) = FST (pb_dec tagp a)
End

(* aux for 11.3-c3: the untagged element *)
Definition telt_def:
  telt (a : 's) = SND (pb_dec tagp a)
End

(* aux for 11.3-c3: disjoint union of the carriers over the sorts in S *)
Definition tcar_def:
  tcar (S : 's set) (A : ('s, 'p, 's) alg) =
    {a | ?s x. a = tagp (s, x) /\ s IN S /\ x IN A.carrier s}
End

(* aux for 11.3-c3: the graph part of F^-1(A); src, tar from src^A, tar^A *)
Definition finv_G_def:
  finv_G (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg) =
    <| VG := tcar TG.VG A ;
       EG := tcar TG.EG A ;
       VD := tcar TG.VD A ;
       ENA := tcar TG.ENA A ;
       EEA := tcar TG.EEA A ;
       sourceG := (\a. tagp (TG.sourceG (tsrt a), A.opfn (INR (SrcG (tsrt a))) [telt a])) ;
       targetG := (\a. tagp (TG.targetG (tsrt a), A.opfn (INR (TarG (tsrt a))) [telt a])) ;
       sourceNA := (\a. tagp (TG.sourceNA (tsrt a), A.opfn (INR (SrcNA (tsrt a))) [telt a])) ;
       targetNA := (\a. tagp (TG.targetNA (tsrt a), A.opfn (INR (TarNA (tsrt a))) [telt a])) ;
       sourceEA := (\a. tagp (TG.sourceEA (tsrt a), A.opfn (INR (SrcEA (tsrt a))) [telt a])) ;
       targetEA := (\a. tagp (TG.targetEA (tsrt a), A.opfn (INR (TarEA (tsrt a))) [telt a])) |>
End

(* aux for 11.3-c3: carriers of the data algebra, A's data carriers tagged *)
Definition finv_Dcar_def:
  finv_Dcar (DSIG : ('o, 's) alg_sig) (A : ('s, 'o + 's agsig_op, 's) alg) s =
    if s IN DSIG.sorts then {a | ?x. a = tagp (s, x) /\ x IN A.carrier s} else EMPTY
End

(* aux for 11.3-c3: the data algebra D, A restricted to DSIG (tagged copy) *)
Definition finv_D_def:
  finv_D (DSIG : ('o, 's) alg_sig) (A : ('s, 'o + 's agsig_op, 's) alg) =
    <| carrier := finv_Dcar DSIG A ;
       opfn := \op args.
         if ?w s. op IN DSIG.ops (w, s) /\ LENGTH args = LENGTH w /\
                  !i. i < LENGTH w ==> EL i args IN finv_Dcar DSIG A (EL i w)
         then tagp ((@s. ?w. op IN DSIG.ops (w, s)), A.opfn (INL op) (MAP telt args))
         else ARB |>
End

(* aux for 11.3-c3: the typing sends an element to the sort of its carrier *)
Definition finv_t_def:
  finv_t (DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph)
         (A : ('s, 'o + 's agsig_op, 's) alg) =
    (<| fVG := (\a. if a IN tcar TG.VG A then tsrt a else ARB) ;
        fVD := (\a. if a IN tcar TG.VD A then tsrt a else ARB) ;
        fEG := (\a. if a IN tcar TG.EG A then tsrt a else ARB) ;
        fENA := (\a. if a IN tcar TG.ENA A then tsrt a else ARB) ;
        fEEA := (\a. if a IN tcar TG.EEA A then tsrt a else ARB) |>,
     (\s a. if a IN finv_Dcar DSIG A s then s else ARB))
End

(* aux for 11.3-c3 *)
Theorem fagt_11_3_c3_aux_tag:
  INFINITE univ(:'s) ==>
  !(s : 's) x s' x'. (tagp (s, x) = tagp (s', x') <=> s = s' /\ x = x') /\
    tsrt (tagp (s, x)) = s /\ telt (tagp (s, x)) = x
Proof
  strip_tac >>
  `pb_inj (tagp : 's # 's -> 's)` by
    (simp[tagp_def] >> SELECT_ELIM_TAC >> simp[] >> metis_tac[pb_exists_p]) >>
  rpt gen_tac >> simp[tsrt_def, telt_def, pb_dec_p] >>
  fs[pb_inj_def] >> metis_tac[pairTheory.PAIR_EQ]
QED

(* aux for 11.3-c3 *)
Theorem fagt_11_3_c3_aux_sel:
  !SIG op w s.
    wf_sig SIG /\ op IN SIG.ops (w,s) ==> (@s'. ?w'. op IN SIG.ops (w',s')) = s
Proof
  rpt strip_tac >> SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> CCONTR_TAC >> fs[fagt_B_1_def] >>
  `(w',x) <> (w,s)` by simp[] >>
  metis_tac[DISJOINT_ALT]
QED

(* aux for 11.3-c3: an operation symbol has one arity *)
Theorem fagt_11_3_c3_aux_uniq:
  !(SIG : ('s, 'o) alg_sig) op w s w' s'.
    wf_sig SIG /\ op IN SIG.ops (w,s) /\ op IN SIG.ops (w',s') ==>
    w' = w /\ s' = s /\ set w SUBSET SIG.sorts /\ s IN SIG.sorts
Proof
  rpt gen_tac >> strip_tac >> fs[fagt_B_1_def] >>
  `(w',s') = (w,s)` by (CCONTR_TAC >> fs[] >> metis_tac[DISJOINT_ALT]) >>
  fs[] >> CCONTR_TAC >> metis_tac[NOT_IN_EMPTY]
QED

(* aux for 11.3-c3: src_e and tar_e land in the carriers of their target sorts *)
Theorem fagt_11_3_c3_aux_g:
  !DSIG (TG : ('s, 's, 's, 's, 's) egraph) (A : ('s, 'o + 's agsig_op, 's) alg) e x.
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\ x IN A.carrier e ==>
    (e IN TG.EG ==> A.opfn (INR (SrcG e)) [x] IN A.carrier (TG.sourceG e)) /\
    (e IN TG.EG ==> A.opfn (INR (TarG e)) [x] IN A.carrier (TG.targetG e)) /\
    (e IN TG.ENA ==> A.opfn (INR (SrcNA e)) [x] IN A.carrier (TG.sourceNA e)) /\
    (e IN TG.ENA ==> A.opfn (INR (TarNA e)) [x] IN A.carrier (TG.targetNA e)) /\
    (e IN TG.EEA ==> A.opfn (INR (SrcEA e)) [x] IN A.carrier (TG.sourceEA e)) /\
    (e IN TG.EEA ==> A.opfn (INR (TarEA e)) [x] IN A.carrier (TG.targetEA e))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_alg _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
  rpt conj_tac >> strip_tac >> first_x_assum irule >> qexists_tac `[e]` >>
  simp[fagt_11_2_def, fagt_11_3_c0_aux_ops] >> rpt strip_tac >>
  `i = 0` by decide_tac >> simp[]
QED

(* aux for 11.3-c3: what the type graph gives *)
Theorem fagt_11_3_c3_aux_atg:
  !(DSIG : ('o, 's) alg_sig) Sd zc TG.
    is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) ==>
    wf_egraph TG /\ Sd SUBSET DSIG.sorts /\ TG.VD = Sd /\
    is_alg DSIG (final_alg_on zc DSIG)
Proof
  rpt gen_tac >> strip_tac >>
  fs[fagt_8_7_atg_def, fagt_8_4_def] >>
  `!s. s IN Sd ==> (final_alg_on zc DSIG).carrier s = {s}` by
    (rpt strip_tac >> `s IN DSIG.sorts` by fs[SUBSET_DEF] >> simp[final_alg_on_carrier]) >>
  fs[SUBSET_DEF] >>
  simp[EXTENSION, IN_BIGUNION, PULL_EXISTS] >> metis_tac[IN_SING]
QED

(* aux for 11.3-c3 *)
Theorem fagt_11_3_c3_aux_wf:
  !DSIG TG (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\
    wf_egraph TG /\ is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A ==>
    wf_egraph (finv_G TG A)
Proof
  rpt strip_tac >> drule_then assume_tac fagt_11_3_c3_aux_g >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  fs[fagt_8_1_def] >> simp[fagt_8_1_def, finv_G_def, tcar_def, PULL_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

(* aux for 11.3-c3 *)
Theorem fagt_11_3_c3_aux_alg:
  !(DSIG : ('o, 's) alg_sig) TG (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\
    wf_sig DSIG /\ is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A ==>
    is_alg DSIG (finv_D DSIG A)
Proof
  rpt strip_tac >> drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[fagt_B_7_def, finv_D_def] >> rpt conj_tac
  >- simp[finv_Dcar_def]
  >- (rpt strip_tac >>
      `set w SUBSET DSIG.sorts /\ s IN DSIG.sorts` by
        metis_tac[fagt_11_3_c3_aux_uniq] >>
      `(@s'. ?w'. op IN DSIG.ops (w',s')) = s` by
        metis_tac[fagt_11_3_c3_aux_sel] >>
      `!i. i < LENGTH w ==> telt (EL i args) IN A.carrier (EL i w)` by
        (rpt strip_tac >> `MEM (EL i w) w` by metis_tac[MEM_EL] >>
         `EL i args IN finv_Dcar DSIG A (EL i w)` by simp[] >>
         rfs[finv_Dcar_def, SUBSET_DEF] >> simp[]) >>
      `A.opfn (INL op) (MAP telt args) IN A.carrier s` by
        (qpat_x_assum `is_alg _ A`
           (strip_assume_tac o REWRITE_RULE [fagt_B_7_def]) >>
         first_x_assum irule >> qexists_tac `w` >>
         simp[fagt_11_2_def, dsig_lift_def, EL_MAP]) >>
      IF_CASES_TAC >- simp[finv_Dcar_def] >> metis_tac[])
  >> rpt strip_tac >> IF_CASES_TAC >> metis_tac[]
QED

(* aux for 11.3-c3: the arity of op is fixed by zc *)
Theorem fagt_11_3_c3_aux_zc:
  !(DSIG : ('o, 's) alg_sig) (zc : 's -> 's) op w s.
    wf_sig DSIG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\ op IN DSIG.ops (w,s) ==>
    !w2 s2. (op IN DSIG.ops (w2,s2) /\ w = MAP zc w2) <=> (w2 = w /\ s2 = s)
Proof
  rpt gen_tac >> strip_tac >>
  `set w SUBSET DSIG.sorts` by metis_tac[fagt_11_3_c3_aux_uniq] >>
  `MAP zc w = w` by
    (irule LIST_EQ >> rw[EL_MAP] >> `MEM (EL x w) w` by metis_tac[MEM_EL] >>
     metis_tac[SUBSET_DEF]) >>
  rpt gen_tac >> EQ_TAC
  >- (strip_tac >> metis_tac[fagt_11_3_c3_aux_uniq])
  >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp[]
QED

(* aux for 11.3-c3 *)
Theorem fagt_11_3_c3_aux_hom:
  !(DSIG : ('o, 's) alg_sig) zc TG (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\
    wf_sig DSIG /\ is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    is_alg DSIG (final_alg_on zc DSIG) ==>
    is_hom DSIG (finv_D DSIG A) (final_alg_on zc DSIG) (SND (finv_t DSIG TG A))
Proof
  rpt strip_tac >>
  `is_alg DSIG (finv_D DSIG A)` by (qspecl_then [`DSIG`,`TG`,`A`] mp_tac fagt_11_3_c3_aux_alg >> impl_tac >- simp[] >> simp[]) >>
  simp[fagt_B_8_def, finv_t_def] >> rpt conj_tac
  >- (rpt strip_tac >> fs[finv_D_def, finv_Dcar_def] >>
      Cases_on `s IN DSIG.sorts` >> fs[final_alg_on_carrier])
  >- simp[finv_D_def]
  >> rpt strip_tac >>
  `(finv_D DSIG A).opfn op args IN (finv_D DSIG A).carrier s` by
    (fs[fagt_B_7_def] >> metis_tac[]) >>
  fs[finv_D_def] >>
  `GENLIST (\i. if EL i args IN finv_Dcar DSIG A (EL i w) then EL i w else ARB)
     (LENGTH w) = w` by (irule LIST_EQ >> simp[]) >>
  `set w SUBSET DSIG.sorts /\ s IN DSIG.sorts` by metis_tac[fagt_11_3_c3_aux_uniq] >>
  `MAP zc w = w` by
    (irule LIST_EQ >> rw[EL_MAP] >> `MEM (EL x w) w` by metis_tac[MEM_EL] >>
     metis_tac[SUBSET_DEF]) >>
  `(@s'. ?w'. op IN DSIG.ops (w',s')) = s` by metis_tac[fagt_11_3_c3_aux_sel] >>
  `!w2 s2. (op IN DSIG.ops (w2,s2) /\ w = MAP zc w2) <=> (w2 = w /\ s2 = s)` by
    metis_tac[fagt_11_3_c3_aux_zc] >>
  simp[final_alg_on_def] >> rpt (IF_CASES_TAC >> fs[]) >> metis_tac[]
QED

(* aux for 11.3-c3: the typing agrees with fVD on tagged data *)
Theorem fagt_11_3_c3_aux_fvd:
  !(DSIG : ('o, 's) alg_sig) Sd (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg) s x.
    INFINITE univ(:'s) /\ TG.VD = Sd /\ s IN Sd /\ s IN DSIG.sorts /\
    x IN (finv_D DSIG A).carrier s ==>
    (FST (finv_t DSIG TG A)).fVD x = SND (finv_t DSIG TG A) s x
Proof
  rpt strip_tac >> fs[finv_D_def, finv_Dcar_def] >>
  `?x'. x = tagp (s,x') /\ x' IN A.carrier s` by
    (qpat_x_assum `x IN _` mp_tac >> rw[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >> BasicProvers.VAR_EQ_TAC >>
  `tagp (s,x') IN finv_Dcar DSIG A s` by (simp[finv_Dcar_def] >> metis_tac[]) >>
  `tagp (s,x') IN tcar TG.VD A` by (simp[tcar_def] >> metis_tac[]) >>
  `tagp (s,x') IN tcar Sd A` by metis_tac[] >>
  drule fagt_11_3_c3_aux_tag >> strip_tac >>
  simp[finv_t_def]
QED

(* aux for 11.3-c3: the typing is a morphism of the underlying graphs *)
Theorem fagt_11_3_c3_aux_egm:
  !(DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\ wf_egraph TG /\
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A ==>
    is_egmor (finv_G TG A) TG (FST (finv_t DSIG TG A))
Proof
  rpt strip_tac >>
  drule_then assume_tac fagt_11_3_c3_aux_tag >>
  `!e x. x IN A.carrier e ==>
     (e IN TG.EG ==> A.opfn (INR (SrcG e)) [x] IN A.carrier (TG.sourceG e)) /\
     (e IN TG.EG ==> A.opfn (INR (TarG e)) [x] IN A.carrier (TG.targetG e)) /\
     (e IN TG.ENA ==> A.opfn (INR (SrcNA e)) [x] IN A.carrier (TG.sourceNA e)) /\
     (e IN TG.ENA ==> A.opfn (INR (TarNA e)) [x] IN A.carrier (TG.targetNA e)) /\
     (e IN TG.EEA ==> A.opfn (INR (SrcEA e)) [x] IN A.carrier (TG.sourceEA e)) /\
     (e IN TG.EEA ==> A.opfn (INR (TarEA e)) [x] IN A.carrier (TG.targetEA e))` by
    metis_tac[fagt_11_3_c3_aux_g] >>
  fs[fagt_8_1_def] >>
  simp[fagt_8_1_egmor_def, finv_t_def, finv_G_def, tcar_def] >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> gvs[] >> rw[] >>
  TRY (qpat_x_assum `!s' x'. tagp _ = tagp _ ==> _` (mp_tac o SPECL [``s``, ``x``]) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* Claim 11.3-c3 p223 l3 | deps: Def 8.1, Def 8.4, Def 8.7, Def 11.1, Def 11.2, Def B.9, Claim 11.3-c0 | proof: book *)
Theorem fagt_11_3_c3:
  !(DSIG : ('o, 's) alg_sig) Sd (zc : 's -> 's) (TG : ('s, 's, 's, 's, 's) egraph)
   (A : ('s, 'o + 's agsig_op, 's) alg).
    INFINITE univ(:'s) /\
    wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    A IN (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj ==>
    is_typed_attr_graph DSIG Sd zc TG (finv_G TG A, finv_D DSIG A)
      (finv_t DSIG TG A)
Proof
  rpt gen_tac >> strip_tac >>
  `is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG)) A` by
    fs[fagt_11_2_cat_def, fagt_B_9_def] >>
  drule fagt_11_3_c3_aux_atg >> strip_tac >>
  pop_assum (mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `wf_egraph (finv_G TG A)` by (qspecl_then [`DSIG`,`TG`,`A`] mp_tac fagt_11_3_c3_aux_wf >> impl_tac >- simp[] >> simp[]) >>
  `is_alg DSIG (finv_D DSIG A)` by (qspecl_then [`DSIG`,`TG`,`A`] mp_tac fagt_11_3_c3_aux_alg >> impl_tac >- simp[] >> simp[]) >>
  `is_hom DSIG (finv_D DSIG A) (final_alg_on zc DSIG) (SND (finv_t DSIG TG A))` by
    metis_tac[fagt_11_3_c3_aux_hom] >>
  `!e x. x IN A.carrier e ==>
     (e IN TG.EG ==> A.opfn (INR (SrcG e)) [x] IN A.carrier (TG.sourceG e)) /\
     (e IN TG.EG ==> A.opfn (INR (TarG e)) [x] IN A.carrier (TG.targetG e)) /\
     (e IN TG.ENA ==> A.opfn (INR (SrcNA e)) [x] IN A.carrier (TG.sourceNA e)) /\
     (e IN TG.ENA ==> A.opfn (INR (TarNA e)) [x] IN A.carrier (TG.targetNA e)) /\
     (e IN TG.EEA ==> A.opfn (INR (SrcEA e)) [x] IN A.carrier (TG.sourceEA e)) /\
     (e IN TG.EEA ==> A.opfn (INR (TarEA e)) [x] IN A.carrier (TG.targetEA e))` by
    metis_tac[fagt_11_3_c3_aux_g] >>
  `!(s:'s) x (s':'s) (x':'s). (tagp (s,x) = tagp (s',x') <=> s = s' /\ x = x') /\
     tsrt (tagp (s,x)) = s /\ telt (tagp (s,x)) = x` by metis_tac[fagt_11_3_c3_aux_tag] >>
  `is_attr_graph DSIG Sd (finv_G TG A) (finv_D DSIG A)` by
    (simp[fagt_8_4_def] >> conj_tac
     >- (simp[EXTENSION, IN_BIGUNION, IN_IMAGE, PULL_EXISTS, finv_G_def,
              finv_D_def, tcar_def] >>
         gen_tac >> eq_tac >> rpt strip_tac
         >- (qexists_tac `finv_Dcar DSIG A s` >> qexists_tac `s` >>
             `s IN DSIG.sorts` by fs[SUBSET_DEF] >>
             simp[finv_Dcar_def])
         >> `x' IN DSIG.sorts` by fs[SUBSET_DEF] >>
         fs[finv_Dcar_def] >> metis_tac[])
     >> rw[finv_D_def, finv_Dcar_def, DISJOINT_DEF, EXTENSION] >>
        fs[SUBSET_DEF] >> metis_tac[]) >>
  `is_attr_graph DSIG Sd TG (final_alg_on zc DSIG)` by fs[fagt_8_7_atg_def] >>
  `!s x. s IN Sd /\ x IN (finv_D DSIG A).carrier s ==>
         (FST (finv_t DSIG TG A)).fVD x = SND (finv_t DSIG TG A) s x` by
    (rpt strip_tac >> irule fagt_11_3_c3_aux_fvd >>
     `Sd SUBSET DSIG.sorts /\ TG.VD = Sd` by metis_tac[] >>
     metis_tac[SUBSET_DEF]) >>
  `wf_egraph TG /\ TG.VD = Sd` by metis_tac[] >>
  simp[fagt_8_7_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  qspecl_then [`DSIG`,`TG`,`A`] mp_tac fagt_11_3_c3_aux_egm >> impl_tac >- simp[] >> simp[]
QED
