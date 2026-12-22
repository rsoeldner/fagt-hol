Theory catA_43

Ancestors catA_4 catA_1 pred_set pair

(* aux for A.43 *)
Theorem fagt_A_43_aux_obj:
  (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj <=>
    a IN A.obj /\ b IN B.obj /\
    (!i. i IN Idx ==> p i IN C.hom (Fn.fobj a) (Gn.fobj b)) /\
    (!i. i NOTIN Idx ==> p i = ARB)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43 *)
Theorem fagt_A_43_aux_hom:
  (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom (a,b,p) (a',b',p') <=>
    (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    (a',b',p') IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    fa IN A.hom a a' /\ fb IN B.hom b b' /\
    !i. i IN Idx ==>
      C.comp (Fn.fobj a) (Gn.fobj b) (Gn.fobj b') (Gn.fmor b b' fb) (p i) =
      C.comp (Fn.fobj a) (Fn.fobj a') (Gn.fobj b') (p' i) (Fn.fmor a a' fa)
Proof
  simp[fagt_A_41_def] >> eq_tac >> rw[]
QED

(* aux for A.43 *)
Theorem fagt_A_43_aux_comp:
  (fagt_A_41 A B C Fn Gn Idx).comp (a,b,p) (a',b',p') (a'',b'',p'') (fa',fb') (fa,fb) =
  (A.comp a a' a'' fa' fa, B.comp b b' b'' fb' fb)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43 *)
Theorem fagt_A_43_aux_id:
  (fagt_A_41 A B C Fn Gn Idx).id (a,b,p) = (A.id a, B.id b)
Proof
  simp[fagt_A_41_def]
QED

(* aux for A.43 *)
Theorem fagt_A_43_aux_homcases:
  M IN (fagt_A_41 A B C Fn Gn Idx).hom X Y ==>
    ?a b p a' b' p' fa fb. X = (a,b,p) /\ Y = (a',b',p') /\ M = (fa,fb)
Proof
  simp[fagt_A_41_def] >> metis_tac[]
QED

(* aux for A.43: the inverse pair respects the C-components *)
Theorem fagt_A_43_aux_invcompat:
  !C P P' Q Q' fa fj gb gj p p'.
    is_category C /\ P IN C.obj /\ P' IN C.obj /\ Q IN C.obj /\ Q' IN C.obj /\
    fa IN C.hom P P' /\ fj IN C.hom P' P /\ gb IN C.hom Q Q' /\
    gj IN C.hom Q' Q /\ p IN C.hom P Q /\ p' IN C.hom P' Q' /\
    C.comp P' P P' fa fj = C.id P' /\ C.comp Q Q' Q gj gb = C.id Q /\
    C.comp P Q Q' gb p = C.comp P P' Q' p' fa ==>
    C.comp P' Q' Q gj p' = C.comp P' P Q p fj
Proof
  rpt strip_tac >>
  qpat_assum `is_category C` (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `C.comp P' Q' Q gj p' =
   C.comp P' Q' Q gj (C.comp P' P' Q' p' (C.comp P' P P' fa fj))`
    by metis_tac[] >>
  `C.comp P' P' Q' p' (C.comp P' P P' fa fj) =
   C.comp P' P Q' (C.comp P P' Q' p' fa) fj` by metis_tac[] >>
  `C.comp P Q' Q gj (C.comp P Q Q' gb p) =
   C.comp P Q Q (C.comp Q Q' Q gj gb) p` by metis_tac[] >>
  `C.comp P Q' Q gj (C.comp P Q Q' gb p) = p` by metis_tac[] >>
  `C.comp P' P Q (C.comp P Q' Q gj (C.comp P Q Q' gb p)) fj =
   C.comp P' Q' Q gj (C.comp P' P Q' (C.comp P Q Q' gb p) fj)`
    by metis_tac[] >>
  metis_tac[]
QED

(* Fact A.43 p350 l24 | deps: Def A.41, Def A.33, Def A.12, Def A.9 | proof: own *)
Theorem fagt_A_43:
  is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    (fa,fb) IN (fagt_A_41 A B C Fn Gn Idx).hom X Y ==>
    (mono A (FST X) (FST Y) fa /\ mono B (FST (SND X)) (FST (SND Y)) fb ==>
       mono (fagt_A_41 A B C Fn Gn Idx) X Y (fa,fb)) /\
    (epi A (FST X) (FST Y) fa /\ epi B (FST (SND X)) (FST (SND Y)) fb ==>
       epi (fagt_A_41 A B C Fn Gn Idx) X Y (fa,fb)) /\
    (iso A (FST X) (FST Y) fa /\ iso B (FST (SND X)) (FST (SND Y)) fb ==>
       iso (fagt_A_41 A B C Fn Gn Idx) X Y (fa,fb))
Proof
  strip_tac >> PairCases_on `X` >> PairCases_on `Y` >>
  rename [`(fa,fb) IN _.hom (a,b,p) (a',b',p')`] >>
  `(a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ (a',b',p') IN (fagt_A_41 A B C Fn Gn Idx).obj`
    by fs[fagt_A_43_aux_hom] >>
  rpt conj_tac >> strip_tac
  >- (simp[fagt_A_12_def] >> rpt strip_tac >>
      imp_res_tac fagt_A_43_aux_homcases >> rpt BasicProvers.VAR_EQ_TAC >>
      fs[fagt_A_43_aux_comp, fagt_A_43_aux_hom, fagt_A_43_aux_obj,
         fagt_A_12_def] >> metis_tac[])
  >- (simp[fagt_A_12_epi_def] >> rpt strip_tac >>
      imp_res_tac fagt_A_43_aux_homcases >> rpt BasicProvers.VAR_EQ_TAC >>
      fs[fagt_A_43_aux_comp, fagt_A_43_aux_hom, fagt_A_43_aux_obj,
         fagt_A_12_epi_def] >> metis_tac[]) >>
  fs[fagt_A_9_def] >>
  rename1 `jb IN B.hom b' b` >>
  qexists_tac `(j,jb)` >>
  simp[fagt_A_43_aux_comp, fagt_A_43_aux_id, fagt_A_43_aux_hom] >>
  rpt strip_tac >>
  fs[fagt_A_43_aux_hom, fagt_A_43_aux_obj] >>
  `Fn.fmor a a' fa IN C.hom (Fn.fobj a) (Fn.fobj a') /\
   Fn.fmor a' a j IN C.hom (Fn.fobj a') (Fn.fobj a) /\
   Gn.fmor b b' fb IN C.hom (Gn.fobj b) (Gn.fobj b') /\
   Gn.fmor b' b jb IN C.hom (Gn.fobj b') (Gn.fobj b) /\
   Fn.fobj a IN C.obj /\ Fn.fobj a' IN C.obj /\
   Gn.fobj b IN C.obj /\ Gn.fobj b' IN C.obj` by fs[fagt_A_33_def] >>
  `C.comp (Fn.fobj a') (Fn.fobj a) (Fn.fobj a') (Fn.fmor a a' fa) (Fn.fmor a' a j) =
   C.id (Fn.fobj a')` by (fs[fagt_A_33_def] >> metis_tac[]) >>
  `C.comp (Gn.fobj b) (Gn.fobj b') (Gn.fobj b) (Gn.fmor b' b jb) (Gn.fmor b b' fb) =
   C.id (Gn.fobj b)` by (fs[fagt_A_33_def] >> metis_tac[]) >>
  irule fagt_A_43_aux_invcompat >> simp[] >>
  qexistsl_tac [`Fn.fmor a a' fa`,`Gn.fmor b b' fb`] >> simp[]
QED
