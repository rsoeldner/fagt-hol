Theory agraph12_16c2

Ancestors agraph12_22a agraph12_15 agraph4_11c9 agraph4_11c8 agraph9_2 agraph9_1 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_16 algB_15 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 12.16-c2: finitely many assignments from a finite set into a finite set *)
Theorem fagt_12_16_c2_aux_1:
  !(X : 'a set). FINITE X ==> !(A : 'b set). FINITE A ==>
    FINITE {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}
Proof
  Induct_on `FINITE X` >> rpt strip_tac
  >- (`{f | (!x. x IN {} ==> f x IN A) /\ (!x. x NOTIN {} ==> f x = ARB)} =
       {(\x. ARB)}` by (simp[EXTENSION, FUN_EQ_THM] >> metis_tac[]) >>
      simp[])
  >- (first_x_assum drule >> strip_tac >>
      `FINITE (IMAGE (\(a,f). (e =+ a) f) (A CROSS
         {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}))`
        by (irule IMAGE_FINITE >> irule FINITE_CROSS >> metis_tac[]) >>
      irule SUBSET_FINITE_I >> qexists_tac `IMAGE (\(a,f). (e =+ a) f) (A CROSS {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)})` >> conj_tac >- first_assum ACCEPT_TAC >>
      rw[SUBSET_DEF] >> simp[PULL_EXISTS, pairTheory.EXISTS_PROD] >>
      qexistsl_tac [`x e`, `(e =+ ARB) x`] >>
      rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >>
      gvs[] >> metis_tac[])
QED

(* aux for 12.16-c2: part (i), finitely many homomorphisms out of a term algebra over finitely many variables *)
Theorem fagt_12_16_c2_aux_2:
  !(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) (A : ('a,'o,'s) alg).
    wf_sig SIG /\ FINITE {(s,x) | x IN X s} /\
    (!s. X s <> {} ==> FINITE (A.carrier s)) ==>
    FINITE {h | is_hom SIG (term_alg SIG X) A h}
Proof
  rpt strip_tac >>
  qabbrev_tac `Z = {(s,x) | x IN X s}` >>
  qabbrev_tac `B = ARB INSERT BIGUNION (IMAGE A.carrier (IMAGE FST Z))` >>
  `FINITE B` by
    (simp[Abbr `B`, PULL_EXISTS] >> simp[Abbr `Z`, PULL_EXISTS] >>
     rpt strip_tac >> first_x_assum irule >> simp[EXTENSION] >> metis_tac[]) >>
  `FINITE {f | (!z. z IN Z ==> f z IN B) /\ (!z. z NOTIN Z ==> f z = ARB)}` by
    (irule fagt_12_16_c2_aux_1 >> simp[]) >>
  `INJ (\h (s,x). if x IN X s then h s (TVar s x) else ARB)
       {h | is_hom SIG (term_alg SIG X) A h}
       {f | (!z. z IN Z ==> f z IN B) /\ (!z. z NOTIN Z ==> f z = ARB)}`
    suffices_by metis_tac[FINITE_INJ] >>
  simp[INJ_DEF] >> conj_tac
  >- (qx_gen_tac `h` >> rpt strip_tac >> PairCases_on `z` >> gvs[Abbr `Z`] >>
      Cases_on `TVar z0 z1 IN (term_alg SIG X).carrier z0`
      >- (simp[Abbr `B`, PULL_EXISTS] >> disj2_tac >>
          qexistsl_tac [`z0`,`z1`] >> fs[fagt_B_8_def])
      >- (`h z0 (TVar z0 z1) = ARB` by fs[fagt_B_8_def] >> simp[Abbr `B`]))
  >- (qx_genl_tac [`h1`,`h2`] >> rpt strip_tac >>
      `!s v. v IN X s ==> h1 s (TVar s v) = h2 s (TVar s v)` by
        (rpt strip_tac >>
         qpat_x_assum `_ = _` (fn th => mp_tac (Q.AP_THM (Q.AP_THM th `s`) `v`)) >>
         simp[]) >>
      `h1 = b16_bar SIG X A (\s v. h1 s (TVar s v)) /\
       h2 = b16_bar SIG X A (\s v. h1 s (TVar s v))` suffices_by metis_tac[] >>
      conj_tac >> irule fagt_B_16_aux_uniq >> simp[])
QED

(* aux for 12.16-c2: the same for an isomorphic copy of the term algebra *)
Theorem fagt_12_16_c2_aux_3:
  !(SIG : ('o,'s) alg_sig) (X : 's -> 'x set) (TX : ('b,'o,'s) alg) iX (A : ('a,'o,'s) alg).
    wf_sig SIG /\ is_hom SIG (term_alg SIG X) TX iX /\
    (!s. BIJ (iX s) ((term_alg SIG X).carrier s) (TX.carrier s)) /\
    FINITE {(s,x) | x IN X s} /\
    (!s. X s <> {} ==> FINITE (A.carrier s)) ==>
    FINITE {h | is_hom SIG TX A h}
Proof
  rpt strip_tac >>
  `FINITE {h | is_hom SIG (term_alg SIG X) A h}` by
    (irule fagt_12_16_c2_aux_2 >> simp[]) >>
  `INJ (\h s t. if t IN (term_alg SIG X).carrier s then h s (iX s t) else ARB)
       {h | is_hom SIG TX A h} {h | is_hom SIG (term_alg SIG X) A h}`
    suffices_by metis_tac[FINITE_INJ] >>
  simp[INJ_DEF] >> conj_tac
  >- (rpt strip_tac >> irule fagt_8_11_c1_aux_hom >> metis_tac[])
  >- (qx_genl_tac [`h1`,`h2`] >> rpt strip_tac >> simp[FUN_EQ_THM] >> qx_genl_tac [`s`,`b`] >>
      Cases_on `b IN TX.carrier s`
      >- (`?t. t IN (term_alg SIG X).carrier s /\ iX s t = b` by
            (qpat_x_assum `!s. BIJ _ _ _` (qspec_then `s` mp_tac) >>
             simp[BIJ_DEF, SURJ_DEF] >> metis_tac[]) >>
          qpat_x_assum `(\s t. _) = _` (mp_tac o SIMP_RULE std_ss [FUN_EQ_THM]) >>
          disch_then (qspecl_then [`s`,`t`] mp_tac) >> gvs[])
      >- fs[fagt_B_8_def])
QED
