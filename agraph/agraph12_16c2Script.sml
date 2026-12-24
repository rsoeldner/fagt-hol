Theory agraph12_16c2

Ancestors agraph12_15 algB_1 pred_set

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
