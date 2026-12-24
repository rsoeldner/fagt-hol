Theory case13_12

Ancestors algB_11on case13_12u1 case13_10 case13_9 case13_8 case13_4 case13_1 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11 algB_8 pred_set

(* Thm 13.12 p268 l29 | deps: Constr 13.12-u1, Def 13.8, Def 13.9, Def 13.4, Fact 13.10, Fact 13.11, Def 8.4, Def 8.6, Def 13.1 | proof: own *)
Theorem fagt_13_12:
  !SIG Sd zc TG Ig A G D ty tyD.
    is_clan_morphism SIG Sd zc TG Ig A G D ty /\
    is_hom SIG D (final_alg_on zc SIG) tyD /\
    (!v. v NOTIN G.VG ==> ty.fVG v = ARB) /\
    (!v. v NOTIN G.VD ==> ty.fVD v = ARB) /\
    (!e. e NOTIN G.EG ==> ty.fEG e = ARB) /\
    (!e. e NOTIN G.ENA ==> ty.fENA e = ARB) /\
    (!e. e NOTIN G.EEA ==> ty.fEEA e = ARB) /\
    (!s x. x NOTIN D.carrier s ==> tyD s x = ARB) ==>
    ?!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
                      (FST f) (SND f) /\
         (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
         egmor_comp G (FST (fagt_13_9 zc SIG)) (FST f) = ty /\
         (!s x. x IN D.carrier s ==> SND (fagt_13_9 zc SIG) s (SND f s x) = tyD s x)
Proof
  rpt strip_tac >>
  `is_atgi SIG Sd zc TG Ig A /\ is_attr_graph SIG Sd G D` by fs[fagt_13_8_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A (abstract_closure Ig TG) (final_alg_on zc SIG)
     (FST (fagt_13_9 zc SIG))` by metis_tac[fagt_13_10] >>
  `is_attr_graph SIG Sd (abstract_closure Ig TG) (final_alg_on zc SIG)` by
    fs[fagt_13_8_def] >>
  `wf_egraph G` by fs[fagt_8_4_def] >>
  `is_alg SIG D` by fs[fagt_8_4_def] >>
  pop_assum kall_tac >>
  fs[fagt_8_1_def] >>
  simp[EXISTS_UNIQUE_THM] >>
  conj_tac
  >- (qexists_tac `(FST (fagt_13_12_u1 G ty tyD), tyD)` >>
      simp[fagt_13_12_u1_def] >>
      `!s x. x IN D.carrier s ==> tyD s x IN (final_alg_on zc SIG).carrier s` by
        fs[fagt_B_8_def] >>
      `!s x. s IN Sd /\ x IN D.carrier s ==> ty.fVD x = zc s` by
        fs[fagt_13_8_def] >>
      `Sd SUBSET SIG.sorts` by fs[fagt_8_4_def] >>
      `!s x. s IN Sd /\ x IN D.carrier s ==> tyD s x = zc s` by
        (rpt strip_tac >>
         `s IN SIG.sorts` by metis_tac[pred_setTheory.SUBSET_DEF] >>
         `tyD s x IN (final_alg_on zc SIG).carrier s` by metis_tac[] >>
         `(final_alg_on zc SIG).carrier s = {zc s}` by simp[final_alg_on_carrier] >>
         fs[]) >>
      `wf_egraph TG` by fs[fagt_13_1_def, fagt_8_7_atg_def, fagt_8_4_def] >>
      `!e. e IN G.EEA ==> TG.sourceEA (ty.fEEA e) IN TG.EG` by
        (rw[] >> fs[fagt_13_8_def] >> metis_tac[]) >>
      `!e. e IN G.EG ==> ty.fVG (G.sourceG e) IN clan Ig (TG.sourceG (ty.fEG e))` by
        fs[fagt_13_8_def] >>
      `!e. e IN G.EG ==> ty.fVG (G.targetG e) IN clan Ig (TG.targetG (ty.fEG e))` by
        fs[fagt_13_8_def] >>
      `!e. e IN G.EEA ==> ty.fEG (G.sourceEA e) = TG.sourceEA (ty.fEEA e)` by
        fs[fagt_13_8_def] >>
      `!e. e IN G.EEA ==> ty.fVG (G.sourceG (G.sourceEA e)) IN
          clan Ig (TG.sourceG (TG.sourceEA (ty.fEEA e)))` by
        metis_tac[] >>
      `!e. e IN G.EEA ==> ty.fVG (G.targetG (G.sourceEA e)) IN
          clan Ig (TG.targetG (TG.sourceEA (ty.fEEA e)))` by
        metis_tac[] >>
      conj_tac
      >- (simp[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_13_4_def] >>
          rpt conj_tac >> rw[] >>
          qpat_x_assum `is_clan_morphism _ _ _ _ _ _ G D ty` (strip_assume_tac o REWRITE_RULE [fagt_13_8_def]) >>
          gvs[fagt_13_9_def] >> metis_tac[])
      >- (rpt conj_tac >>
          FIRST [
            (rw[] >> metis_tac[] >> NO_TAC),
            (simp[fagt_13_9_def, egmor_comp_def, fagt_13_12_u1_def] >>
             Cases_on `ty` >> fs[] >>
             simp[egmor_component_equality, FUN_EQ_THM] >>
             rpt conj_tac >> rw[] >> metis_tac[] >> NO_TAC),
            (rw[] >> simp[fagt_13_9_def, fagt_13_12_u1_def] >> metis_tac[])
          ]))
  >- (rpt strip_tac >>
      `!f. is_attr_gmor SIG Sd G D (abstract_closure Ig TG) (final_alg_on zc SIG)
             (FST f) (SND f) /\
           (!s x. x NOTIN D.carrier s ==> SND f s x = ARB) /\
           egmor_comp G (FST (fagt_13_9 zc SIG)) (FST f) = ty /\
           (!s x. x IN D.carrier s ==> SND (fagt_13_9 zc SIG) s (SND f s x) = tyD s x)
         ==> f = (FST (fagt_13_12_u1 G ty tyD), tyD)` by
        (rpt strip_tac >> PairCases_on `f` >> fs[] >>
         qpat_x_assum `egmor_comp _ _ _ = ty` (SUBST_ALL_TAC o GSYM) >>
         fs[fagt_8_4_mor_def, fagt_8_1_egmor_def, fagt_13_9_def, fagt_13_4_def] >>
         simp[fagt_13_12_u1_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
         PairCases_on `f''` >> fs[] >>
         `!s x. s IN Sd /\ x IN D.carrier s ==> f''1 s x IN (final_alg_on zc SIG).carrier s` by
           fs[fagt_B_8_def] >>
         conj_tac
         >- (simp[egmor_component_equality, FUN_EQ_THM] >> rw[] >> metis_tac[])
         >- (simp[FUN_EQ_THM] >> rpt gen_tac >>
             Cases_on `x' IN D.carrier x`
             >- (`f''1 x x' IN (final_alg_on zc SIG).carrier x` by
                   (`is_hom SIG D (final_alg_on zc SIG) f''1` by
                      (first_x_assum (K ALL_TAC) >> fs[fagt_8_4_mor_def] >> NO_TAC) >>
                    metis_tac[fagt_B_8_def]) >>
                 fs[fagt_13_9_def] >> metis_tac[])
             >- metis_tac[])) >>
      metis_tac[])
QED
