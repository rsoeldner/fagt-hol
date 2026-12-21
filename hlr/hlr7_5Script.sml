Theory hlr7_5

Ancestors hlr7_4 hlr7_2u1 hlr7_2 hlr6_29u1 catA_4 catA_1

(* Fact 7.5 p153 l48 | deps: Def 7.2, Def 7.2-u1, Def 7.4, Def A.30, Assum 6.29-u1 | proof: own *)
Theorem fagt_7_5:
  !(C : ('o,'m) cat) Mp O0 P Cc G a.
    is_category C /\ mprime_comp_decomp_closed C Mp /\ is_initial C O0 /\
    (!X h. X IN C.obj /\ h IN C.hom O0 X ==> h IN Mp) /\
    P IN C.obj /\ Cc IN C.obj /\ G IN C.obj /\ a IN C.hom P Cc ==>
    (nc_sat C Mp G P Cc a <=>
     con_sat C Mp G (if a IN Mp then con_neg (con_pc C O0 Cc) else con_true))
Proof
  rpt strip_tac >>
  `!A B D g f. A IN C.obj /\ B IN C.obj /\ D IN C.obj /\ g IN C.hom B D /\
      f IN C.hom A B ==> C.comp A B D g f IN C.hom A D` by
    (fs[fagt_2_10_def] >> metis_tac[]) >>
  Cases_on `a IN Mp`
  >- (simp[fagt_7_2_def, fagt_7_2_u1_def] >>
      `O0 IN C.obj` by fs[fagt_A_30_def] >>
      `?f. f IN C.hom O0 Cc` by fs[fagt_A_30_def, EXISTS_UNIQUE_THM] >>
      `?h. h IN C.hom O0 G` by fs[fagt_A_30_def, EXISTS_UNIQUE_THM] >>
      `(@f. f IN C.hom O0 Cc) IN C.hom O0 Cc` by metis_tac[] >>
      qabbrev_tac `f0 = @f. f IN C.hom O0 Cc` >>
      eq_tac
      >- (strip_tac >> simp[] >> qexists_tac `h` >> simp[] >> conj_tac >- metis_tac[] >>
          rpt strip_tac >> CCONTR_TAC >> fs[] >>
          `C.comp P Cc G q a IN Mp /\ C.comp P Cc G q a IN C.hom P G` by
            (fs[fagt_6_29_u1_comp_def] >> metis_tac[]) >>
          fs[fagt_7_4_def] >> metis_tac[])
      >- (strip_tac >>
          `!x y. x IN C.hom O0 G /\ y IN C.hom O0 G ==> x = y` by
            (fs[fagt_A_30_def, EXISTS_UNIQUE_THM] >> metis_tac[]) >>
          simp[fagt_7_4_def] >> rpt gen_tac >> strip_tac >>
          rpt strip_tac >> CCONTR_TAC >> fs[] >>
          `C.comp O0 Cc G q f0 IN C.hom O0 G` by
            (first_assum (qspecl_then [`O0`,`Cc`,`G`,`q`,`f0`] mp_tac) >> simp[]) >>
          `C.comp O0 Cc G q f0 = p` by metis_tac[] >>
          metis_tac[]))
  >- (simp[fagt_7_2_def, fagt_7_4_def] >> rpt strip_tac >>
      fs[fagt_6_29_u1_comp_def] >> metis_tac[])
QED
