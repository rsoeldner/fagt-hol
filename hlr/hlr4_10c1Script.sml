Theory hlr4_10c1

Ancestors hlr4_10u1 hlr4_4 catA_1 graph2_2

(* Claim 4.10-c1 p87 l8 | deps: Def 4.9, Rem 4.10, Def 2.22 | proof: own *)
Theorem fagt_4_10_c1:
  !(C : ('o,'m) cat) M.
    is_category C /\
    (!A B m. m IN M /\ m IN C.hom A B /\ A IN C.obj /\ B IN C.obj ==>
             mono C A B m) /\
    pullbacks_closed_under C M ==>
    !A B Cc f g.
      A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
      f IN C.hom A B /\ g IN C.hom B Cc /\
      C.comp A B Cc g f IN M /\ g IN M ==> f IN M
Proof
  rpt strip_tac >>
  `mono C B Cc g` by metis_tac[] >>
  fs[fagt_4_10_u1_pbcl_def] >>
  first_x_assum (qspecl_then [`A`,`B`,`A`,`Cc`,`f`,`C.id A`,`g`,
                              `C.comp A B Cc g f`] mp_tac) >>
  impl_tac >- (
    simp[fagt_2_22_def] >>
    `C.id A IN C.hom A A /\ C.comp A B Cc g f IN C.hom A Cc` by
      (fs[fagt_2_10_def] >> metis_tac[]) >>
    `C.comp A A Cc (C.comp A B Cc g f) (C.id A) = C.comp A B Cc g f` by
      (fs[fagt_2_10_def] >> metis_tac[]) >>
    rpt conj_tac >| [first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
      first_assum (ACCEPT_TAC o GSYM), ALL_TAC] >>
    rpt strip_tac >>
    `C.comp X A B f k IN C.hom X B` by (fs[fagt_2_10_def] >> metis_tac[]) >>
    `h = C.comp X A B f k` by (
      fs[fagt_A_12_def] >>
      first_x_assum irule >>
      qexists_tac `X` >> simp[] >>
      `C.comp X B Cc g (C.comp X A B f k) =
       C.comp X A Cc (C.comp A B Cc g f) k` by (fs[fagt_2_10_def] >> metis_tac[]) >>
      metis_tac[]) >>
    simp[EXISTS_UNIQUE_THM] >> conj_tac >- (
      qexists_tac `k` >> fs[fagt_2_10_def] >> metis_tac[]) >>
    rpt strip_tac >> fs[fagt_2_10_def] >> metis_tac[]) >>
  simp[]
QED
