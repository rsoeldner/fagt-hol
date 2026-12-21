Theory hlr7_2u1

Ancestors hlr7_2 catA_4 catA_1

(* aux for 7.2-u1 *)
Definition initial_mor_def:
  initial_mor c obj0 a = CHOICE (c.hom obj0 a)
End

(* Def 7.2-u1 p153 l24 | deps: Def 7.2, Def A.30, Assum 6.29-u1 | proof: book *)
Definition fagt_7_2_u1_def:
  pc_con C Obj0 Cc = con_atom Obj0 Cc (initial_mor C Obj0 Cc)
End

(* aux for 7.2-u1 *)
Theorem initial_mor_sing:
  !C Obj0 A.
    is_initial C Obj0 /\ A IN C.obj ==>
    C.hom Obj0 A = {initial_mor C Obj0 A}
Proof
  rpt strip_tac >>
  qpat_x_assum `is_initial C Obj0`
    (assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  `?!f. f IN C.hom Obj0 A` by metis_tac[] >>
  `?f0. f0 IN C.hom Obj0 A` by metis_tac[] >>
  `C.hom Obj0 A <> {}` by (strip_tac >> fs[]) >>
  `CHOICE (C.hom Obj0 A) IN C.hom Obj0 A` by
    metis_tac[pred_setTheory.CHOICE_DEF] >>
  `!f. f IN C.hom Obj0 A ==> f = CHOICE (C.hom Obj0 A)` by
    (rpt strip_tac >>
     qpat_x_assum `?!f. f IN C.hom Obj0 A` mp_tac >>
     rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `C.hom Obj0 A = {CHOICE (C.hom Obj0 A)}` by
    (rw[pred_setTheory.EXTENSION, pred_setTheory.IN_SING] >> metis_tac[]) >>
  rw[initial_mor_def] >> metis_tac[pred_setTheory.CHOICE_SING]
QED

(* aux for 7.2-u1 *)
Theorem fagt_7_2_u1_true:
  !C Mp Obj0.
    is_category C /\ is_initial C Obj0 /\
    (!G. G IN C.obj ==> initial_mor C Obj0 G IN Mp) ==>
    con_equiv C Mp (pc_con C Obj0 Obj0) con_true
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  qpat_x_assum `is_initial C Obj0`
    (assume_tac o REWRITE_RULE [fagt_A_30_def]) >>
  `C.id Obj0 IN C.hom Obj0 Obj0` by metis_tac[] >>
  `?!f. f IN C.hom Obj0 Obj0` by metis_tac[] >>
  `!g. g IN C.hom Obj0 Obj0 ==> g = C.id Obj0` by
    (rpt strip_tac >> qpat_x_assum `?!f. f IN C.hom Obj0 Obj0` mp_tac >>
     rw[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `C.hom Obj0 Obj0 = {C.id Obj0}` by
    (rw[pred_setTheory.EXTENSION] >> metis_tac[pred_setTheory.IN_SING]) >>
  `initial_mor C Obj0 Obj0 = C.id Obj0` by
    (rw[initial_mor_def] >> metis_tac[pred_setTheory.CHOICE_SING]) >>
  rw[con_equiv_def, fagt_7_2_u1_def, fagt_7_2_def] >>
  rw[] >> metis_tac[]
QED

(* Claim 7.2-u1 p153 l24 | deps: Def 7.2, Def A.30, Assum 6.29-u1 | proof: book *)
Theorem fagt_7_2_u1:
  !C Mp Obj0.
    is_category C /\ is_initial C Obj0 /\
    (!G. G IN C.obj ==> initial_mor C Obj0 G IN Mp) ==>
    (!G Cc. G IN C.obj /\ Cc IN C.obj /\
          initial_mor C Obj0 G IN Mp ==>
       (con_sat C Mp G (pc_con C Obj0 Cc) <=>
        ?q. q IN C.hom Cc G /\ q IN Mp /\
            C.comp Obj0 Cc G q (initial_mor C Obj0 Cc) =
            initial_mor C Obj0 G)) /\
    con_equiv C Mp (pc_con C Obj0 Obj0) con_true
Proof
  rpt strip_tac >-
     (`Obj0 IN C.obj` by
        (qpat_x_assum `is_initial C Obj0` mp_tac >> rw[fagt_A_30_def]) >>
      `C.hom Obj0 G = {initial_mor C Obj0 G}` by metis_tac[initial_mor_sing] >>
      `C.hom Obj0 Cc = {initial_mor C Obj0 Cc}` by metis_tac[initial_mor_sing] >>
      `initial_mor C Obj0 G IN C.hom Obj0 G` by fs[pred_setTheory.IN_SING] >>
      `initial_mor C Obj0 Cc IN C.hom Obj0 Cc` by fs[pred_setTheory.IN_SING] >>
      `!p. p IN C.hom Obj0 G /\ p IN Mp ==> p = initial_mor C Obj0 G` by
        fs[pred_setTheory.IN_SING] >>
      rw[fagt_7_2_u1_def, fagt_7_2_def] >>
      `(!p. p IN C.hom Obj0 G /\ p IN Mp ==>
            ?q. q IN C.hom Cc G /\ q IN Mp /\
                C.comp Obj0 Cc G q (initial_mor C Obj0 Cc) = p) <=>
       (?q. q IN C.hom Cc G /\ q IN Mp /\
            C.comp Obj0 Cc G q (initial_mor C Obj0 Cc) =
            initial_mor C Obj0 G)` by
        (eq_tac >> rpt strip_tac
         >- (first_x_assum (qspec_then `initial_mor C Obj0 G` mp_tac) >>
             impl_tac >- metis_tac[] >> strip_tac >> metis_tac[])
         >- (qexists_tac `q` >> metis_tac[])) >>
      metis_tac[])
  >- (`Obj0 IN C.obj` by
        (qpat_x_assum `is_initial C Obj0` mp_tac >> rw[fagt_A_30_def]) >>
      `C.hom Obj0 Obj0 = {initial_mor C Obj0 Obj0}` by
        metis_tac[initial_mor_sing] >>
      `C.id Obj0 IN C.hom Obj0 Obj0` by
        (qpat_x_assum `is_category C` mp_tac >> rw[fagt_2_10_def]) >>
      `!f. f IN C.hom Obj0 Obj0 ==> f = C.id Obj0` by
        (rpt strip_tac >>
         qpat_x_assum `is_initial C Obj0` mp_tac >> rw[fagt_A_30_def] >>
         metis_tac[]) >>
      `C.hom Obj0 Obj0 = {C.id Obj0}` by
        (rw[pred_setTheory.EXTENSION] >> metis_tac[pred_setTheory.IN_SING]) >>
      `initial_mor C Obj0 Obj0 = C.id Obj0` by
        (qpat_x_assum `C.hom Obj0 Obj0 = {initial_mor C Obj0 Obj0}`
           (assume_tac o GSYM) >> fs[] >>
         metis_tac[pred_setTheory.CHOICE_SING]) >>
      `!G p. G IN C.obj /\ p IN C.hom Obj0 G ==>
          C.comp Obj0 Obj0 G p (C.id Obj0) = p` by
        (qpat_x_assum `is_category C` mp_tac >> rw[fagt_2_10_def]) >>
      rw[con_equiv_def, fagt_7_2_u1_def, fagt_7_2_def] >>
      rw[] >> metis_tac[])
QED
