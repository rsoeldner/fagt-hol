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
Theorem fagt_7_2_u1_true:
  !C Mp Obj0.
    is_category C /\ is_initial C Obj0 ==>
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
