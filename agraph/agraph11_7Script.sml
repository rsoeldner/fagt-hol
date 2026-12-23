Theory agraph11_7

Ancestors agraph11_5 catA_3 graph2_2 algB_11_2 algB_9 algB_8 algB_7 algB_1 catA_1 pred_set

(* aux for 11.7: an isomorphism of AGSIG-Alg is bijective on every carrier *)
Theorem fagt_11_7_aux_1:
  !GSIG DSIG A B i.
    iso (AGSIG_Alg GSIG DSIG) A B i ==>
    i IN (AGSIG_Alg GSIG DSIG).hom A B /\
    !s. BIJ (i s) (A.carrier s) (B.carrier s)
Proof
  rw[fagt_A_9_def, fagt_11_2_cat_def, fagt_B_9_def] >>
  fs[FUN_EQ_THM] >>
  rw[BIJ_DEF, INJ_DEF, SURJ_DEF] >> fs[fagt_B_8_def] >> metis_tac[]
QED

(* aux for 11.7: membership in M, unfolded *)
Theorem fagt_11_7_aux_2:
  !GSIG DSIG A B f.
    (A,(f,B)) IN agsig_M GSIG DSIG <=>
    f IN (AGSIG_Alg GSIG DSIG).hom A B /\
    (!s. s IN GSIG.sorts ==> INJ (f s) (A.carrier s) (B.carrier s)) /\
    (!s. s IN DSIG.sorts ==> BIJ (f s) (A.carrier s) (B.carrier s))
Proof
  rw[fagt_11_5_def]
QED

(* aux for 11.7: a composite acts as the composite function on the carrier *)
Theorem fagt_11_7_aux_3:
  !GSIG DSIG A B Cc g f.
    f IN (AGSIG_Alg GSIG DSIG).hom A B /\ g IN (AGSIG_Alg GSIG DSIG).hom B Cc ==>
    (AGSIG_Alg GSIG DSIG).comp A B Cc g f IN (AGSIG_Alg GSIG DSIG).hom A Cc /\
    (!s x. x IN A.carrier s ==>
           (AGSIG_Alg GSIG DSIG).comp A B Cc g f s x = g s (f s x)) /\
    (!s x. x IN A.carrier s ==> f s x IN B.carrier s) /\
    (!s x. x IN B.carrier s ==> g s x IN Cc.carrier s)
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGSIG_Alg GSIG DSIG)` by simp[fagt_11_2_cat_def, fagt_A_3_c6] >>
  `A IN (AGSIG_Alg GSIG DSIG).obj /\ B IN (AGSIG_Alg GSIG DSIG).obj /\
   Cc IN (AGSIG_Alg GSIG DSIG).obj` by
    fs[fagt_11_2_cat_def, fagt_B_9_def, fagt_B_8_def] >>
  conj_tac >- (fs[fagt_2_10_def] >> metis_tac[]) >>
  fs[fagt_11_2_cat_def, fagt_B_9_def, fagt_B_8_def]
QED

(* aux for 11.7: per sort, composition and decomposition of injections and bijections *)
Theorem fagt_11_7_aux_4:
  !GSIG DSIG A B Cc g f s.
    f IN (AGSIG_Alg GSIG DSIG).hom A B /\ g IN (AGSIG_Alg GSIG DSIG).hom B Cc ==>
    (INJ (f s) (A.carrier s) (B.carrier s) /\ INJ (g s) (B.carrier s) (Cc.carrier s) ==>
     INJ ((AGSIG_Alg GSIG DSIG).comp A B Cc g f s) (A.carrier s) (Cc.carrier s)) /\
    (BIJ (f s) (A.carrier s) (B.carrier s) /\ BIJ (g s) (B.carrier s) (Cc.carrier s) ==>
     BIJ ((AGSIG_Alg GSIG DSIG).comp A B Cc g f s) (A.carrier s) (Cc.carrier s)) /\
    (INJ ((AGSIG_Alg GSIG DSIG).comp A B Cc g f s) (A.carrier s) (Cc.carrier s) ==>
     INJ (f s) (A.carrier s) (B.carrier s)) /\
    (BIJ ((AGSIG_Alg GSIG DSIG).comp A B Cc g f s) (A.carrier s) (Cc.carrier s) /\
     BIJ (g s) (B.carrier s) (Cc.carrier s) ==>
     BIJ (f s) (A.carrier s) (B.carrier s))
Proof
  rpt gen_tac >> strip_tac >> drule_all fagt_11_7_aux_3 >> strip_tac >>
  qabbrev_tac `h = (AGSIG_Alg GSIG DSIG).comp A B Cc g f s` >>
  `!x. x IN A.carrier s ==> h x = g s (f s x)` by simp[Abbr `h`] >>
  rpt (qpat_x_assum `_ IN (AGSIG_Alg _ _).hom _ _` kall_tac) >>
  qpat_x_assum `!s x. x IN A.carrier s ==> _ = _` kall_tac >>
  qpat_x_assum `Abbrev _` kall_tac >>
  rpt conj_tac >> PURE_REWRITE_TAC[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rpt strip_tac >>
  metis_tac[]
QED

(* Lem 11.7 p226 l11 | deps: Def 11.5, Def 11.2, Fact A.14, Fact 2.15, Def 4.9 | proof: book *)
Theorem fagt_11_7:
  !GSIG DSIG.
    let C = AGSIG_Alg GSIG DSIG; M = agsig_M GSIG DSIG in
    (!A B i. A IN C.obj /\ B IN C.obj /\ iso C A B i ==> (A,(i,B)) IN M) /\
    (!A B A' B' f i j.
       A IN C.obj /\ B IN C.obj /\ A' IN C.obj /\ B' IN C.obj /\
       f IN C.hom A B /\ (A,(f,B)) IN M /\ iso C A' A i /\ iso C B B' j ==>
       (A',(C.comp A' B B' j (C.comp A' A B f i),B')) IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ (A,(f,B)) IN M /\ (B,(g,Cc)) IN M ==>
       (A,(C.comp A B Cc g f,Cc)) IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\
       (A,(C.comp A B Cc g f,Cc)) IN M /\ (B,(g,Cc)) IN M ==> (A,(f,B)) IN M)
Proof
  rw[] >> rpt strip_tac
  >- (drule fagt_11_7_aux_1 >> rw[fagt_11_7_aux_2] >> fs[BIJ_DEF])
  >- (imp_res_tac fagt_11_7_aux_1 >> fs[fagt_11_7_aux_2] >>
      `(AGSIG_Alg GSIG DSIG).comp A' A B f i IN (AGSIG_Alg GSIG DSIG).hom A' B` by
        metis_tac[fagt_11_7_aux_3] >>
      conj_tac >- metis_tac[fagt_11_7_aux_3] >>
      metis_tac[fagt_11_7_aux_4, BIJ_DEF])
  >- (fs[fagt_11_7_aux_2] >> conj_tac >- metis_tac[fagt_11_7_aux_3] >>
      metis_tac[fagt_11_7_aux_4])
  >> fs[fagt_11_7_aux_2] >> metis_tac[fagt_11_7_aux_4]
QED
