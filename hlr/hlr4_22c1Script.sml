Theory hlr4_22c1

Ancestors hlr4_15c4 catA_43 catA_4 catA_1b catA_1 pred_set pair

(* aux for 4.22-c1: two morphisms out of an initial object agree *)
Theorem fagt_4_22_c1_aux_init:
  !(C : ('o,'m) cat) I0 X f g.
    is_initial C I0 /\ X IN C.obj /\ f IN C.hom I0 X /\ g IN C.hom I0 X ==>
    f = g
Proof
  rw[fagt_A_30_def] >> metis_tac[]
QED

(* aux for 4.22-c1: the object over the initial object with the unique operations *)
Theorem fagt_4_22_c1_aux_obj:
  !A B C Fn Gn Idx IA X.
    is_category C /\ is_functor B C Gn /\
    is_initial A IA /\ is_initial C (Fn.fobj IA) /\ X IN B.obj ==>
    (IA,X,(\i. if i IN Idx then @f. f IN C.hom (Fn.fobj IA) (Gn.fobj X) else ARB))
      IN (fagt_A_41 A B C Fn Gn Idx).obj
Proof
  rw[fagt_A_43_aux_obj]
  >- fs[fagt_A_30_def]
  >> SELECT_ELIM_TAC >> fs[fagt_A_30_def, fagt_A_33_def] >> metis_tac[]
QED

(* aux for 4.22-c1: a B-morphism with the initial A-part is a comma morphism *)
Theorem fagt_4_22_c1_aux_lift:
  !A B C Fn Gn Idx IA X a b p fa h.
    is_category C /\ is_functor A C Fn /\ is_functor B C Gn /\
    is_initial A IA /\ is_initial C (Fn.fobj IA) /\ X IN B.obj /\
    (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj /\
    fa IN A.hom IA a /\ h IN B.hom X b ==>
    (fa,h) IN (fagt_A_41 A B C Fn Gn Idx).hom
      (IA,X,(\i. if i IN Idx then @f. f IN C.hom (Fn.fobj IA) (Gn.fobj X) else ARB))
      (a,b,p)
Proof
  rpt strip_tac >>
  drule_all fagt_4_22_c1_aux_obj >> disch_then (qspec_then `Idx` assume_tac) >>
  fs[fagt_A_43_aux_hom] >> rpt strip_tac >>
  `IA IN A.obj` by fs[fagt_A_30_def] >>
  fs[fagt_A_43_aux_obj] >>
  `Fn.fobj IA IN C.obj /\ Fn.fobj a IN C.obj /\ Gn.fobj X IN C.obj /\
   Gn.fobj b IN C.obj /\ Gn.fmor X b h IN C.hom (Gn.fobj X) (Gn.fobj b) /\
   Fn.fmor IA a fa IN C.hom (Fn.fobj IA) (Fn.fobj a)` by fs[fagt_A_33_def] >>
  `(@f. f IN C.hom (Fn.fobj IA) (Gn.fobj X)) IN C.hom (Fn.fobj IA) (Gn.fobj X)`
    by (SELECT_ELIM_TAC >> fs[fagt_A_30_def] >> metis_tac[]) >>
  `p i IN C.hom (Fn.fobj a) (Gn.fobj b)` by fs[] >>
  `C.comp (Fn.fobj IA) (Gn.fobj X) (Gn.fobj b) (Gn.fmor X b h)
     (@f. f IN C.hom (Fn.fobj IA) (Gn.fobj X)) IN C.hom (Fn.fobj IA) (Gn.fobj b) /\
   C.comp (Fn.fobj IA) (Fn.fobj a) (Gn.fobj b) (p i) (Fn.fmor IA a fa)
     IN C.hom (Fn.fobj IA) (Gn.fobj b)` by metis_tac[fagt_2_10_def] >>
  metis_tac[fagt_4_22_c1_aux_init]
QED

(* Claim 4.22-c1 p92 l32 | deps: Fact A.43, Fact 4.21 | proof: book *)
Theorem fagt_4_22_c1:
  !A B C Fn Gn Idx IA P0 P1 P2 P3 f1 f2 g1 g2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
    is_initial A IA /\ is_initial C (Fn.fobj IA) /\
    is_pullback (fagt_A_41 A B C Fn Gn Idx) (P0,P1,P2,P3) (g2,g1) (f1,f2) ==>
    is_pullback B (FST (SND P0), FST (SND P1), FST (SND P2), FST (SND P3))
      (SND g2, SND g1) (SND f1, SND f2)
Proof
  rpt gen_tac >> strip_tac >>
  `IA IN A.obj` by fs[fagt_A_30_def] >>
  qpat_x_assum `is_pullback _ _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC[fagt_A_22_def] >> strip_tac >>
  PairCases_on `P0` >> PairCases_on `P1` >> PairCases_on `P2` >> PairCases_on `P3` >>
  Cases_on `f1` >> Cases_on `f2` >> Cases_on `g1` >> Cases_on `g2` >>
  imp_res_tac fagt_4_15_c4_aux_hom >> fs[fagt_A_43_aux_comp] >>
  rpt strip_tac >>
  qabbrev_tac `op = \i. if i IN Idx then @f. f IN C.hom (Fn.fobj IA) (Gn.fobj X) else ARB` >>
  `!Y f g. Y IN A.obj /\ f IN A.hom IA Y /\ g IN A.hom IA Y ==> f = g`
    by metis_tac[fagt_4_22_c1_aux_init] >>
  `?e0. e0 IN A.hom IA P00` by metis_tac[fagt_A_30_def] >>
  `?e1. e1 IN A.hom IA P10` by metis_tac[fagt_A_30_def] >>
  `?e2. e2 IN A.hom IA P20` by metis_tac[fagt_A_30_def] >>
  `!a b p e y. (a,b,p) IN (fagt_A_41 A B C Fn Gn Idx).obj /\ e IN A.hom IA a /\
     y IN B.hom X b ==> (e,y) IN (fagt_A_41 A B C Fn Gn Idx).hom (IA,X,op) (a,b,p)`
    by (rpt strip_tac >> qunabbrev_tac `op` >> irule fagt_4_22_c1_aux_lift >> simp[]) >>
  `(IA,X,op) IN (fagt_A_41 A B C Fn Gn Idx).obj`
    by (qunabbrev_tac `op` >> irule fagt_4_22_c1_aux_obj >> simp[]) >>
  first_x_assum (qspecl_then [`(IA,X,op)`, `(e1,h)`, `(e2,k)`] mp_tac) >>
  impl_tac
  >- (simp[fagt_A_43_aux_comp] >> metis_tac[fagt_2_10_def]) >>
  simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  Cases_on `x` >> rename [`(xa,xb) IN _`] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fagt_A_43_aux_comp, PAIR_EQ]) >>
  `xb IN B.hom X P01 /\ xa IN A.hom IA P00`
    by (qpat_x_assum `(xa,xb) IN _` mp_tac >> simp[fagt_A_43_aux_hom]) >>
  `!y. y IN B.hom X P01 /\ B.comp X P01 P11 r y = h /\ B.comp X P01 P21 r' y = k ==>
       y = xb` by (
     rpt strip_tac >>
     qpat_x_assum `!x y. _ ==> x = y` (qspecl_then [`(e0,y)`, `(xa,xb)`] mp_tac) >>
     REWRITE_TAC [fagt_A_43_aux_comp, PAIR_EQ] >>
     impl_tac >- (rpt conj_tac >> metis_tac[fagt_2_10_def]) >>
     simp[]) >>
  metis_tac[]
QED
