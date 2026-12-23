Theory catA_37

Ancestors catA_4 catA_1b catA_1 pred_set

(* aux for A.37 *)
Theorem fagt_A_37_aux_1:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (F0 : ('mC,'mD,'oC,'oD) functor)
   (G : ('mC,'mD,'oC,'oD) functor)
   (eta : 'oC -> 'mD).
    is_functor C D F0 /\ is_functor C D G /\
    is_nat_trans C D F0 G eta /\
    (!A. A IN C.obj ==> mono D (F0.fobj A) (G.fobj A) (eta A)) ==>
    mono (functor_cat C D) F0 G eta
Proof
  rpt strip_tac >>
  simp[fagt_A_12_def, fagt_A_36_def, IN_DEF] >>
  rpt strip_tac >>
  simp[FUN_EQ_THM] >> qx_gen_tac `X` >>
  Cases_on `X IN C.obj`
  >- (first_x_assum (qspec_then `X` mp_tac) >>
      simp[fagt_A_12_def] >> strip_tac >>
      first_x_assum irule >>
      qexists_tac `A.fobj X` >>
      qpat_x_assum `(\A. _) = _` (mp_tac o (fn th => Q.AP_THM th `X`)) >>
      simp[] >> strip_tac >>
      gvs[fagt_A_35_def, fagt_A_33_def, IN_DEF]) >>
  fs[fagt_A_35_def, IN_DEF]
QED

(* aux for A.37 *)
Theorem fagt_A_37_aux_2:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (F0 : ('mC,'mD,'oC,'oD) functor)
   (G : ('mC,'mD,'oC,'oD) functor)
   (eta : 'oC -> 'mD).
    is_functor C D F0 /\ is_functor C D G /\
    is_nat_trans C D F0 G eta /\
    (!A. A IN C.obj ==> epi D (F0.fobj A) (G.fobj A) (eta A)) ==>
    epi (functor_cat C D) F0 G eta
Proof
  rpt strip_tac >>
  simp[fagt_A_12_epi_def, fagt_A_36_def, IN_DEF] >>
  rpt strip_tac >>
  simp[FUN_EQ_THM] >> qx_gen_tac `X` >>
  Cases_on `X IN C.obj`
  >- (first_x_assum (qspec_then `X` mp_tac) >>
      simp[fagt_A_12_epi_def] >> strip_tac >>
      first_x_assum irule >>
      qexists_tac `Cc.fobj X` >>
      qpat_x_assum `(\A. _) = _` (mp_tac o (fn th => Q.AP_THM th `X`)) >>
      simp[] >> strip_tac >>
      gvs[fagt_A_35_def, fagt_A_33_def, IN_DEF]) >>
  fs[fagt_A_35_def, IN_DEF]
QED

(* aux for A.37: componentwise inverses form a natural transformation *)
Theorem fagt_A_37_aux_3:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (F0 : ('mC,'mD,'oC,'oD) functor)
   (G : ('mC,'mD,'oC,'oD) functor)
   (eta : 'oC -> 'mD) j.
    is_category D /\
    is_functor C D F0 /\ is_functor C D G /\
    is_nat_trans C D F0 G eta /\
    (!A. A IN C.obj ==>
       j A IN D.hom (G.fobj A) (F0.fobj A) /\
       D.comp (G.fobj A) (F0.fobj A) (G.fobj A) (eta A) (j A) =
         D.id (G.fobj A) /\
       D.comp (F0.fobj A) (G.fobj A) (F0.fobj A) (j A) (eta A) =
         D.id (F0.fobj A)) ==>
    is_nat_trans C D G F0 (\A. if A IN C.obj then j A else ARB)
Proof
  rpt strip_tac >>
  simp[fagt_A_35_def] >> rpt strip_tac >>
  rename1 `f IN C.hom X Y` >>
  qabbrev_tac `FA = F0.fobj X` >> qabbrev_tac `FB = F0.fobj Y` >>
  qabbrev_tac `GA = G.fobj X` >> qabbrev_tac `GB = G.fobj Y` >>
  qabbrev_tac `Ff = F0.fmor X Y f` >> qabbrev_tac `Gf = G.fmor X Y f` >>
  `FA IN D.obj /\ FB IN D.obj /\ GA IN D.obj /\ GB IN D.obj /\
   Ff IN D.hom FA FB /\ Gf IN D.hom GA GB`
    by (unabbrev_all_tac >> fs[fagt_A_33_def]) >>
  `eta X IN D.hom FA GA /\ eta Y IN D.hom FB GB /\
   D.comp FA FB GB (eta Y) Ff = D.comp FA GA GB Gf (eta X)`
    by (unabbrev_all_tac >> fs[fagt_A_35_def]) >>
  `j X IN D.hom GA FA /\ j Y IN D.hom GB FB /\
   D.comp GA FA GA (eta X) (j X) = D.id GA /\
   D.comp FB GB FB (j Y) (eta Y) = D.id FB`
    by (unabbrev_all_tac >> simp[]) >>
  qpat_x_assum `is_category D`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `D.comp GA GA GB Gf (D.id GA) = Gf` by metis_tac[] >>
  `D.comp GA FA GB (D.comp FA GA GB Gf (eta X)) (j X) = Gf`
    by metis_tac[] >>
  `D.comp FA FB FB (D.id FB) Ff = Ff` by metis_tac[] >>
  `D.comp FA GB FB (j Y) (D.comp FA FB GB (eta Y) Ff) = Ff`
    by metis_tac[] >>
  `D.comp FA GA GB Gf (eta X) IN D.hom FA GB` by metis_tac[] >>
  `D.comp GA GB FB (j Y) (D.comp GA FA GB (D.comp FA GA GB Gf (eta X)) (j X)) =
   D.comp GA FA FB (D.comp FA GB FB (j Y) (D.comp FA GA GB Gf (eta X))) (j X)`
    by metis_tac[] >>
  metis_tac[]
QED

(* aux for A.37 *)
Theorem fagt_A_37_aux_4:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (F0 : ('mC,'mD,'oC,'oD) functor)
   (G : ('mC,'mD,'oC,'oD) functor)
   (eta : 'oC -> 'mD).
    is_category D /\
    is_functor C D F0 /\ is_functor C D G /\
    is_nat_trans C D F0 G eta /\
    (!A. A IN C.obj ==> iso D (F0.fobj A) (G.fobj A) (eta A)) ==>
    iso (functor_cat C D) F0 G eta
Proof
  rpt strip_tac >>
  `!A. ?j. A IN C.obj ==>
       j IN D.hom (G.fobj A) (F0.fobj A) /\
       D.comp (G.fobj A) (F0.fobj A) (G.fobj A) (eta A) j =
         D.id (G.fobj A) /\
       D.comp (F0.fobj A) (G.fobj A) (F0.fobj A) j (eta A) =
         D.id (F0.fobj A)`
    by (gen_tac >> Cases_on `A IN C.obj` >> simp[] >>
        first_x_assum drule >> simp[fagt_A_9_def]) >>
  fs[SKOLEM_THM] >>
  drule_all fagt_A_37_aux_3 >> strip_tac >>
  simp[fagt_A_9_def, fagt_A_36_def, IN_DEF] >>
  qexists_tac `\A. if A IN C.obj then f A else ARB` >>
  fs[IN_DEF] >> simp[FUN_EQ_THM] >> rw[]
QED

(* Fact A.37 p345 l24 | deps: Def A.36, Def A.35, Def A.33, Def A.12, Def A.9, Def A.17, Def A.22, A.8-u1 | proof: book *)
Theorem fagt_A_37:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) F0 G eta.
    is_category C /\ is_category D /\
    is_functor C D F0 /\ is_functor C D G /\
    is_nat_trans C D F0 G eta ==>
    ((!A. A IN C.obj ==> mono D (F0.fobj A) (G.fobj A) (eta A)) ==>
       mono (functor_cat C D) F0 G eta) /\
    ((!A. A IN C.obj ==> epi D (F0.fobj A) (G.fobj A) (eta A)) ==>
       epi (functor_cat C D) F0 G eta) /\
    ((!A. A IN C.obj ==> iso D (F0.fobj A) (G.fobj A) (eta A)) ==>
       iso (functor_cat C D) F0 G eta)
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac[fagt_A_37_aux_1, fagt_A_37_aux_2, fagt_A_37_aux_4]
QED
