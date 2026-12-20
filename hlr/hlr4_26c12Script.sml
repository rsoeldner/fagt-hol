Theory hlr4_26c12

Ancestors hlr4_13 hlr4_26c5 hlr4_26c10 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c12 p97 l1 | deps: Claim 4.26-c5, Claim 4.26-c9, Claim 4.26-c10 | proof: book *)
Theorem fagt_4_26_c12:
  !(Cat : ('o,'m) cat) M A B Cc D E F k l s u r v w.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ D IN Cat.obj /\
    E IN Cat.obj /\ F IN Cat.obj /\
    k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
    u IN Cat.hom Cc D /\ r IN Cat.hom B E /\ v IN Cat.hom E F /\
    w IN Cat.hom D F /\
    Cat.comp A B D s k = Cat.comp A Cc D u l /\
    Cat.comp B E F v r = Cat.comp B D F w s /\
    is_pushout Cat (A,E,Cc,F) (Cat.comp A B E r k, l) (Cat.comp Cc D F w u, v) /\
    is_pullback Cat (B,E,D,F) (w,v) (r,s) /\
    w IN M /\
    k IN M ==>
    is_pushout Cat (A,B,Cc,D) (k,l) (u,s)
Proof
  rpt strip_tac >>
  qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`E`,`F'`,`k`,`l`,`s`,`u`,`r`,`v`,`w`]
    mp_tac fagt_4_26_c10 >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  qpat_x_assum `is_category Cat`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `Cat.comp A B E r k IN Cat.hom A E` by
    (first_x_assum (qspecl_then [`A`,`B`,`E`,`r`,`k`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp Cc D F' w u IN Cat.hom Cc F'` by
    (first_x_assum (qspecl_then [`Cc`,`D`,`F'`,`w`,`u`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp A B E r k IN M` by
    (qpat_x_assum `!A B Cc f g. _ /\ _ /\ _ /\ _ /\ _ /\ f IN M /\ g IN M ==> _`
       (qspecl_then [`A`,`B`,`E`,`k`,`r`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp Cc D F' w u IN M` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ (_ \/ _) ==> _`
       (qspecl_then [`A`,`E`,`Cc`,`F'`,`Cat.comp A B E r k`,`l`,
                     `Cat.comp Cc D F' w u`,`v`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `u IN M` by
    (qpat_x_assum `!A B Cc f g. _ /\ _ /\ _ /\ _ /\ _ /\ Cat.comp A B Cc g f IN M /\ g IN M ==> _`
       (qspecl_then [`Cc`,`D`,`F'`,`u`,`w`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.id Cc IN Cat.hom Cc Cc /\ Cat.id A IN Cat.hom A A` by simp[] >>
  `Cat.comp Cc Cc D u (Cat.id Cc) = u` by simp[] >>
  `Cat.id Cc IN M` by
    (qpat_x_assum `!A B Cc f g. _ /\ _ /\ _ /\ _ /\ _ /\ Cat.comp A B Cc g f IN M /\ g IN M ==> _`
       (qspecl_then [`Cc`,`Cc`,`D`,`Cat.id Cc`,`u`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `is_pullback Cat (B,D,E,F') (v,w) (s,r)` by metis_tac[fagt_2_27_aux_5] >>
  qspecl_then [`Cat`,`M`,`A`,`E`,`Cc`,`F'`,`Cat.comp A B E r k`,`l`,
               `v`,`Cat.comp Cc D F' w u`,`A`,`B`,`Cc`,`D`,`Cat.id A`,`r`,
               `Cat.id Cc`,`w`,`k`,`l`,`s`,`u`] mp_tac fagt_4_26_c5 >>
  impl_tac >- (rpt conj_tac >> ASM_REWRITE_TAC[] >> simp[]) >>
  simp[]
QED
