Theory hlr4_26c11

Ancestors hlr4_13 hlr4_27 hlr4_26c1 hlr4_26c5 hlr4_26c10 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c11 p97 l1 | deps: Claim 4.26-c5, Claim 4.26-c10, Claim 4.26-c8 | proof: book *)
Theorem fagt_4_26_c11:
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
    l IN M ==>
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
  `Cat.id Cc IN Cat.hom Cc Cc /\ Cat.id A IN Cat.hom A A` by simp[] >>
  `Cat.comp A B E r k IN Cat.hom A E` by
    (first_x_assum (qspecl_then [`A`,`B`,`E`,`r`,`k`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp Cc D F' w u IN Cat.hom Cc F'` by
    (first_x_assum (qspecl_then [`Cc`,`D`,`F'`,`w`,`u`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  (* id_A in M: pullback of the mono l along itself *)
  `mono Cat A Cc l` by metis_tac[] >>
  `is_pullback Cat (A,A,A,Cc) (l,l) (Cat.id A,Cat.id A)` by
    metis_tac[fagt_4_27] >>
  `Cat.id A IN M` by
    (qpat_x_assum `!A B Cc D f g f' g'. is_pullback _ _ _ _ /\ (_ \/ _) ==> _`
       (qspecl_then [`A`,`A`,`A`,`Cc`,`l`,`l`,`Cat.id A`,`Cat.id A`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  (* id_Cc in M: pushout of l along id_A *)
  `is_pushout Cat (A,Cc,A,Cc) (l,Cat.id A) (l,Cat.id Cc)` by
    metis_tac[fagt_4_27] >>
  `Cat.id Cc IN M` by
    (qpat_x_assum `!A B Cc D m f n g. is_pushout _ _ _ _ /\ (_ \/ _) ==> _`
       (qspecl_then [`A`,`Cc`,`A`,`Cc`,`l`,`Cat.id A`,`l`,`Cat.id Cc`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `is_pushout Cat (A,Cc,E,F') (l,Cat.comp A B E r k) (v,Cat.comp Cc D F' w u)` by
    (qspecl_then [`Cat`,`A`,`E`,`Cc`,`F'`,`Cat.comp A B E r k`,`l`,
                  `Cat.comp Cc D F' w u`,`v`] mp_tac fagt_4_26_c1 >>
     simp[]) >>
  `is_pullback Cat (B,D,E,F') (v,w) (s,r)` by
    (irule fagt_4_26_c1_aux_1 >> simp[]) >>
  `Cat.comp A Cc F' (Cat.comp Cc D F' w u) l =
   Cat.comp A E F' v (Cat.comp A B E r k)` by
    (qpat_x_assum `is_pushout Cat (A,E,Cc,F') _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
     first_assum ACCEPT_TAC) >>
  `Cat.comp A A E (Cat.comp A B E r k) (Cat.id A) = Cat.comp A B E r k` by
    (qpat_x_assum `!A B f. _ ==> Cat.comp A A B f (Cat.id A) = f /\ _`
       (qspecl_then [`A`,`E`,`Cat.comp A B E r k`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp A A Cc l (Cat.id A) = l /\ Cat.comp A Cc Cc (Cat.id Cc) l = l` by
    (qpat_x_assum `!A B f. _ ==> Cat.comp A A B f (Cat.id A) = f /\ _`
       (qspecl_then [`A`,`Cc`,`l`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  `Cat.comp Cc Cc F' (Cat.comp Cc D F' w u) (Cat.id Cc) = Cat.comp Cc D F' w u` by
    (qpat_x_assum `!A B f. _ ==> Cat.comp A A B f (Cat.id A) = f /\ _`
       (qspecl_then [`Cc`,`F'`,`Cat.comp Cc D F' w u`] mp_tac) >>
     ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  qspecl_then [`Cat`,`M`,`A`,`Cc`,`E`,`F'`,`l`,`Cat.comp A B E r k`,
               `Cat.comp Cc D F' w u`,`v`,`A`,`Cc`,`B`,`D`,`Cat.id A`,
               `Cat.id Cc`,`r`,`w`,`l`,`k`,`u`,`s`] mp_tac fagt_4_26_c5 >>
  impl_tac >- (rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     TRY (first_assum (ACCEPT_TAC o SYM) >> NO_TAC) >>
     TRY (disj2_tac >> rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
     ONCE_ASM_REWRITE_TAC[] >> REFL_TAC) >>
  strip_tac >>
  `is_pushout Cat (A,Cc,B,D) (l,k) (s,u)` by metis_tac[] >>
  qspecl_then [`Cat`,`A`,`B`,`Cc`,`D`,`k`,`l`,`u`,`s`] mp_tac fagt_4_26_c1 >>
  simp[]
QED
