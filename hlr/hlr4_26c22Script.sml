Theory hlr4_26c22

Ancestors hlr4_13 hlr4_26c1 hlr4_26c21 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c22 p97 l1 | deps: Claim 4.26-c21 | proof: book *)
Theorem fagt_4_26_c22:
  !(Cat : ('o,'m) cat) M A B Cc C' D U k l s u l' u' x y h.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ C' IN Cat.obj /\
    D IN Cat.obj /\ U IN Cat.obj /\
    k IN Cat.hom A B /\ l IN Cat.hom A Cc /\ s IN Cat.hom B D /\
    u IN Cat.hom Cc D /\ l' IN Cat.hom A C' /\ u' IN Cat.hom C' D /\
    x IN Cat.hom U C' /\ y IN Cat.hom U Cc /\ h IN Cat.hom A U /\
    is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout Cat (A,B,C',D) (k,l') (u',s) /\
    k IN M /\
    is_pullback Cat (U,C',Cc,D) (u,u') (x,y) /\
    Cat.comp A U C' x h = l' /\ Cat.comp A U Cc y h = l ==>
    iso Cat U C' x /\ iso Cat U Cc y
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
    (fn th => assume_tac th >>
     strip_assume_tac (REWRITE_RULE [fagt_4_13_def] th)) >>
  `u IN M /\ u' IN M` by metis_tac[] >>
  `x IN M /\ y IN M` by metis_tac[] >>
  `is_pullback Cat (U,Cc,C',D) (u',u) (y,x)` by
    (irule fagt_4_26_c1_aux_1 >> simp[]) >>
  conj_tac
  >- (qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`C'`,`D`,`U`,`k`,`l`,`s`,`u`,
        `l'`,`u'`,`x`,`y`,`h`] mp_tac fagt_4_26_c21 >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[])
  >> qspecl_then [`Cat`,`M`,`A`,`B`,`C'`,`Cc`,`D`,`U`,`k`,`l'`,`s`,`u'`,
       `l`,`u`,`y`,`x`,`h`] mp_tac fagt_4_26_c21 >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED
