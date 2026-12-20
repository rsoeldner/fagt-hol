Theory hlr4_26c13

Ancestors hlr4_13 hlr4_26c1 hlr4_26c7 hlr4_26c11 hlr4_26c12 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c13 p97 l1 | deps: Lem A.21, Claim 4.26-c7, Claim 4.26-c11, Claim 4.26-c12 | proof: book *)
Theorem fagt_4_26_c13:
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
    (l IN M \/ k IN M) ==>
    is_pushout Cat (A,B,Cc,D) (k,l) (u,s) /\
    is_pushout Cat (B,E,D,F) (r,s) (w,v) /\
    is_pullback Cat (A,B,Cc,D) (u,s) (k,l) /\
    is_pullback Cat (B,E,D,F) (w,v) (r,s)
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout Cat (A,B,Cc,D) (k,l) (u,s)` by
    (Cases_on `l IN M`
     >- (qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`E`,`F'`,`k`,`l`,`s`,`u`,
                      `r`,`v`,`w`] mp_tac fagt_4_26_c11 >> simp[])
     >> qspecl_then [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`E`,`F'`,`k`,`l`,`s`,`u`,
                     `r`,`v`,`w`] mp_tac fagt_4_26_c12 >> fs[]) >>
  `is_pushout Cat (B,E,D,F') (r,s) (w,v)` by
    (qspecl_then [`Cat`,`A`,`B`,`Cc`,`D`,`E`,`F'`,`k`,`l`,`u`,`s`,`r`,`w`,`v`]
       mp_tac (CONJUNCT2 fagt_A_21) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  simp[] >>
  Cases_on `l IN M`
  >- (irule fagt_4_26_c7 >> simp[] >> qexists_tac `M` >> simp[])
  >> `k IN M` by fs[] >>
  `is_pushout Cat (A,Cc,B,D) (l,k) (s,u)` by
    (qspecl_then [`Cat`,`A`,`B`,`Cc`,`D`,`k`,`l`,`u`,`s`] mp_tac fagt_4_26_c1 >>
     simp[]) >>
  `is_pullback Cat (A,Cc,B,D) (s,u) (l,k)` by
    (irule fagt_4_26_c7 >> simp[] >> qexists_tac `M` >> simp[]) >>
  qspecl_then [`Cat`,`A`,`B`,`Cc`,`D`,`u`,`s`,`k`,`l`] mp_tac fagt_4_26_c1 >>
  simp[]
QED
