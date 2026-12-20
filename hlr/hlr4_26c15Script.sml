Theory hlr4_26c15

Ancestors hlr4_13 hlr4_26c1 hlr4_26c14 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c15 p96 l5 | deps: Claim 4.26-c14, Fact 2.27, Claim 4.26-c1, Claim 4.26-c5 | proof: book *)
Theorem fagt_4_26_c15:
  !(Cat : ('o,'m) cat) M A B Cc D A' B' Cc' D' m f n g m' f' n' g' a b c d.
    is_category Cat /\
    is_weak_adhesive_hlr_category Cat M /\
    A IN Cat.obj /\ B IN Cat.obj /\ Cc IN Cat.obj /\ D IN Cat.obj /\
    A' IN Cat.obj /\ B' IN Cat.obj /\ Cc' IN Cat.obj /\ D' IN Cat.obj /\
    m IN Cat.hom A B /\ f IN Cat.hom A Cc /\ n IN Cat.hom Cc D /\ g IN Cat.hom B D /\
    m' IN Cat.hom A' B' /\ f' IN Cat.hom A' Cc' /\ n' IN Cat.hom Cc' D' /\
    g' IN Cat.hom B' D' /\
    a IN Cat.hom A' A /\ b IN Cat.hom B' B /\ c IN Cat.hom Cc' Cc /\ d IN Cat.hom D' D /\
    Cat.comp A B D g m = Cat.comp A Cc D n f /\
    Cat.comp A' B' D' g' m' = Cat.comp A' Cc' D' n' f' /\
    Cat.comp A' A B m a = Cat.comp A' B' B b m' /\
    Cat.comp A' A Cc f a = Cat.comp A' Cc' Cc c f' /\
    Cat.comp Cc' Cc D n c = Cat.comp Cc' D' D d n' /\
    Cat.comp B' B D g b = Cat.comp B' D' D d g' /\
    m IN M /\ f IN M /\ n IN M /\ g IN M /\
    m' IN M /\ f' IN M /\ n' IN M /\ g' IN M /\
    is_pullback Cat (A',B',Cc',D') (n',g') (m',f') /\
    is_pushout Cat (Cc',D',Cc,D) (n',c) (n,d) /\
    is_pushout Cat (B',D',B,D) (g',b) (g,d) /\
    is_pullback Cat (A,B,Cc,D) (n,g) (m,f) ==>
    is_pullback Cat (A,B,Cc,D) (n,g) (m,f) /\
    is_pullback Cat (Cc',D',Cc,D) (n,d) (n',c) /\
    is_pullback Cat (A',B',Cc',D') (n',g') (m',f') /\
    is_pullback Cat (A',B',A,B) (m,b) (m',a) /\
    n' IN M /\ n IN M /\ m IN M /\
    is_weak_vk_square Cat M B' D' B D g' b d g
Proof
  rpt gen_tac >> strip_tac >>
  `is_pullback Cat (Cc',D',Cc,D) (n,d) (n',c)` by
    (mp_tac (Q.SPECL [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`,
       `m`,`f`,`n`,`g`,`m'`,`f'`,`n'`,`g'`,`a`,`b`,`c`,`d`] fagt_4_26_c14) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac) >>
  `is_weak_vk_square Cat M B' D' B D g' b d g` by
    (qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     first_x_assum irule >> simp[]) >>
  (* composite of top and flipped front left *)
  `is_pullback Cat (Cc',Cc,D',D) (d,n) (c,n')` by
    metis_tac[fagt_4_26_c1_aux_1] >>
  `is_pullback Cat (A',B',Cc',D') (n',g') (m',f')` by simp[] >>
  `is_pullback Cat (A',Cc',B',D') (g',n') (f',m')` by
    metis_tac[fagt_4_26_c1_aux_1] >>
  `is_pullback Cat (A',Cc,B',D) (Cat.comp B' D' D d g', n)
     (Cat.comp A' Cc' Cc c f', m')` by
    (irule (el 2 (CONJUNCTS fagt_2_27)) >> simp[] >>
     qexists_tac `n'` >> simp[]) >>
  `is_pullback Cat (A',Cc,B',D) (Cat.comp B' B D g b, n)
     (Cat.comp A' A Cc f a, m')` by metis_tac[] >>
  `is_pullback Cat (A,Cc,B,D) (g,n) (f,m)` by
    metis_tac[fagt_4_26_c1_aux_1] >>
  `is_pullback Cat (A',A,B',B) (b,m) (a,m')` by
    (irule (el 3 (CONJUNCTS fagt_2_27)) >> simp[] >>
     qexistsl_tac [`Cc`,`D`,`f`,`g`,`n`] >> simp[]) >>
  metis_tac[fagt_4_26_c1_aux_1]
QED
