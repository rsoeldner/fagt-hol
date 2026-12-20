Theory hlr4_26c17

Ancestors hlr4_13 hlr4_26c1 hlr4_26c7 hlr4_26c14 hlr4_26c16 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c17 p96 l5 | deps: Claim 4.26-c1, Claim 4.26-c5, Claim 4.26-c16 | proof: own *)
Theorem fagt_4_26_c17:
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
    (* cube (3) of Claim 4.26-c14: top pullback, front faces pushouts *)
    is_pullback Cat (A',B',Cc',D') (n',g') (m',f') /\
    is_pushout Cat (Cc',D',Cc,D) (n',c) (n,d) /\
    is_pushout Cat (B',D',B,D) (g',b) (g,d) /\
    (* bottom of cube (3) a pullback *)
    is_pullback Cat (A,B,Cc,D) (n,g) (m,f) ==>
    is_pushout Cat (A',B',A,B) (m',a) (m,b)
Proof
  rpt gen_tac >> strip_tac >>
  `is_pushout Cat (A',Cc',A,Cc) (f',a) (f,c)` by
    (mp_tac (Q.SPECL [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`,
       `m`,`f`,`n`,`g`,`m'`,`f'`,`n'`,`g'`,`a`,`b`,`c`,`d`] fagt_4_26_c16) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  mp_tac (Q.SPECL [`Cat`,`M`,`A`,`B`,`Cc`,`D`,`A'`,`B'`,`Cc'`,`D'`,
     `m`,`f`,`n`,`g`,`m'`,`f'`,`n'`,`g'`,`a`,`b`,`c`,`d`] fagt_4_26_c14) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `is_pushout Cat (A',A,Cc',Cc) (a,f') (c,f)` by
    (qspecl_then [`Cat`,`A'`,`Cc'`,`A`,`Cc`,`f'`,`a`,`f`,`c`] mp_tac
       fagt_4_26_c1 >> simp[]) >>
  `is_pullback Cat (A',A,Cc',Cc) (c,f) (a,f')` by
    metis_tac[fagt_4_26_c7] >>
  `is_pullback Cat (B',B,D',D) (d,g) (b,g')` by
    (irule fagt_4_26_c1_aux_1 >> simp[]) >>
  `is_weak_vk_square Cat M Cc' D' Cc D n' c d n` by
    (qpat_x_assum `is_weak_adhesive_hlr_category Cat M`
       (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
     first_x_assum irule >> simp[]) >>
  qpat_x_assum `is_weak_vk_square _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_wvk_def]) >>
  first_x_assum (qspecl_then [`A'`,`B'`,`A`,`B`,`f'`,`g'`,`f`,`g`,
     `m'`,`a`,`b`,`m`] mp_tac) >>
  impl_tac >- simp[] >>
  simp[]
QED
