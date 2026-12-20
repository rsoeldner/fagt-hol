Theory hlr4_26c14

Ancestors hlr4_13 hlr4_26c1 hlr4_26c7 catA_1 catA_1b graph2_2 graph2_2b pred_set

(* Claim 4.26-c14 p96 l5 | deps: Claim 4.26-c7 | proof: book *)
Theorem fagt_4_26_c14:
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
    is_pushout Cat (B',D',B,D) (g',b) (g,d) ==>
    is_pullback Cat (Cc',D',Cc,D) (n,d) (n',c) /\
    is_pullback Cat (B',D',B,D) (g,d) (g',b)
Proof
  rpt strip_tac
  >- (`is_pushout Cat (Cc',Cc,D',D) (c,n') (d,n)` by metis_tac[fagt_4_26_c1] >>
      `is_pullback Cat (Cc',Cc,D',D) (d,n) (c,n')` by metis_tac[fagt_4_26_c7] >>
      metis_tac[fagt_4_26_c1])
  >> `is_pushout Cat (B',B,D',D) (b,g') (d,g)` by metis_tac[fagt_4_26_c1] >>
  `is_pullback Cat (B',B,D',D) (d,g) (b,g')` by metis_tac[fagt_4_26_c7] >>
  metis_tac[fagt_4_26_c1]
QED
