Theory hlr4_15

Ancestors hlr4_15c1 hlr4_15c2 hlr4_15c3 hlr4_15c4

(* parts 1-4 of Thm 4.15 are fagt_4_15_c1 .. fagt_4_15_c4 *)
(* Thm 4.15 p88 l34 | deps: Def 4.1, Def 4.9, Def 4.13, Def A.4, Def A.7, Def A.36, Def A.41, Fact A.37, Fact A.43 | proof: book *)
Theorem fagt_4_15:
  (!(C : ('o1,'m1) cat) (D : ('o2,'m2) cat) M1 M2.
    is_category C /\ is_category D ==>
    (is_adhesive_hlr_category C M1 /\ is_adhesive_hlr_category D M2 ==>
     is_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2)) /\
    (is_weak_adhesive_hlr_category C M1 /\
     is_weak_adhesive_hlr_category D M2 ==>
     is_weak_adhesive_hlr_category (prod_cat C D) (M1 CROSS M2))) /\
  (!(C : ('o,'m) cat) X M.
    is_category C /\ X IN C.obj ==>
    (is_adhesive_hlr_category C M ==>
     is_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}) /\
    (is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (slice_cat C X) {N | FST (SND N) IN M}) /\
    (is_adhesive_hlr_category C M /\
     (!B Cc D f g.
        B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
        f IN C.hom Cc D /\ g IN C.hom B D ==>
        ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) ==>
     is_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M}) /\
    (is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (coslice_cat C X) {N | FST (SND N) IN M})) /\
    ((!(X : ('m1,'o1) cat) (C : ('m2,'o2) cat) M.
     is_category X /\ is_category C /\ is_weak_adhesive_hlr_category C M ==>
     is_weak_adhesive_hlr_category (functor_cat X C) (m_fun_trans X M)) /\
  (!(X : ('m1,'o1) cat) (C : ('m2,'o2) cat) M.
     is_category X /\ is_category C /\ is_adhesive_hlr_category C M /\
     (!B Cc D f g.
        B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
        f IN C.hom Cc D /\ g IN C.hom B D ==>
        ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) ==>
     is_adhesive_hlr_category (functor_cat X C) (m_fun_trans X M))) /\
  (!A B C Fn Gn Idx M1 M2.
    is_category A /\ is_category B /\ is_category C /\
    is_functor A C Fn /\ is_functor B C Gn /\
  (!a0 a1 a2 a3 m f n g.
       is_pushout A (a0,a1,a2,a3) (m,f) (n,g) /\ m IN M1 ==>
       is_pushout C (Fn.fobj a0,Fn.fobj a1,Fn.fobj a2,Fn.fobj a3)
         (Fn.fmor a0 a1 m,Fn.fmor a0 a2 f) (Fn.fmor a2 a3 n,Fn.fmor a1 a3 g)) ==>
    (is_adhesive_hlr_category A M1 /\ is_adhesive_hlr_category B M2 /\
     (!a0 a1 a2 f g.
        a0 IN A.obj /\ a1 IN A.obj /\ a2 IN A.obj /\
        f IN A.hom a2 a0 /\ g IN A.hom a1 a0 ==>
        ?a3 f' g'. is_pullback A (a3,a1,a2,a0) (f,g) (f',g')) /\
     (!b0 b1 b2 f g.
        b0 IN B.obj /\ b1 IN B.obj /\ b2 IN B.obj /\
        f IN B.hom b2 b0 /\ g IN B.hom b1 b0 ==>
        ?b3 f' g'. is_pullback B (b3,b1,b2,b0) (f,g) (f',g')) /\
     (!b0 b1 b2 b3 f g f' g'.
        is_pullback B (b3,b1,b2,b0) (f,g) (f',g') ==>
        is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
          (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
     is_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)) /\
    (is_weak_adhesive_hlr_category A M1 /\
     is_weak_adhesive_hlr_category B M2 /\
     (!b0 b1 b2 b3 f g f' g'.
        is_pullback B (b3,b1,b2,b0) (f,g) (f',g') /\ f IN M2 ==>
        is_pullback C (Gn.fobj b3,Gn.fobj b1,Gn.fobj b2,Gn.fobj b0)
          (Gn.fmor b2 b0 f,Gn.fmor b1 b0 g) (Gn.fmor b3 b1 f',Gn.fmor b3 b2 g')) ==>
     is_weak_adhesive_hlr_category (fagt_A_41 A B C Fn Gn Idx) (M1 CROSS M2)))
Proof
  rpt conj_tac >>
  FIRST (map MATCH_ACCEPT_TAC
    ([fagt_4_15_c1, fagt_4_15_c2] @ CONJUNCTS fagt_4_15_c3 @ [fagt_4_15_c4]))
QED
