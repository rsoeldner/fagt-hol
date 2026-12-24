Theory hlr5_18

Ancestors hlr5_12 hlr5_16 hlr5_14 hlr5_9 hlr5_8 hlr5_2 hlr5_1 hlr4_13 hlr4_4 hlr4_26 hlr4_26c23 hlr4_26c13 hlr4_26c1 catA_29 catA_1b catA_1 graph2_2 pred_set

(* aux for 5.18: parallel independence is symmetric, used for G => H_2 => G' in the analysis *)
Theorem fagt_5_18_aux_par_sym:
  !C M p1 p2 G D1 H1 D2 H2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_parallel_independent C M p1 p2 (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
    is_parallel_independent C M p2 p1 (G,D2,H2) (m2,k2,n2,f2,g2) (D1,H1) (m1,k1,n1,f1,g1)
Proof
  rpt gen_tac >> PairCases_on `p1` >> PairCases_on `p2` >>
  rw[fagt_5_9_par_def] >> metis_tac[]
QED

val fagt_5_18_side_tac =
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (first_assum (ACCEPT_TAC o SYM)) >>
  TRY REFL_TAC >> asm_rewrite_tac [];

(* aux for 5.18 *)
Theorem fagt_5_18_aux_1:
  !(C : ('o,'m) cat) M A1 B1 Cc D2 E f1 a1 c2 d2 e1.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    f1 IN M /\ Cc IN C.obj /\ a1 IN C.hom A1 Cc /\ c2 IN C.hom Cc D2 /\
    is_pushout C (A1,B1,D2,E) (f1, C.comp A1 Cc D2 c2 a1) (d2,e1) ==>
    ?D1 b1 c1 d1.
      is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
      is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1) /\
      d1 IN C.hom D1 E /\
      C.comp B1 D1 E d1 b1 = e1 /\
      C.comp Cc D1 E d1 c1 = C.comp Cc D2 E d2 c2
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  qspecl_then [`C`,`M`,`A1`,`B1`,`Cc`,`f1`,`a1`] mp_tac fagt_5_12_aux_po_ex >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`D1`,`c1`,`b1`] assume_tac) >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  `C.comp Cc D2 E d2 c2 IN C.hom Cc E` by metis_tac [fagt_5_12_aux_comp_hom] >>
  `C.comp A1 Cc E (C.comp Cc D2 E d2 c2) a1 =
   C.comp A1 D2 E d2 (C.comp A1 Cc D2 c2 a1)`
    by (irule fagt_5_12_aux_assoc >> asm_rewrite_tac []) >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`a1`,`c1`,`b1`,`E`,`e1`,
               `C.comp Cc D2 E d2 c2`] mp_tac fagt_A_29_aux_6 >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `d1` strip_assume_tac) >>
  qexistsl_tac [`D1`,`b1`,`c1`,`d1`] >> asm_rewrite_tac [] >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`D2`,`E`,`f1`,`a1`,`c1`,`b1`,`c2`,
               `d2`,`d1`] mp_tac fagt_5_12_aux_po_decomp >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then ACCEPT_TAC
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_2:
  !(C : ('o,'m) cat) M K1 L1 D1 K2 L2 D2 G l1 k1 f1 m1 l2 k2 f2 m2 i1 i2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
    is_pushout C (K2,L2,D2,G) (l2,k2) (f2,m2) /\
    l1 IN M /\ l2 IN M /\
    i1 IN C.hom L1 D2 /\ i2 IN C.hom L2 D1 /\
    C.comp L1 D2 G f2 i1 = m1 /\ C.comp L2 D1 G f1 i2 = m2 ==>
    ?D0 pk1 pk2 j1 j2.
      D0 IN C.obj /\ pk1 IN C.hom D0 D1 /\ pk2 IN C.hom D0 D2 /\
      j1 IN C.hom K1 D0 /\ j2 IN C.hom K2 D0 /\
      C.comp K1 D0 D1 pk1 j1 = k1 /\ C.comp K2 D0 D2 pk2 j2 = k2 /\
      is_pushout C (K1,L1,D0,D2) (l1,j1) (pk2,i1) /\
      is_pushout C (K2,L2,D0,D1) (l2,j2) (pk1,i2)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  imp_res_tac fagt_A_29_aux_5 >>
  `f1 IN M /\ f2 IN M`
    by metis_tac[fagt_5_12_aux_po_M1] >>
  `?D0 pk1 pk2. is_pullback C (D0,D1,D2,G) (f2,f1) (pk1,pk2)`
    by metis_tac[fagt_5_12_aux_pb_ex] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pullback C (D0,D1,D2,G) (f2,f1) (pk1,pk2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_22_def] th)) >>
  `?j1. j1 IN C.hom K1 D0 /\
        C.comp K1 D0 D1 pk1 j1 = k1 /\
        C.comp K1 D0 D2 pk2 j1 = C.comp K1 L1 D2 i1 l1`
    by (
      qpat_assum `!X h k. X IN C.obj /\ h IN C.hom X D1 /\
          k IN C.hom X D2 /\
          C.comp X D2 G f2 k = C.comp X D1 G f1 h ==> _`
        (qspecl_then [`K1`, `k1`, `C.comp K1 L1 D2 i1 l1`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `?j2. j2 IN C.hom K2 D0 /\
        C.comp K2 D0 D1 pk1 j2 = C.comp K2 L2 D1 i2 l2 /\
        C.comp K2 D0 D2 pk2 j2 = k2`
    by (
      qpat_assum `!X h k. X IN C.obj /\ h IN C.hom X D1 /\
          k IN C.hom X D2 /\
          C.comp X D2 G f2 k = C.comp X D1 G f1 h ==> _`
        (qspecl_then [`K2`, `C.comp K2 L2 D1 i2 l2`, `k2`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K1,D1,L1,G) (k1,l1) (m1,f1)`
    by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K2,D2,L2,G) (k2,l2) (m2,f2)`
    by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K1,D0,L1,D2) (j1,l1) (i1,pk2) /\
   is_pushout C (D0,D1,D2,G) (pk1,pk2) (f2,f1)`
    by (
      qspecl_then [`C`,`M`,`K1`,`D0`,`L1`,`D2`,`D1`,`G`,
                    `j1`,`l1`,`pk2`,`i1`,`pk1`,`f1`,`f2`]
        mp_tac fagt_4_26_c13 >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `is_pullback C (D0,D2,D1,G) (f1,f2) (pk2,pk1)`
    by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (K2,D0,L2,D1) (j2,l2) (i2,pk1)`
    by (
      qspecl_then [`C`,`M`,`K2`,`D0`,`L2`,`D1`,`D2`,`G`,
                    `j2`,`l2`,`pk1`,`i2`,`pk2`,`f2`,`f1`]
        mp_tac fagt_4_26_c13 >>
      impl_tac >- (rpt conj_tac >> metis_tac[]) >>
      strip_tac >> metis_tac[])
  >>
  qexistsl_tac [`D0`,`pk1`,`pk2`,`j1`,`j2`] >> asm_rewrite_tac [] >>
  conj_tac >> irule fagt_5_12_aux_po_trans >> asm_rewrite_tac []
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_3:
  !(C : ('o,'m) cat) M A1 A12 B1 B12 Cc E iA1 iB1 f1 f12 abar ebar c.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ f1 IN M /\
    A1 IN C.obj /\ A12 IN C.obj /\ B1 IN C.obj /\ B12 IN C.obj /\
    Cc IN C.obj /\ E IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f1 IN C.hom A1 B1 /\ f12 IN C.hom A12 B12 /\
    abar IN C.hom A12 Cc /\ ebar IN C.hom B12 E /\ c IN C.hom Cc E /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A12 Cc E c abar = C.comp A12 B12 E ebar f12 ==>
    ?D1 b1 c1 d1.
      is_pushout C (A1,B1,Cc,D1)
        (f1, C.comp A1 A12 Cc abar iA1) (c1,b1) /\
      d1 IN C.hom D1 E /\
      C.comp B1 D1 E d1 b1 = C.comp B1 B12 E ebar iB1 /\
      C.comp Cc D1 E d1 c1 = c
Proof
  rpt strip_tac >>
  `C.comp A1 A12 Cc abar iA1 IN C.hom A1 Cc /\
   C.comp B1 B12 E ebar iB1 IN C.hom B1 E`
    by metis_tac [fagt_5_12_aux_comp_hom] >>
  qspecl_then [`C`,`M`,`A1`,`B1`,`Cc`,`f1`,`C.comp A1 A12 Cc abar iA1`]
    mp_tac fagt_5_12_aux_po_ex >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`D1`,`c1`,`b1`] assume_tac) >>
  qspecl_then [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`E`,`iA1`,`iB1`,`f1`,`f12`,
               `abar`,`ebar`,`C.comp A1 A12 Cc abar iA1`,`c`]
    mp_tac fagt_A_29_aux_19 >>
  impl_tac >- fagt_5_18_side_tac >> strip_tac >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`C.comp A1 A12 Cc abar iA1`,
               `c1`,`b1`,`E`,`C.comp B1 B12 E ebar iB1`,`c`]
    mp_tac fagt_A_29_aux_6 >>
  impl_tac >- fagt_5_18_side_tac >>
  disch_then (qx_choose_then `d1` strip_assume_tac) >>
  qexistsl_tac [`D1`,`b1`,`c1`,`d1`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 5.18: Lem A.29 part 2 with pushouts along M only *)
Theorem fagt_5_18_aux_4:
  !(C : ('o,'m) cat) M A1 A2 B1 B2 A12 B12 iA1 iA2 iB1 iB2 f1 f2 f12 Cc E
     abar ebar c.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    f1 IN M /\ f2 IN M /\
    is_coproduct C (A1,A2,A12) (iA1,iA2) /\
    is_coproduct C (B1,B2,B12) (iB1,iB2) /\
    f1 IN C.hom A1 B1 /\ f2 IN C.hom A2 B2 /\
    f12 IN C.hom A12 B12 /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A2 A12 B12 f12 iA2 = C.comp A2 B2 B12 iB2 f2 /\
    is_pushout C (A12,B12,Cc,E) (f12,abar) (c,ebar) ==>
    ?D1 D2 b1 b2 c1 c2 d1 d2.
      is_pushout C (A1,B1,Cc,D1)
        (f1, C.comp A1 A12 Cc abar iA1) (c1,b1) /\
      is_pushout C (A2,B2,Cc,D2)
        (f2, C.comp A2 A12 Cc abar iA2) (c2,b2) /\
      is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1) /\
      C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
      C.comp B2 B12 E ebar iB2 = C.comp B2 D2 E d2 b2 /\
      c = C.comp Cc D1 E d1 c1 /\
      c = C.comp Cc D2 E d2 c2
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  imp_res_tac fagt_A_29_aux_7 >>
  qspecl_then [`C`,`M`,`A1`,`A12`,`B1`,`B12`,`Cc`,`E`,`iA1`,`iB1`,`f1`,
               `f12`,`abar`,`ebar`,`c`] mp_tac fagt_5_18_aux_3 >>
  impl_tac >- fagt_5_18_side_tac >>
  disch_then (qx_choosel_then [`D1`,`b1`,`c1`,`d1`] strip_assume_tac) >>
  qspecl_then [`C`,`M`,`A2`,`A12`,`B2`,`B12`,`Cc`,`E`,`iA2`,`iB2`,`f2`,
               `f12`,`abar`,`ebar`,`c`] mp_tac fagt_5_18_aux_3 >>
  impl_tac >- fagt_5_18_side_tac >>
  disch_then (qx_choosel_then [`D2`,`b2`,`c2`,`d2`] strip_assume_tac) >>
  qexistsl_tac [`D1`,`D2`,`b1`,`b2`,`c1`,`c2`,`d1`,`d2`] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (first_assum (ACCEPT_TAC o SYM)) >>
  qspecl_then [`C`,`A1`,`A2`,`B1`,`B2`,`Cc`,`D1`,`D2`,`E`,`A12`,`B12`,
               `iA1`,`iA2`,`iB1`,`iB2`,`C.comp A1 A12 Cc abar iA1`,
               `C.comp A2 A12 Cc abar iA2`,`f1`,`f2`,`b1`,`b2`,
               `c1`,`c2`,`d1`,`d2`,`c`,`f12`,`abar`,`ebar`]
    mp_tac fagt_A_29_aux_22 >>
  impl_tac
  >- (rpt conj_tac >>
      TRY REFL_TAC >>
      TRY (first_assum ACCEPT_TAC) >>
      first_assum (ACCEPT_TAC o SYM)) >>
  disch_then ACCEPT_TAC
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_5:
  !(C : ('o,'m) cat) M L K0 R l r G D H m k n f g.
    is_production C M L K0 R l r /\
    is_pushout C (K0,L,D,G) (l,k) (f,m) /\
    is_pushout C (K0,R,D,H) (r,k) (g,n) ==>
    is_direct_trans C M (L,K0,R,l,r) (G,D,H) (m,k,n,f,g)
Proof
  rpt strip_tac >> imp_res_tac fagt_A_29_aux_5 >>
  asm_rewrite_tac [fagt_5_2_def]
QED

fun fagt_5_18_use th args =
  qspecl_then args mp_tac th >> impl_tac >- fagt_5_18_side_tac;

(* aux for 5.18: synthesis on pushouts, steps 1-5 *)
Theorem fagt_5_18_aux_6:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
     iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G' m1 k1 f1 g1 k2 n2 f2 g2 i j.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) /\
    is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
    is_pushout C (K1,R1,D1,H1) (r1,k1) (g1, C.comp R1 D2 H1 f2 i) /\
    is_pushout C (K2,L2,D2,H1) (l2,k2) (f2, C.comp L2 D1 H1 g1 j) /\
    is_pushout C (K2,R2,D2,G') (r2,k2) (g2,n2) /\
    i IN C.hom R1 D2 /\ j IN C.hom L2 D1 ==>
    ?D m k n d e.
      is_pushout C (K0,L,D,G) (l,k) (d,m) /\
      is_pushout C (K0,R,D,G') (r,k) (e,n) /\
      C.comp L1 L G m iL1 = m1 /\
      C.comp L2 L G m iL2 = C.comp L2 D1 G f1 j /\
      C.comp R1 R G' n iR1 = C.comp R1 D2 G' g2 i /\
      C.comp R2 R G' n iR2 = n2
Proof
  rpt strip_tac >>
  qpat_x_assum `is_parallel_production _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_16_def, fagt_5_1_def]) >>
  (* 1, 2 *)
  fagt_5_18_use fagt_5_18_aux_2
    [`C`,`M`,`K1`,`R1`,`D1`,`K2`,`L2`,`D2`,`H1`,`r1`,`k1`,`g1`,
     `C.comp R1 D2 H1 f2 i`,`l2`,`k2`,`f2`,`C.comp L2 D1 H1 g1 j`,`i`,`j`] >>
  disch_then (qx_choosel_then [`D0`,`pk1`,`pk2`,`j1`,`j2`] strip_assume_tac) >>
  qpat_x_assum `C.comp K1 D0 D1 pk1 j1 = k1` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `C.comp K2 D0 D2 pk2 j2 = k2` (SUBST_ALL_TAC o SYM) >>
  fagt_5_18_use fagt_5_18_aux_1
    [`C`,`M`,`K1`,`L1`,`D0`,`D1`,`G`,`l1`,`j1`,`pk1`,`f1`,`m1`] >>
  disch_then (qx_choosel_then [`X1`,`b1`,`c1`,`d1`] strip_assume_tac) >>
  fagt_5_18_use fagt_5_18_aux_1
    [`C`,`M`,`K2`,`R2`,`D0`,`D2`,`G'`,`r2`,`j2`,`pk2`,`g2`,`n2`] >>
  disch_then (qx_choosel_then [`Y2`,`b2`,`c2`,`d2`] strip_assume_tac) >>
  imp_res_tac fagt_A_29_aux_5 >>
  `C.comp L2 D1 G f1 j IN C.hom L2 G /\ C.comp R1 D2 G' g2 i IN C.hom R1 G'`
    by (conj_tac >> irule fagt_5_12_aux_comp_hom >> asm_rewrite_tac []) >>
  fagt_5_18_use fagt_A_29_aux_8
    [`C`,`K1`,`K2`,`K0`,`iK1`,`iK2`,`D0`,`j1`,`j2`] >>
  disch_then (qx_choose_then `kk` strip_assume_tac) >>
  fagt_5_18_use fagt_A_29_aux_8
    [`C`,`L1`,`L2`,`L`,`iL1`,`iL2`,`G`,`m1`,`C.comp L2 D1 G f1 j`] >>
  disch_then (qx_choose_then `m` strip_assume_tac) >>
  fagt_5_18_use fagt_A_29_aux_8
    [`C`,`R1`,`R2`,`R`,`iR1`,`iR2`,`G'`,`C.comp R1 D2 G' g2 i`,`n2`] >>
  disch_then (qx_choose_then `n` strip_assume_tac) >>
  `is_pushout C (D0,D2,Y2,G') (pk2,c2) (d2,g2)`
    by (irule fagt_5_12_aux_po_trans >> asm_rewrite_tac []) >>
  (* 3 *)
  fagt_5_18_use fagt_A_29_aux_21
    [`C`,`K1`,`K2`,`L1`,`L2`,`D0`,`X1`,`D1`,`G`,`K0`,`L`,
     `iK1`,`iK2`,`iL1`,`iL2`,`j1`,`j2`,`l1`,`l2`,`b1`,`j`,
     `c1`,`pk1`,`d1`,`f1`,`C.comp D0 D1 G f1 pk1`,`l`,`kk`,`m`] >>
  strip_tac >>
  (* 4 *)
  fagt_5_18_use fagt_A_29_aux_21
    [`C`,`K1`,`K2`,`R1`,`R2`,`D0`,`D2`,`Y2`,`G'`,`K0`,`R`,
     `iK1`,`iK2`,`iR1`,`iR2`,`j1`,`j2`,`r1`,`r2`,`i`,`b2`,
     `pk2`,`c2`,`g2`,`d2`,`C.comp D0 D2 G' g2 pk2`,`r`,`kk`,`n`] >>
  strip_tac >>
  (* 5 *)
  qexistsl_tac [`D0`,`m`,`kk`,`n`,`C.comp D0 D1 G f1 pk1`,
                `C.comp D0 D2 G' g2 pk2`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

fun fagt_5_18_paste args =
  fagt_5_18_use fagt_5_12_aux_po_paste args >> strip_tac;

(* aux for 5.18: analysis on butterflies, steps 7-8 *)
Theorem fagt_5_18_aux_7:
  !(C : ('o,'m) cat) M K1 L1 R1 K2 L2 R2 D X1 X2 Y1 Y2 G G'
     l1 r1 l2 r2 a1 a2 b1 b2 c1 c2 d1 d2 t1 t2 h1 h2 q1 q2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ r1 IN M /\
    is_pushout C (K1,L1,D,X1) (l1,a1) (c1,b1) /\
    is_pushout C (K2,L2,D,X2) (l2,a2) (c2,b2) /\
    is_pushout C (D,X1,X2,G) (c1,c2) (d2,d1) /\
    is_pushout C (K1,R1,D,Y1) (r1,a1) (h1,t1) /\
    is_pushout C (K2,R2,D,Y2) (r2,a2) (h2,t2) /\
    is_pushout C (D,Y1,Y2,G') (h1,h2) (q2,q1) ==>
    ?H1 u v.
      is_pushout C (K1,L1,X2,G) (l1, C.comp K1 D X2 c2 a1)
        (d2, C.comp L1 X1 G d1 b1) /\
      is_pushout C (K1,R1,X2,H1) (r1, C.comp K1 D X2 c2 a1)
        (u, C.comp R1 Y1 H1 v t1) /\
      is_pushout C (K2,L2,Y1,H1) (l2, C.comp K2 D Y1 h1 a2)
        (v, C.comp L2 X2 H1 u b2) /\
      is_pushout C (K2,R2,Y1,G') (r2, C.comp K2 D Y1 h1 a2)
        (q1, C.comp R2 Y2 G' q2 t2)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_A_29_aux_5 >>
  fagt_5_18_use fagt_5_12_aux_po_M1
    [`C`,`M`,`K1`,`R1`,`D`,`Y1`,`r1`,`a1`,`h1`,`t1`] >> strip_tac >>
  fagt_5_18_use fagt_5_12_aux_po_ex [`C`,`M`,`D`,`Y1`,`X2`,`h1`,`c2`] >>
  disch_then (qx_choosel_then [`H1`,`u`,`v`] assume_tac) >>
  `is_pushout C (D,X2,Y1,H1) (c2,h1) (v,u)`
    by (irule fagt_5_12_aux_po_trans >> asm_rewrite_tac []) >>
  `is_pushout C (D,Y2,Y1,G') (h2,h1) (q1,q2)`
    by (irule fagt_5_12_aux_po_trans >> asm_rewrite_tac []) >>
  fagt_5_18_paste [`C`,`K1`,`L1`,`D`,`X1`,`X2`,`G`,`l1`,`a1`,`c1`,`b1`,
                   `c2`,`d2`,`d1`] >>
  fagt_5_18_paste [`C`,`K1`,`R1`,`D`,`Y1`,`X2`,`H1`,`r1`,`a1`,`h1`,`t1`,
                   `c2`,`u`,`v`] >>
  fagt_5_18_paste [`C`,`K2`,`L2`,`D`,`X2`,`Y1`,`H1`,`l2`,`a2`,`c2`,`b2`,
                   `h1`,`v`,`u`] >>
  fagt_5_18_paste [`C`,`K2`,`R2`,`D`,`Y2`,`Y1`,`G'`,`r2`,`a2`,`h2`,`t2`,
                   `h1`,`q1`,`q2`] >>
  qexistsl_tac [`H1`,`u`,`v`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 5.18: a parallel step (m,n) and a sequence G => H1 => G' have the same matches *)
Definition fagt_5_18_corr_def:
  par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G') (m,n)
      (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) <=>
    C.comp L1 L G m iL1 = m1 /\ C.comp R2 R G' n iR2 = n2 /\
    ?i j. i IN C.hom R1 D2 /\ j IN C.hom L2 D1 /\
          C.comp R1 D2 H1 f2 i = n1 /\ C.comp L2 D1 H1 g1 j = m2 /\
          C.comp L2 L G m iL2 = C.comp L2 D1 G f1 j /\
          C.comp R1 R G' n iR1 = C.comp R1 D2 G' g2 i
End

(* aux for 5.18: synthesis *)
Theorem fagt_5_18_aux_syn:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
     iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G' m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) /\
    is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    ?D m k n d e.
      is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
      par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G') (m,n)
        (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)
Proof
  rpt strip_tac >>
  qpat_x_assum `is_sequential_independent _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_9_def, fagt_5_2_def]) >>
  qpat_x_assum `_ = n1` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = m2` (SUBST_ALL_TAC o SYM) >>
  fagt_5_18_use fagt_5_18_aux_6
    [`C`,`M`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`L`,`K0`,`R`,
     `l`,`r`,`iL1`,`iL2`,`iK1`,`iK2`,`iR1`,`iR2`,`G`,`D1`,`H1`,`D2`,`G'`,
     `m1`,`k1`,`f1`,`g1`,`k2`,`n2`,`f2`,`g2`,`i`,`j`] >>
  disch_then (qx_choosel_then [`D`,`m`,`k`,`n`,`d`,`e`] strip_assume_tac) >>
  qexistsl_tac [`D`,`m`,`k`,`n`,`d`,`e`] >>
  `is_production C M L K0 R l r`
    by (qpat_x_assum `is_parallel_production _ _ _ _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [fagt_5_16_def])) >>
  asm_rewrite_tac [fagt_5_16_trans_def, fagt_5_18_corr_def] >>
  conj_tac
  >- (irule fagt_5_18_aux_5 >> asm_rewrite_tac []) >>
  qexistsl_tac [`i`,`j`] >> asm_rewrite_tac []
QED

(* aux for 5.18: one sequence of the analysis *)
Theorem fagt_5_18_aux_8:
  !(C : ('o,'m) cat) M K1 L1 R1 K2 L2 R2 D X1 X2 Y1 Y2 G G'
     l1 r1 l2 r2 a1 a2 b1 b2 c1 c2 d1 d2 t1 t2 h1 h2 q1 q2.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_production C M L1 K1 R1 l1 r1 /\ is_production C M L2 K2 R2 l2 r2 /\
    is_pushout C (K1,L1,D,X1) (l1,a1) (c1,b1) /\
    is_pushout C (K2,L2,D,X2) (l2,a2) (c2,b2) /\
    is_pushout C (D,X1,X2,G) (c1,c2) (d2,d1) /\
    is_pushout C (K1,R1,D,Y1) (r1,a1) (h1,t1) /\
    is_pushout C (K2,R2,D,Y2) (r2,a2) (h2,t2) /\
    is_pushout C (D,Y1,Y2,G') (h1,h2) (q2,q1) ==>
    ?H1 u v.
      is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (G,X2,H1)
        (C.comp L1 X1 G d1 b1, C.comp K1 D X2 c2 a1, C.comp R1 Y1 H1 v t1,
         d2, u)
        (Y1,G')
        (C.comp L2 X2 H1 u b2, C.comp K2 D Y1 h1 a2, C.comp R2 Y2 G' q2 t2,
         v, q1)
Proof
  rpt strip_tac >>
  `r1 IN M` by fs [fagt_5_1_def] >>
  fagt_5_18_use fagt_5_18_aux_7
    [`C`,`M`,`K1`,`L1`,`R1`,`K2`,`L2`,`R2`,`D`,`X1`,`X2`,`Y1`,`Y2`,`G`,`G'`,
     `l1`,`r1`,`l2`,`r2`,`a1`,`a2`,`b1`,`b2`,`c1`,`c2`,`d1`,`d2`,`t1`,`t2`,
     `h1`,`h2`,`q1`,`q2`] >>
  disch_then (qx_choosel_then [`H1`,`u`,`v`] strip_assume_tac) >>
  qexistsl_tac [`H1`,`u`,`v`] >>
  imp_res_tac fagt_A_29_aux_5 >>
  asm_rewrite_tac [fagt_5_9_def, fagt_5_2_def] >>
  qexistsl_tac [`t1`,`b2`] >> asm_rewrite_tac []
QED

(* aux for 5.18: analysis *)
Theorem fagt_5_18_aux_ana:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
     iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
    (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G') (m,n)
         (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
    (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       is_sequential_independent C M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
         (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
       par_seq_corr C (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G') (m,n)
         (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_parallel_direct_trans _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o
     REWRITE_RULE [fagt_5_16_trans_def, fagt_5_16_def, fagt_5_2_def]) >>
  `l1 IN C.hom K1 L1 /\ r1 IN C.hom K1 R1 /\ l1 IN M /\ r1 IN M /\
   l2 IN C.hom K2 L2 /\ r2 IN C.hom K2 R2 /\ l2 IN M /\ r2 IN M /\
   l IN C.hom K0 L /\ r IN C.hom K0 R`
    by fs [fagt_5_1_def] >>
  (* 6 *)
  fagt_5_18_use fagt_5_18_aux_4
    [`C`,`M`,`K1`,`K2`,`L1`,`L2`,`K0`,`L`,`iK1`,`iK2`,`iL1`,`iL2`,
     `l1`,`l2`,`l`,`D`,`G`,`k`,`m`,`d`] >>
  disch_then (qx_choosel_then [`X1`,`X2`,`b1`,`b2`,`c1`,`c2`,`d1`,`d2`]
    strip_assume_tac) >>
  fagt_5_18_use fagt_5_18_aux_4
    [`C`,`M`,`K1`,`K2`,`R1`,`R2`,`K0`,`R`,`iK1`,`iK2`,`iR1`,`iR2`,
     `r1`,`r2`,`r`,`D`,`G'`,`k`,`n`,`e`] >>
  disch_then (qx_choosel_then [`Y1`,`Y2`,`t1`,`t2`,`h1`,`h2`,`q1`,`q2`]
    strip_assume_tac) >>
  `is_pushout C (D,X2,X1,G) (c2,c1) (d1,d2) /\
   is_pushout C (D,Y2,Y1,G') (h2,h1) (q1,q2)`
    by (conj_tac >> irule fagt_5_12_aux_po_trans >> asm_rewrite_tac []) >>
  imp_res_tac fagt_A_29_aux_5 >>
  conj_tac
  (* 7, 8 *)
  >- (fagt_5_18_use fagt_5_18_aux_8
        [`C`,`M`,`K1`,`L1`,`R1`,`K2`,`L2`,`R2`,`D`,`X1`,`X2`,`Y1`,`Y2`,`G`,
         `G'`,`l1`,`r1`,`l2`,`r2`,`C.comp K1 K0 D k iK1`,
         `C.comp K2 K0 D k iK2`,`b1`,`b2`,`c1`,`c2`,`d1`,`d2`,`t1`,`t2`,
         `h1`,`h2`,`q1`,`q2`] >>
      disch_then (qx_choosel_then [`H1`,`u`,`v`] assume_tac) >>
      qexistsl_tac [`H1`,`X2`,`Y1`,`C.comp L1 X1 G d1 b1`,
        `C.comp K1 D X2 c2 (C.comp K1 K0 D k iK1)`,`C.comp R1 Y1 H1 v t1`,
        `d2`,`u`,`C.comp L2 X2 H1 u b2`,
        `C.comp K2 D Y1 h1 (C.comp K2 K0 D k iK2)`,`C.comp R2 Y2 G' q2 t2`,
        `v`,`q1`] >>
      asm_rewrite_tac [fagt_5_18_corr_def] >>
      qexistsl_tac [`t1`,`b2`] >> asm_rewrite_tac []) >>
  fagt_5_18_use fagt_5_18_aux_8
    [`C`,`M`,`K2`,`L2`,`R2`,`K1`,`L1`,`R1`,`D`,`X2`,`X1`,`Y2`,`Y1`,`G`,
     `G'`,`l2`,`r2`,`l1`,`r1`,`C.comp K2 K0 D k iK2`,
     `C.comp K1 K0 D k iK1`,`b2`,`b1`,`c2`,`c1`,`d2`,`d1`,`t2`,`t1`,
     `h2`,`h1`,`q2`,`q1`] >>
  disch_then (qx_choosel_then [`H2`,`u`,`v`] assume_tac) >>
  qexistsl_tac [`H2`,`Y2`,`X1`,`C.comp L1 X1 H2 u b1`,
    `C.comp K1 D Y2 h2 (C.comp K1 K0 D k iK1)`,`C.comp R1 Y1 G' q1 t1`,
    `v`,`q2`,`C.comp L2 X2 G d2 b2`,
    `C.comp K2 D X1 c1 (C.comp K2 K0 D k iK2)`,`C.comp R2 Y2 H2 v t2`,
    `d1`,`u`] >>
  asm_rewrite_tac [fagt_5_18_corr_def] >>
  qexistsl_tac [`t2`,`b1`] >> asm_rewrite_tac []
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_9:
  !(C : ('o,'m) cat) M A B Cc f x y.
    is_weak_adhesive_hlr_category C M /\ f IN M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ f IN C.hom B Cc /\
    x IN C.hom A B /\ y IN C.hom A B /\
    C.comp A B Cc f x = C.comp A B Cc f y ==>
    x = y
Proof
  rpt strip_tac >>
  `mono C B Cc f` by metis_tac [fagt_4_13_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  first_x_assum irule >> asm_rewrite_tac [] >>
  qexists_tac `A` >> asm_rewrite_tac []
QED

(* aux for 5.18: the sequence determines the match and comatch of the parallel step *)
Theorem fagt_5_18_aux_10:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R
     iL1 iL2 iR1 iR2 G D1 H1 D2 G' m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 m n m' n'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_coproduct C (L1,L2,L) (iL1,iL2) /\
    is_coproduct C (R1,R2,R) (iR1,iR2) /\
    is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
    m IN C.hom L G /\ m' IN C.hom L G /\ n IN C.hom R G' /\ n' IN C.hom R G' /\
    par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G') (m,n)
      (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
    par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G') (m',n')
      (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
    m = m' /\ n = n'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_sequential_independent _ _ _ _ _ _ _ _`
    (strip_assume_tac o
     REWRITE_RULE [fagt_5_9_def, fagt_5_2_def, fagt_5_1_def]) >>
  rpt (qpat_x_assum `par_seq_corr _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_18_corr_def])) >>
  `g1 IN M /\ f2 IN M` by metis_tac [fagt_5_12_aux_po_M1] >>
  `j' = j''`
    by (irule fagt_5_18_aux_9 >>
        qexistsl_tac [`L2`,`D1`,`C`,`H1`,`M`,`g1`] >> asm_rewrite_tac []) >>
  `i' = i''`
    by (irule fagt_5_18_aux_9 >>
        qexistsl_tac [`R1`,`D2`,`C`,`H1`,`M`,`f2`] >> asm_rewrite_tac []) >>
  conj_tac >> irule fagt_A_29_aux_9
  >- (qexistsl_tac [`L1`,`L2`,`C`,`L`,`G`,`iL1`,`iL2`] >> asm_rewrite_tac [])
  >> qexistsl_tac [`R1`,`R2`,`C`,`R`,`G'`,`iR1`,`iR2`] >> asm_rewrite_tac []
QED

(* aux for 5.18: two direct transformations G => G' with the same match and comatch are isomorphic *)
Theorem fagt_5_18_aux_11:
  !(C : ('o,'m) cat) M L K0 R l r G D G' D' m k n d e k' d' e'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_direct_trans C M (L,K0,R,l,r) (G,D,G') (m,k,n,d,e) /\
    is_direct_trans C M (L,K0,R,l,r) (G,D',G') (m,k',n,d',e') ==>
    ?i j. iso C D D' i /\ iso C G' G' j /\
          C.comp K0 D D' i k = k' /\ C.comp D D' G d' i = d /\
          C.comp D G' G' j e = C.comp D D' G' e' i /\
          C.comp R G' G' j n = n
Proof
  rpt strip_tac >>
  rpt (qpat_x_assum `is_direct_trans _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_2_def, fagt_5_1_def])) >>
  fagt_5_18_use fagt_4_26_c23
    [`C`,`M`,`K0`,`L`,`D`,`D'`,`G`,`l`,`k`,`m`,`d`,`k'`,`d'`] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  fagt_5_18_use fagt_5_8_aux_1
    [`C`,`D`,`D'`,`G'`,`G'`,`i`,`K0`,`R`,`k`,`k'`,`r`,`e`,`n`,`e'`,`n`] >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  qexistsl_tac [`i`,`j`] >> asm_rewrite_tac []
QED

(* aux for 5.18: the parallel production exists (Def 5.16) *)
Theorem fagt_5_18_aux_12:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2.
    is_category C /\ has_M_compatible_coproducts C M /\
    is_production C M L1 K1 R1 l1 r1 /\ is_production C M L2 K2 R2 l2 r2 ==>
    ?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
      is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
        (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)
Proof
  rpt strip_tac >>
  qpat_x_assum `has_M_compatible_coproducts C M`
    (strip_assume_tac o REWRITE_RULE [fagt_5_14_def]) >>
  rpt (qpat_x_assum `is_production _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_1_def])) >>
  `?L iL1 iL2. is_coproduct C (L1,L2,L) (iL1,iL2)` by metis_tac [] >>
  `?K0 iK1 iK2. is_coproduct C (K1,K2,K0) (iK1,iK2)` by metis_tac [] >>
  `?R iR1 iR2. is_coproduct C (R1,R2,R) (iR1,iR2)` by metis_tac [] >>
  imp_res_tac fagt_A_29_aux_7 >>
  `C.comp K1 L1 L iL1 l1 IN C.hom K1 L /\ C.comp K2 L2 L iL2 l2 IN C.hom K2 L /\
   C.comp K1 R1 R iR1 r1 IN C.hom K1 R /\ C.comp K2 R2 R iR2 r2 IN C.hom K2 R`
    by (rpt conj_tac >> irule fagt_5_12_aux_comp_hom >> asm_rewrite_tac []) >>
  fagt_5_18_use fagt_A_29_aux_8
    [`C`,`K1`,`K2`,`K0`,`iK1`,`iK2`,`L`,`C.comp K1 L1 L iL1 l1`,
     `C.comp K2 L2 L iL2 l2`] >>
  disch_then (qx_choose_then `l` strip_assume_tac) >>
  fagt_5_18_use fagt_A_29_aux_8
    [`C`,`K1`,`K2`,`K0`,`iK1`,`iK2`,`R`,`C.comp K1 R1 R iR1 r1`,
     `C.comp K2 R2 R iR2 r2`] >>
  disch_then (qx_choose_then `r` strip_assume_tac) >>
  `l IN M`
    by (first_x_assum irule >>
        qexistsl_tac [`K1`,`L1`,`K2`,`L2`,`K0`,`L`,`l1`,`l2`,`iK1`,`iL1`,
                      `iK2`,`iL2`] >> asm_rewrite_tac []) >>
  `r IN M`
    by (first_x_assum irule >>
        qexistsl_tac [`K1`,`R1`,`K2`,`R2`,`K0`,`R`,`r1`,`r2`,`iK1`,`iR1`,
                      `iK2`,`iR2`] >> asm_rewrite_tac []) >>
  qexistsl_tac [`L`,`K0`,`R`,`l`,`r`,`iL1`,`iL2`,`iK1`,`iK2`,`iR1`,`iR2`] >>
  asm_rewrite_tac [fagt_5_16_def, fagt_5_1_def]
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_13:
  !(C : ('o,'m) cat) A B i. iso C A B i ==> i IN C.hom A B
Proof
  rw [fagt_A_9_def]
QED

(* aux for 5.18: two sequences with the same first match and the same j-composite are isomorphic *)
Theorem fagt_5_18_aux_14:
  !(C : ('o,'m) cat) M K1 L1 R1 K2 L2 R2 l1 r1 l2 r2 G G'
     D1 H1 D2 m1 k1 n1 f1 g1 k2 n2 f2 g2 j
     E1 J1 E2 k1' n1' f1' g1' k2' n2' f2' g2' j'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    l1 IN M /\ l2 IN M /\
    is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
    is_pushout C (K1,R1,D1,H1) (r1,k1) (g1,n1) /\
    is_pushout C (K2,L2,D2,H1) (l2,k2) (f2, C.comp L2 D1 H1 g1 j) /\
    is_pushout C (K2,R2,D2,G') (r2,k2) (g2,n2) /\
    is_pushout C (K1,L1,E1,G) (l1,k1') (f1',m1) /\
    is_pushout C (K1,R1,E1,J1) (r1,k1') (g1',n1') /\
    is_pushout C (K2,L2,E2,J1) (l2,k2') (f2', C.comp L2 E1 J1 g1' j') /\
    is_pushout C (K2,R2,E2,G') (r2,k2') (g2',n2') /\
    j IN C.hom L2 D1 /\ j' IN C.hom L2 E1 /\
    C.comp L2 D1 G f1 j = C.comp L2 E1 G f1' j' ==>
    ?a b c e.
      iso C D1 E1 a /\ iso C H1 J1 b /\ iso C D2 E2 c /\ iso C G' G' e /\
      C.comp K1 D1 E1 a k1 = k1' /\ C.comp D1 E1 G f1' a = f1 /\
      C.comp D1 H1 J1 b g1 = C.comp D1 E1 J1 g1' a /\
      C.comp R1 H1 J1 b n1 = n1' /\
      C.comp L2 H1 J1 b (C.comp L2 D1 H1 g1 j) = C.comp L2 E1 J1 g1' j' /\
      C.comp K2 D2 E2 c k2 = k2' /\
      C.comp D2 E2 J1 f2' c = C.comp D2 H1 J1 b f2 /\
      C.comp D2 G' G' e g2 = C.comp D2 E2 G' g2' c /\
      C.comp R2 G' G' e n2 = n2'
Proof
  rpt strip_tac >>
  imp_res_tac fagt_A_29_aux_5 >>
  fagt_5_18_use fagt_5_12_aux_po_M1
    [`C`,`M`,`K1`,`L1`,`E1`,`G`,`l1`,`k1'`,`f1'`,`m1`] >> strip_tac >>
  fagt_5_18_use fagt_4_26_c23
    [`C`,`M`,`K1`,`L1`,`D1`,`E1`,`G`,`l1`,`k1`,`m1`,`f1`,`k1'`,`f1'`] >>
  disch_then (qx_choose_then `a` strip_assume_tac) >>
  fagt_5_18_use fagt_5_8_aux_1
    [`C`,`D1`,`E1`,`H1`,`J1`,`a`,`K1`,`R1`,`k1`,`k1'`,`r1`,`g1`,`n1`,`g1'`,
     `n1'`] >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  `a IN C.hom D1 E1 /\ b IN C.hom H1 J1`
    by (conj_tac >> irule fagt_5_18_aux_13 >> asm_rewrite_tac []) >>
  `C.comp L2 D1 E1 a j IN C.hom L2 E1`
    by (irule fagt_5_12_aux_comp_hom >> asm_rewrite_tac []) >>
  `C.comp L2 E1 G f1' (C.comp L2 D1 E1 a j) = C.comp L2 E1 G f1' j'`
    by (fagt_5_18_use fagt_5_12_aux_assoc
          [`C`,`L2`,`D1`,`E1`,`G`,`j`,`a`,`f1'`] >>
        asm_rewrite_tac [] >> disch_then (ACCEPT_TAC o SYM)) >>
  `C.comp L2 D1 E1 a j = j'`
    by (irule fagt_5_18_aux_9 >>
        qexistsl_tac [`L2`,`E1`,`C`,`G`,`M`,`f1'`] >> asm_rewrite_tac []) >>
  `C.comp L2 H1 J1 b (C.comp L2 D1 H1 g1 j) = C.comp L2 E1 J1 g1' j'`
    by (fagt_5_18_use fagt_5_12_aux_assoc
          [`C`,`L2`,`D1`,`H1`,`J1`,`j`,`g1`,`b`] >>
        fagt_5_18_use fagt_5_12_aux_assoc
          [`C`,`L2`,`D1`,`E1`,`J1`,`j`,`a`,`g1'`] >>
        asm_rewrite_tac [] >>
        disch_then (fn t2 => disch_then (fn t1 =>
          ACCEPT_TAC (TRANS (SYM t1) t2)))) >>
  `is_pushout C (K2,L2,D2,J1) (l2,k2)
     (C.comp D2 H1 J1 b f2, C.comp L2 E1 J1 g1' j')`
    by (qspecl_then [`C`,`K2`,`L2`,`D2`,`H1`,`J1`,`l2`,`k2`,`f2`,
                     `C.comp L2 D1 H1 g1 j`,`b`]
          mp_tac (CONJUNCT2 fagt_A_18_c1) >>
        asm_rewrite_tac []) >>
  `C.comp D2 H1 J1 b f2 IN C.hom D2 J1`
    by (irule fagt_5_12_aux_comp_hom >> asm_rewrite_tac []) >>
  fagt_5_18_use fagt_4_26_c23
    [`C`,`M`,`K2`,`L2`,`D2`,`E2`,`J1`,`l2`,`k2`,`C.comp L2 E1 J1 g1' j'`,
     `C.comp D2 H1 J1 b f2`,`k2'`,`f2'`] >>
  disch_then (qx_choose_then `c` strip_assume_tac) >>
  fagt_5_18_use fagt_5_8_aux_1
    [`C`,`D2`,`E2`,`G'`,`G'`,`c`,`K2`,`R2`,`k2`,`k2'`,`r2`,`g2`,`n2`,`g2'`,
     `n2'`] >>
  disch_then (qx_choose_then `e` strip_assume_tac) >>
  qexistsl_tac [`a`,`b`,`c`,`e`] >> asm_rewrite_tac []
QED

(* aux for 5.18 *)
Theorem fagt_5_18_aux_16:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
     m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
    is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    l1 IN M /\ l2 IN M /\
    is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
    is_pushout C (K1,R1,D1,H1) (r1,k1) (g1,n1) /\
    is_pushout C (K2,L2,D2,H1) (l2,k2) (f2,m2) /\
    is_pushout C (K2,R2,D2,G') (r2,k2) (g2,n2)
Proof
  rpt gen_tac >>
  simp_tac bool_ss [fagt_5_9_def, fagt_5_2_def, fagt_5_1_def]
QED

(* aux for 5.18: two sequences over one parallel step are isomorphic *)
Theorem fagt_5_18_aux_15:
  !(C : ('o,'m) cat) M L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
       D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
       E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       is_category C /\ is_weak_adhesive_hlr_category C M /\
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
       ?a b c e.
         iso C D1 E1 a /\ iso C H1 J1 b /\ iso C D2 E2 c /\ iso C G' G' e /\
         m1' = m1 /\
         C.comp K1 D1 E1 a k1 = k1' /\ C.comp D1 E1 G f1' a = f1 /\
         C.comp D1 H1 J1 b g1 = C.comp D1 E1 J1 g1' a /\
         C.comp R1 H1 J1 b n1 = n1' /\
         C.comp L2 H1 J1 b m2 = m2' /\
         C.comp K2 D2 E2 c k2 = k2' /\
         C.comp D2 E2 J1 f2' c = C.comp D2 H1 J1 b f2 /\
         C.comp D2 G' G' e g2 = C.comp D2 E2 G' g2' c /\
         C.comp R2 G' G' e n2 = n2'
Proof
  rpt strip_tac >>
  imp_res_tac fagt_5_18_aux_16 >>
  qpat_x_assum `par_seq_corr _ _ _ _ _ _ _ (D1,H1,D2) _ _`
    (mp_tac o REWRITE_RULE [fagt_5_18_corr_def]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`i`,`j`] strip_assume_tac))) >>
  qpat_x_assum `par_seq_corr _ _ _ _ _ _ _ (E1,J1,E2) _ _`
    (mp_tac o REWRITE_RULE [fagt_5_18_corr_def]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`i'`,`j'`] strip_assume_tac))) >>
  `C.comp L2 D1 G f1 j = C.comp L2 E1 G f1' j'`
    by (rpt (qpat_x_assum `C.comp L2 L G m iL2 = _` (SUBST1_TAC o SYM)) >>
        REFL_TAC) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  fagt_5_18_use fagt_5_18_aux_14
    [`C`,`M`,`K1`,`L1`,`R1`,`K2`,`L2`,`R2`,`l1`,`r1`,`l2`,`r2`,`G`,`G'`,
     `D1`,`H1`,`D2`,`C.comp L1 L G m iL1`,`k1`,`C.comp R1 D2 H1 f2 i`,`f1`,
     `g1`,`k2`,`C.comp R2 R G' n iR2`,`f2`,`g2`,`j`,
     `E1`,`J1`,`E2`,`k1'`,`C.comp R1 E2 J1 f2' i'`,`f1'`,`g1'`,`k2'`,
     `C.comp R2 R G' n iR2`,`f2'`,`g2'`,`j'`] >>
  disch_then (qx_choosel_then [`a`,`b`,`c`,`e`] strip_assume_tac) >>
  qexistsl_tac [`a`,`b`,`c`,`e`] >> asm_rewrite_tac []
QED

(* Thm 5.18 p115 l35 | deps: Def 5.1, Def 5.2, Def 5.4, Def 5.9, Def 5.14, Def 5.16, Thm 5.12, Fact 5.8, Lem A.29, Lem A.21, Thm 4.26, Def A.26, Def 4.9, Def 4.13 | proof: own *)
Theorem fagt_5_18:
  !(C : ('o,'m) cat) M.
    is_category C /\ is_adhesive_hlr_category C M /\
    has_M_compatible_coproducts C M ==>
    (* 1: synthesis *)
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 G'
       m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
       (?L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
          is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2)) /\
       (!L K0 R l r iL1 iL2 iK1 iK2 iR1 iR2.
          is_parallel_production C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) ==>
          ?D m k n d e.
            is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
              (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G'
              (m,k,n,d,e) /\
            par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
              (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2))) /\
    (* 2: analysis *)
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
       iL1 iL2 iK1 iK2 iR1 iR2 G D G' m k n d e.
       is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) ==>
       (?H1 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
            (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
          par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
            (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2)) /\
       (?H2 D1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
          is_sequential_independent C M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
            (G,D2,H2) (m2,k2,n2,f2,g2) (D1,G') (m1,k1,n1,f1,g1) /\
          par_seq_corr C (L2,L1,L) (iL2,iL1) (R2,R1,R) (iR2,iR1) (G,G')
            (m,n) (D2,H2,D1) (m2,n2,f2,g2) (m1,n1,f1,g1))) /\
    (* 3: bijective correspondence *)
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L K0 R l r
       iL1 iL2 iK1 iK2 iR1 iR2 G D1 H1 D2 G'
       m1 k1 n1 f1 g1 m2 k2 n2 f2 g2 D m k n d e D' m' k' n' d' e'.
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
       is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D G' (m,k,n,d,e) /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
       is_parallel_direct_trans C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (L,K0,R,l,r) (iL1,iL2) (iK1,iK2) (iR1,iR2) G D' G'
         (m',k',n',d',e') /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m',n') (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) ==>
       m' = m /\ n' = n /\
       ?i j. iso C D D' i /\ iso C G' G' j /\
             C.comp K0 D D' i k = k' /\ C.comp D D' G d' i = d /\
             C.comp D G' G' j e = C.comp D D' G' e' i /\
             C.comp R G' G' j n = n) /\
    (!L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 L R iL1 iL2 iR1 iR2 G G' m n
       D1 H1 D2 m1 k1 n1 f1 g1 m2 k2 n2 f2 g2
       E1 J1 E2 m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m,n) (D1,H1,D2) (m1,n1,f1,g1) (m2,n2,f2,g2) /\
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,E1,J1) (m1',k1',n1',f1',g1') (E2,G') (m2',k2',n2',f2',g2') /\
       par_seq_corr C (L1,L2,L) (iL1,iL2) (R1,R2,R) (iR1,iR2) (G,G')
         (m,n) (E1,J1,E2) (m1',n1',f1',g1') (m2',n2',f2',g2') ==>
       ?a b c e.
         iso C D1 E1 a /\ iso C H1 J1 b /\ iso C D2 E2 c /\ iso C G' G' e /\
         m1' = m1 /\
         C.comp K1 D1 E1 a k1 = k1' /\ C.comp D1 E1 G f1' a = f1 /\
         C.comp D1 H1 J1 b g1 = C.comp D1 E1 J1 g1' a /\
         C.comp R1 H1 J1 b n1 = n1' /\
         C.comp L2 H1 J1 b m2 = m2' /\
         C.comp K2 D2 E2 c k2 = k2' /\
         C.comp D2 E2 J1 f2' c = C.comp D2 H1 J1 b f2 /\
         C.comp D2 G' G' e g2 = C.comp D2 E2 G' g2' c /\
         C.comp R2 G' G' e n2 = n2')
Proof
  rpt gen_tac >> strip_tac >>
  `is_weak_adhesive_hlr_category C M`
    by (irule fagt_5_12_aux_adh_weak >> asm_rewrite_tac []) >>
  rpt conj_tac
  (* 1-5 *)
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (irule fagt_5_18_aux_12 >> asm_rewrite_tac [] >>
          qpat_x_assum `is_sequential_independent _ _ _ _ _ _ _ _`
            (strip_assume_tac o REWRITE_RULE [fagt_5_9_def, fagt_5_2_def]) >>
          asm_rewrite_tac []) >>
      rpt strip_tac >> irule fagt_5_18_aux_syn >> asm_rewrite_tac [] >>
      qexistsl_tac [`k1`,`k2`] >> asm_rewrite_tac [])
  (* 6-8 *)
  >- (rpt gen_tac >> strip_tac >> irule fagt_5_18_aux_ana >>
      asm_rewrite_tac [] >>
      qexistsl_tac [`D`,`K0`,`d`,`e`,`iK1`,`iK2`,`k`,`l`,`r`] >>
      asm_rewrite_tac [])
  (* 9 *)
  >- (rpt gen_tac >> strip_tac >>
  rpt (qpat_x_assum `is_parallel_direct_trans _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_5_16_trans_def])) >>
  `is_coproduct C (L1,L2,L) (iL1,iL2) /\ is_coproduct C (R1,R2,R) (iR1,iR2)`
    by (qpat_x_assum `is_parallel_production _ _ _ _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [fagt_5_16_def]) >>
        asm_rewrite_tac []) >>
  `m IN C.hom L G /\ m' IN C.hom L G /\ n IN C.hom R G' /\ n' IN C.hom R G'`
    by (rpt (qpat_x_assum `is_direct_trans _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [fagt_5_2_def])) >>
        asm_rewrite_tac []) >>
  fagt_5_18_use fagt_5_18_aux_10
    [`C`,`M`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`L`,`R`,
     `iL1`,`iL2`,`iR1`,`iR2`,`G`,`D1`,`H1`,`D2`,`G'`,`m1`,`k1`,`n1`,`f1`,
     `g1`,`m2`,`k2`,`n2`,`f2`,`g2`,`m'`,`n'`,`m`,`n`] >>
  strip_tac >>
  qpat_x_assum `m' = m` SUBST_ALL_TAC >>
  qpat_x_assum `n' = n` SUBST_ALL_TAC >>
  asm_rewrite_tac [] >>
  irule fagt_5_18_aux_11 >> asm_rewrite_tac [] >>
  qexistsl_tac [`L`,`M`,`l`,`m`,`r`] >> asm_rewrite_tac []) >>
  (* 10 *)
  rpt gen_tac >> strip_tac >>
  fagt_5_18_use fagt_5_18_aux_15
    [`C`,`M`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`L`,`R`,
     `iL1`,`iL2`,`iR1`,`iR2`,`G`,`G'`,`m`,`n`,`D1`,`H1`,`D2`,`m1`,`k1`,`n1`,
     `f1`,`g1`,`m2`,`k2`,`n2`,`f2`,`g2`,`E1`,`J1`,`E2`,`m1'`,`k1'`,`n1'`,
     `f1'`,`g1'`,`m2'`,`k2'`,`n2'`,`f2'`,`g2'`] >>
  disch_then ACCEPT_TAC
QED
