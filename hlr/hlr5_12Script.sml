Theory hlr5_12

Ancestors hlr5_1 hlr5_2 hlr5_9 hlr5_10c1 hlr5_3c1 hlr4_1 hlr4_4 hlr4_13 hlr4_26c13 hlr4_26c1 catA_1b catA_1 graph2_2

(* aux for 5.12 *)
Theorem fagt_5_12_aux_vk_weakvk:
  !(C : ('o,'m) cat) M A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_weak_vk_square C M A B Cc D m f g n
Proof
  rw[fagt_4_13_wvk_def, fagt_4_1_def] >> metis_tac[]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_adh_weak:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==> is_weak_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  PURE_REWRITE_TAC [fagt_4_13_def] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  metis_tac[fagt_5_12_aux_vk_weakvk]
QED

(* aux for 5.12: projections of the weak adhesive HLR definition *)
Theorem fagt_5_12_aux_hlr:
  !(C : ('o,'m) cat) M.
    is_weak_adhesive_hlr_category C M ==>
    ((!A B Cc D m f n g.
        is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M) /\
     (!A B Cc D m f n g.
        is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ f IN M ==> g IN M) /\
     (!A B Cc m f.
        A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
        m IN C.hom A B /\ f IN C.hom A Cc /\ (m IN M \/ f IN M) ==>
        ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')) /\
     (!B Cc D f g.
        B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
        f IN C.hom Cc D /\ g IN C.hom B D /\ (f IN M \/ g IN M) ==>
        ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')))
Proof
  rpt strip_tac >>
  qpat_x_assum `is_weak_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_13_def]) >>
  rpt conj_tac >> metis_tac[]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_po_M1:
  !(C : ('o,'m) cat) M A B Cc D m f n g.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M
Proof
  metis_tac[fagt_5_12_aux_hlr]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_po_M2:
  !(C : ('o,'m) cat) M A B Cc D m f n g.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ f IN M ==> g IN M
Proof
  metis_tac[fagt_5_12_aux_hlr]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_po_ex:
  !(C : ('o,'m) cat) M A B Cc m f.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    m IN C.hom A B /\ f IN C.hom A Cc /\ (m IN M \/ f IN M) ==>
    ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')
Proof
  metis_tac[fagt_5_12_aux_hlr]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_pb_ex:
  !(C : ('o,'m) cat) M B Cc D f g.
    is_weak_adhesive_hlr_category C M /\
    B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom Cc D /\ g IN C.hom B D /\ (f IN M \/ g IN M) ==>
    ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')
Proof
  metis_tac[fagt_5_12_aux_hlr]
QED

(* aux for 5.12: vertical pasting of two pushouts sharing a horizontal edge *)
Theorem fagt_5_12_aux_po_paste:
  !(C : ('o,'m) cat) A B Cc D E F0 fa gb hc kd je lf mg.
    is_category C /\
    is_pushout C (A,B,Cc,D) (fa,gb) (hc,kd) /\
    is_pushout C (Cc,D,E,F0) (hc,je) (lf,mg) ==>
    is_pushout C (A,B,E,F0) (fa, C.comp A Cc E je gb)
      (lf, C.comp B D F0 mg kd)
Proof
  rpt strip_tac >>
  `is_pushout C (A,Cc,B,D) (gb,fa) (kd,hc)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (Cc,E,D,F0) (je,hc) (mg,lf)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (A,E,B,F0) (C.comp A Cc E je gb, fa)
      (C.comp B D F0 mg kd, lf)` by metis_tac[fagt_2_20_aux_4] >>
  metis_tac[fagt_4_26_c1]
QED

(* aux for 5.12: vertical pushout decomposition *)
Theorem fagt_5_12_aux_po_decomp:
  !(C : ('o,'m) cat) A B Cc D E F0 fa gb hc kd je lf mg.
    is_category C /\
    is_pushout C (A,B,Cc,D) (fa,gb) (hc,kd) /\
    je IN C.hom Cc E /\ lf IN C.hom E F0 /\ mg IN C.hom D F0 /\
    C.comp Cc E F0 lf je = C.comp Cc D F0 mg hc /\
    is_pushout C (A,B,E,F0) (fa, C.comp A Cc E je gb)
      (lf, C.comp B D F0 mg kd) ==>
    is_pushout C (Cc,D,E,F0) (hc,je) (lf,mg)
Proof
  rpt strip_tac >>
  `is_pushout C (A,Cc,B,D) (gb,fa) (kd,hc)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (A,E,B,F0) (C.comp A Cc E je gb, fa)
      (C.comp B D F0 mg kd, lf)` by metis_tac[fagt_4_26_c1] >>
  `is_pushout C (Cc,E,D,F0) (je,hc) (mg,lf)` by metis_tac[fagt_2_20_aux_5] >>
  metis_tac[fagt_4_26_c1]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_comp_hom:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_assoc:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  metis_tac[fagt_2_10_def]
QED

(* aux for 5.12 *)
Theorem fagt_5_12_aux_po_trans:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    is_pushout C (A,Cc,B,D) (g,f) (g',f')
Proof
  metis_tac[fagt_4_26_c1]
QED

(* aux for 5.12: part 1 *)
Theorem fagt_5_12_aux_1:
  !(C : ('o,'m) cat) M
     L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 H2
     m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       is_category C /\
       (is_adhesive_hlr_category C M \/
        is_weak_adhesive_hlr_category C M) /\
       is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
       ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
         is_direct_trans C M (L2,K2,R2,l2,r2)
           (H1,D2',G') (m2',k2',n2',f2',g2') /\
         is_direct_trans C M (L1,K1,R1,l1,r1)
           (H2,D1',G') (m1',k1',n1',f1',g1') /\
         is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') /\
         is_sequential_independent C M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
           (G,D2,H2) (m2,k2,n2,f2,g2) (D1',G') (m1',k1',n1',f1',g1')
Proof
  rpt strip_tac >>
  qpat_x_assum `is_category C`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_2_10_def] th)) >>
  `is_weak_adhesive_hlr_category C M`
    by metis_tac[fagt_5_12_aux_adh_weak] >>
  `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
       (m1,k1,n1,f1,g1) /\
   is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2)
       (m2,k2,n2,f2,g2)`
    by metis_tac[fagt_5_9_par_def] >>
  pop_assum strip_assume_tac >>
  `?i1 i2. i1 IN C.hom L1 D2 /\ i2 IN C.hom L2 D1 /\
           C.comp L1 D2 G f2 i1 = m1 /\
           C.comp L2 D1 G f1 i2 = m2`
    by metis_tac[fagt_5_9_par_def] >>
  pop_assum strip_assume_tac >>
  `is_production C M L1 K1 R1 l1 r1 /\
   is_production C M L2 K2 R2 l2 r2`
    by metis_tac[fagt_5_2_def] >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K1,L1,D1,G) (l1,k1) (f1,m1) /\
   is_pushout C (K1,R1,D1,H1) (r1,k1) (g1,n1) /\
   is_pushout C (K2,L2,D2,G) (l2,k2) (f2,m2) /\
   is_pushout C (K2,R2,D2,H2) (r2,k2) (g2,n2)`
    by metis_tac[fagt_5_2_def] >>
  pop_assum strip_assume_tac >>
  `L1 IN C.obj /\ K1 IN C.obj /\ R1 IN C.obj /\
   L2 IN C.obj /\ K2 IN C.obj /\ R2 IN C.obj /\
   G IN C.obj /\ D1 IN C.obj /\ H1 IN C.obj /\ D2 IN C.obj /\ H2 IN C.obj /\
   m1 IN C.hom L1 G /\ k1 IN C.hom K1 D1 /\ n1 IN C.hom R1 H1 /\
   f1 IN C.hom D1 G /\ g1 IN C.hom D1 H1 /\
   m2 IN C.hom L2 G /\ k2 IN C.hom K2 D2 /\ n2 IN C.hom R2 H2 /\
   f2 IN C.hom D2 G /\ g2 IN C.hom D2 H2 /\
   l1 IN C.hom K1 L1 /\ r1 IN C.hom K1 R1 /\
   l2 IN C.hom K2 L2 /\ r2 IN C.hom K2 R2 /\
   l1 IN M /\ r1 IN M /\ l2 IN M /\ r2 IN M`
    by metis_tac[fagt_5_2_def, fagt_5_1_def] >>
  pop_assum strip_assume_tac >>
  `C.comp K1 D1 G f1 k1 = C.comp K1 L1 G m1 l1`
    by metis_tac[fagt_A_17_def] >>
  `C.comp K1 D1 H1 g1 k1 = C.comp K1 R1 H1 n1 r1`
    by metis_tac[fagt_A_17_def] >>
  `C.comp K2 D2 G f2 k2 = C.comp K2 L2 G m2 l2`
    by metis_tac[fagt_A_17_def] >>
  `C.comp K2 D2 H2 g2 k2 = C.comp K2 R2 H2 n2 r2`
    by metis_tac[fagt_A_17_def] >>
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
      strip_tac >> metis_tac[]) >>
  `?D2' h1 t1. is_pushout C (K1,R1,D0,D2') (r1,j1) (h1,t1)`
    by metis_tac[fagt_5_12_aux_po_ex] >>
  pop_assum strip_assume_tac >>
  `?D1' h2 t2. is_pushout C (K2,R2,D0,D1') (r2,j2) (h2,t2)`
    by metis_tac[fagt_5_12_aux_po_ex] >>
  pop_assum strip_assume_tac >>
  `h1 IN M /\ h2 IN M`
    by metis_tac[fagt_5_12_aux_po_M1] >>
  `D2' IN C.obj /\ D1' IN C.obj /\
   h1 IN C.hom D0 D2' /\ t1 IN C.hom R1 D2' /\
   h2 IN C.hom D0 D1' /\ t2 IN C.hom R2 D1'`
    by metis_tac[fagt_A_17_def] >>
  `?G' u1 u2. is_pushout C (D0,D2',D1',G') (h1,h2) (u1,u2)`
    by metis_tac[fagt_5_12_aux_po_ex] >>
  pop_assum strip_assume_tac >>
  `G' IN C.obj /\ u1 IN C.hom D1' G' /\ u2 IN C.hom D2' G'`
    by metis_tac[fagt_A_17_def] >>
  qpat_x_assum `is_pushout C (K1,R1,D0,D2') (r1,j1) (h1,t1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  qpat_x_assum `is_pushout C (K2,R2,D0,D1') (r2,j2) (h2,t2)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `?s1. s1 IN C.hom D2' H1 /\
        C.comp R1 D2' H1 s1 t1 = n1 /\
        C.comp D0 D2' H1 s1 h1 = C.comp D0 D1 H1 g1 pk1`
    by (
      qpat_assum `!X h k. X IN C.obj /\ h IN C.hom R1 X /\
          k IN C.hom D0 X /\
          C.comp K1 D0 X k j1 = C.comp K1 R1 X h r1 ==> _`
        (qspecl_then [`H1`, `n1`, `C.comp D0 D1 H1 g1 pk1`] mp_tac) >>
      impl_tac >- (
        rpt conj_tac
        >- fs[]
        >- fs[]
        >- (irule fagt_5_12_aux_comp_hom >>
            rpt conj_tac >> fs[])
        >- (
          `C.comp K1 D0 H1 (C.comp D0 D1 H1 g1 pk1) j1 =
           C.comp K1 D1 H1 g1 (C.comp K1 D0 D1 pk1 j1)` by
            (irule fagt_5_12_aux_assoc >>
             rpt conj_tac >> fs[]) >>
          qpat_assum `C.comp K1 D0 H1 (C.comp D0 D1 H1 g1 pk1) j1 =
             C.comp K1 D1 H1 g1 (C.comp K1 D0 D1 pk1 j1)`
            (fn th => REWRITE_TAC [th]) >>
          qpat_assum `C.comp K1 D0 D1 pk1 j1 = k1`
            (fn th => REWRITE_TAC [th]) >>
          qpat_assum `C.comp K1 D1 H1 g1 k1 =
             C.comp K1 R1 H1 n1 r1`
            (fn th => REWRITE_TAC [th]))) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `?s2. s2 IN C.hom D1' H2 /\
        C.comp R2 D1' H2 s2 t2 = n2 /\
        C.comp D0 D1' H2 s2 h2 = C.comp D0 D2 H2 g2 pk2`
    by (
      qpat_assum `!X h k. X IN C.obj /\ h IN C.hom R2 X /\
          k IN C.hom D0 X /\
          C.comp K2 D0 X k j2 = C.comp K2 R2 X h r2 ==> _`
        (qspecl_then [`H2`, `n2`, `C.comp D0 D2 H2 g2 pk2`] mp_tac) >>
      impl_tac >- (
        rpt conj_tac
        >- fs[]
        >- fs[]
        >- (irule fagt_5_12_aux_comp_hom >>
            rpt conj_tac >> fs[])
        >- (
          `C.comp K2 D0 H2 (C.comp D0 D2 H2 g2 pk2) j2 =
           C.comp K2 D2 H2 g2 (C.comp K2 D0 D2 pk2 j2)` by
            (irule fagt_5_12_aux_assoc >>
             rpt conj_tac >> fs[]) >>
          qpat_assum `C.comp K2 D0 H2 (C.comp D0 D2 H2 g2 pk2) j2 =
             C.comp K2 D2 H2 g2 (C.comp K2 D0 D2 pk2 j2)`
            (fn th => REWRITE_TAC [th]) >>
          qpat_assum `C.comp K2 D0 D2 pk2 j2 = k2`
            (fn th => REWRITE_TAC [th]) >>
          qpat_assum `C.comp K2 D2 H2 g2 k2 =
             C.comp K2 R2 H2 n2 r2`
            (fn th => REWRITE_TAC [th]))) >>
      strip_tac >> metis_tac[EXISTS_UNIQUE_THM]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K1,R1,D1,H1) (r1, C.comp K1 D0 D1 pk1 j1)
      (g1, C.comp R1 D2' H1 s1 t1)`
    by (
      qpat_assum `C.comp K1 D0 D1 pk1 j1 = k1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp R1 D2' H1 s1 t1 = n1`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `is_pushout C (K1,R1,D1,H1) (r1,k1) (g1,n1)`
        (fn th => ACCEPT_TAC th)) >>
  `C.comp D0 D1 H1 g1 pk1 = C.comp D0 D2' H1 s1 h1`
    by (qpat_assum `C.comp D0 D2' H1 s1 h1 = C.comp D0 D1 H1 g1 pk1`
          (fn th => ACCEPT_TAC (SYM th))) >>
  `is_pushout C (D0,D2',D1,H1) (h1,pk1) (g1,s1)`
    by (
      qspecl_then [`C`,`K1`,`R1`,`D0`,`D2'`,`D1`,`H1`,
                    `r1`,`j1`,`h1`,`t1`,`pk1`,`g1`,`s1`]
        mp_tac fagt_5_12_aux_po_decomp >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K2,R2,D2,H2) (r2, C.comp K2 D0 D2 pk2 j2)
      (g2, C.comp R2 D1' H2 s2 t2)`
    by (
      qpat_assum `C.comp K2 D0 D2 pk2 j2 = k2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `C.comp R2 D1' H2 s2 t2 = n2`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `is_pushout C (K2,R2,D2,H2) (r2,k2) (g2,n2)`
        (fn th => ACCEPT_TAC th)) >>
  `C.comp D0 D2 H2 g2 pk2 = C.comp D0 D1' H2 s2 h2`
    by (qpat_assum `C.comp D0 D1' H2 s2 h2 = C.comp D0 D2 H2 g2 pk2`
          (fn th => ACCEPT_TAC (SYM th))) >>
  `is_pushout C (D0,D1',D2,H2) (h2,pk2) (g2,s2)`
    by (
      qspecl_then [`C`,`K2`,`R2`,`D0`,`D1'`,`D2`,`H2`,
                    `r2`,`j2`,`h2`,`t2`,`pk2`,`g2`,`s2`]
        mp_tac fagt_5_12_aux_po_decomp >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K2,L2,D0,D1) (l2,j2) (pk1,i2)`
    by (
      qspecl_then [`C`,`K2`,`D0`,`L2`,`D1`,`j2`,`l2`,`i2`,`pk1`]
        mp_tac fagt_5_12_aux_po_trans >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (D0,D1,D2',H1) (pk1,h1) (s1,g1)`
    by (
      qspecl_then [`C`,`D0`,`D2'`,`D1`,`H1`,`h1`,`pk1`,`g1`,`s1`]
        mp_tac fagt_5_12_aux_po_trans >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K2,L2,D2',H1) (l2, C.comp K2 D0 D2' h1 j2)
      (s1, C.comp L2 D1 H1 g1 i2)`
    by (
      qspecl_then [`C`,`K2`,`L2`,`D0`,`D1`,`D2'`,`H1`,
                    `l2`,`j2`,`pk1`,`i2`,`h1`,`s1`,`g1`]
        mp_tac fagt_5_12_aux_po_paste >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (D0,D1',D2',G') (h2,h1) (u2,u1)`
    by (
      qspecl_then [`C`,`D0`,`D2'`,`D1'`,`G'`,`h1`,`h2`,`u1`,`u2`]
        mp_tac fagt_5_12_aux_po_trans >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K2,R2,D2',G') (r2, C.comp K2 D0 D2' h1 j2)
      (u2, C.comp R2 D1' G' u1 t2)`
    by (
      qspecl_then [`C`,`K2`,`R2`,`D0`,`D1'`,`D2'`,`G'`,
                    `r2`,`j2`,`h2`,`t2`,`h1`,`u2`,`u1`]
        mp_tac fagt_5_12_aux_po_paste >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K1,L1,D0,D2) (l1,j1) (pk2,i1)`
    by (
      qspecl_then [`C`,`K1`,`D0`,`L1`,`D2`,`j1`,`l1`,`i1`,`pk2`]
        mp_tac fagt_5_12_aux_po_trans >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (D0,D2,D1',H2) (pk2,h2) (s2,g2)`
    by (
      qspecl_then [`C`,`D0`,`D1'`,`D2`,`H2`,`h2`,`pk2`,`g2`,`s2`]
        mp_tac fagt_5_12_aux_po_trans >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K1,L1,D1',H2) (l1, C.comp K1 D0 D1' h2 j1)
      (s2, C.comp L1 D2 H2 g2 i1)`
    by (
      qspecl_then [`C`,`K1`,`L1`,`D0`,`D2`,`D1'`,`H2`,
                    `l1`,`j1`,`pk2`,`i1`,`h2`,`s2`,`g2`]
        mp_tac fagt_5_12_aux_po_paste >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `is_pushout C (K1,R1,D1',G') (r1, C.comp K1 D0 D1' h2 j1)
      (u1, C.comp R1 D2' G' u2 t1)`
    by (
      qspecl_then [`C`,`K1`,`R1`,`D0`,`D2'`,`D1'`,`G'`,
                    `r1`,`j1`,`h1`,`t1`,`h2`,`u1`,`u2`]
        mp_tac fagt_5_12_aux_po_paste >>
      impl_tac >- (rpt conj_tac >> fs[]) >>
      strip_tac >> pop_assum ACCEPT_TAC) >>
  `C.comp L2 D1 H1 g1 i2 IN C.hom L2 H1 /\
   C.comp K2 D0 D2' h1 j2 IN C.hom K2 D2' /\
   C.comp R2 D1' G' u1 t2 IN C.hom R2 G' /\
   C.comp L1 D2 H2 g2 i1 IN C.hom L1 H2 /\
   C.comp K1 D0 D1' h2 j1 IN C.hom K1 D1' /\
   C.comp R1 D2' G' u2 t1 IN C.hom R1 G'`
    by (
      rpt conj_tac
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])
      >- (irule fagt_5_12_aux_comp_hom >> rpt conj_tac >> fs[])) >>
  pop_assum strip_assume_tac >>
  `is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2',G')
      (C.comp L2 D1 H1 g1 i2, C.comp K2 D0 D2' h1 j2,
       C.comp R2 D1' G' u1 t2, s1, u2)`
    by (PURE_REWRITE_TAC [fagt_5_2_def] >> rpt conj_tac >> fs[]) >>
  `is_direct_trans C M (L1,K1,R1,l1,r1) (H2,D1',G')
      (C.comp L1 D2 H2 g2 i1, C.comp K1 D0 D1' h2 j1,
       C.comp R1 D2' G' u2 t1, s2, u1)`
    by (PURE_REWRITE_TAC [fagt_5_2_def] >> rpt conj_tac >> fs[]) >>
  `is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
      (G,D1,H1) (m1,k1,n1,f1,g1)
      (D2',G') (C.comp L2 D1 H1 g1 i2, C.comp K2 D0 D2' h1 j2,
                C.comp R2 D1' G' u1 t2, s1, u2)`
    by (
      PURE_REWRITE_TAC [fagt_5_9_def] >>
      rpt conj_tac
      >- fs[]
      >- fs[]
      >- (qexistsl_tac [`t1`,`i2`] >> fs[])) >>
  `is_sequential_independent C M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
      (G,D2,H2) (m2,k2,n2,f2,g2)
      (D1',G') (C.comp L1 D2 H2 g2 i1, C.comp K1 D0 D1' h2 j1,
                C.comp R1 D2' G' u2 t1, s2, u1)`
    by (
      PURE_REWRITE_TAC [fagt_5_9_def] >>
      rpt conj_tac
      >- fs[]
      >- fs[]
      >- (qexistsl_tac [`t2`,`i1`] >> fs[])) >>
  qexistsl_tac [`G'`,`D1'`,`D2'`,
    `C.comp L1 D2 H2 g2 i1`, `C.comp K1 D0 D1' h2 j1`,
    `C.comp R1 D2' G' u2 t1`, `s2`, `u1`,
    `C.comp L2 D1 H1 g1 i2`, `C.comp K2 D0 D2' h1 j2`,
    `C.comp R2 D1' G' u1 t2`, `s1`, `u2`] >>
  rpt conj_tac >> fs[]
QED

(* aux for 5.12: part 2 *)
Theorem fagt_5_12_aux_2:
  !(C : ('o,'m) cat) M
     L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2' G'
     m1 k1 n1 f1 g1 m2' k2' n2' f2' g2'.
       is_category C /\
       (is_adhesive_hlr_category C M \/
        is_weak_adhesive_hlr_category C M) /\
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') ==>
       ?H2 D2 D1' m1' k1' n1' f1' g1' m2 k2 n2 f2 g2.
         is_direct_trans C M (L2,K2,R2,l2,r2)
           (G,D2,H2) (m2,k2,n2,f2,g2) /\
         is_direct_trans C M (L1,K1,R1,l1,r1)
           (H2,D1',G') (m1',k1',n1',f1',g1') /\
         is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)
Proof
  rpt strip_tac >>
  `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
       (m1,k1,n1,f1,g1) /\
   is_direct_trans C M (L2,K2,R2,l2,r2) (H1,D2',G')
       (m2',k2',n2',f2',g2')`
    by metis_tac[fagt_5_9_def] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_direct_trans C M (L1,K1,R1,l1,r1) (G,D1,H1)
       (m1,k1,n1,f1,g1)`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def] th)) >>
  qpat_assum `is_production C M L1 K1 R1 l1 r1`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_1_def] th)) >>
  `is_direct_trans C M (R1,K1,L1,r1,l1) (H1,D1,G)
       (n1,k1,m1,g1,f1)`
    by (rw[fagt_5_2_def, fagt_5_1_def, fagt_5_1_inv_def] >> metis_tac[]) >>
  `is_parallel_independent C M (R1,K1,L1,r1,l1) (L2,K2,R2,l2,r2)
       (H1,D1,G) (n1,k1,m1,g1,f1) (D2',G')
       (m2',k2',n2',f2',g2')`
    by metis_tac[fagt_5_10_c1] >>
  `?H2 D2 D1' m1' k1' n1' f1' g1' m2 k2 n2 f2 g2.
     is_direct_trans C M (L2,K2,R2,l2,r2) (G,D2,H2)
       (m2,k2,n2,f2,g2) /\
     is_direct_trans C M (R1,K1,L1,r1,l1) (G',D1',H2)
       (m1',k1',n1',f1',g1') /\
     is_sequential_independent C M (R1,K1,L1,r1,l1) (L2,K2,R2,l2,r2)
       (H1,D1,G) (n1,k1,m1,g1,f1) (D2,H2) (m2,k2,n2,f2,g2) /\
     is_sequential_independent C M (L2,K2,R2,l2,r2) (R1,K1,L1,r1,l1)
       (H1,D2',G') (m2',k2',n2',f2',g2') (D1',H2)
       (m1',k1',n1',f1',g1')`
    by metis_tac[fagt_5_12_aux_1] >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_direct_trans C M (R1,K1,L1,r1,l1) (G',D1',H2)
       (m1',k1',n1',f1',g1')`
    (fn th => assume_tac th >>
      strip_assume_tac (REWRITE_RULE [fagt_5_2_def] th)) >>
  `is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
       (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)`
    by metis_tac[fagt_5_10_c1] >>
  `is_direct_trans C M (L1,K1,R1,l1,r1) (H2,D1',G')
       (n1',k1',m1',g1',f1')`
    by (rw[fagt_5_2_def, fagt_5_1_def, fagt_5_1_inv_def] >> metis_tac[]) >>
  qexistsl_tac [`H2`,`D2`,`D1'`,`n1'`,`k1'`,`m1'`,`g1'`,`f1'`,
                `m2`,`k2`,`n2`,`f2`,`g2`] >>
  rpt conj_tac >> fs[]
QED

(* Thm 5.12 p111 l38 | deps: Def 5.1, Def 5.2, Def 5.4, Def 5.9, Rem 5.10, Rem 5.3, Thm 4.26, Def 4.9, Def 4.13, Lem A.21, Def A.17, Def A.22 | proof: book *)
Theorem fagt_5_12:
  ((!(C : ('o,'m) cat) M
     L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2 H2
     m1 k1 n1 f1 g1 m2 k2 n2 f2 g2.
       is_category C /\
       (is_adhesive_hlr_category C M \/
        is_weak_adhesive_hlr_category C M) /\
       is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2) ==>
       ?G' D1' D2' m1' k1' n1' f1' g1' m2' k2' n2' f2' g2'.
         is_direct_trans C M (L2,K2,R2,l2,r2)
           (H1,D2',G') (m2',k2',n2',f2',g2') /\
         is_direct_trans C M (L1,K1,R1,l1,r1)
           (H2,D1',G') (m1',k1',n1',f1',g1') /\
         is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') /\
         is_sequential_independent C M (L2,K2,R2,l2,r2) (L1,K1,R1,l1,r1)
           (G,D2,H2) (m2,k2,n2,f2,g2) (D1',G') (m1',k1',n1',f1',g1')) /\
   (!(C : ('o,'m) cat) M
     L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 G D1 H1 D2' G'
     m1 k1 n1 f1 g1 m2' k2' n2' f2' g2'.
       is_category C /\
       (is_adhesive_hlr_category C M \/
        is_weak_adhesive_hlr_category C M) /\
       is_sequential_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
         (G,D1,H1) (m1,k1,n1,f1,g1) (D2',G') (m2',k2',n2',f2',g2') ==>
       ?H2 D2 D1' m1' k1' n1' f1' g1' m2 k2 n2 f2 g2.
         is_direct_trans C M (L2,K2,R2,l2,r2)
           (G,D2,H2) (m2,k2,n2,f2,g2) /\
         is_direct_trans C M (L1,K1,R1,l1,r1)
           (H2,D1',G') (m1',k1',n1',f1',g1') /\
         is_parallel_independent C M (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2)
           (G,D1,H1) (m1,k1,n1,f1,g1) (D2,H2) (m2,k2,n2,f2,g2)))
Proof
  conj_tac
  >- ACCEPT_TAC fagt_5_12_aux_1
  >- ACCEPT_TAC fagt_5_12_aux_2
QED
