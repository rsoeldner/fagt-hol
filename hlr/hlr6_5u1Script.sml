Theory hlr6_5u1

Ancestors hlr6_4 hlr6_6u1 hlr6_1 hlr4_26 hlr4_13 hlr4_4 hlr4_1 catA_1b catA_1 pred_set

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_po_M:
  !(C : ('o,'m) cat) M A B Cc D m f n g.
    is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_po_pb:
  !(C : ('o,'m) cat) M A B Cc D k l u s.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_pushout C (A,B,Cc,D) (k,l) (u,s) /\ k IN M ==>
    is_pullback C (A,B,Cc,D) (u,s) (k,l)
Proof
  rpt strip_tac >>
  qspecl_then [`C`,`M`,`A`,`B`,`Cc`,`D`,`k`,`l`,`u`,`s`] mp_tac
    (CONJUNCT1 fagt_4_26) >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  simp[]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_M_comp:
  !(C : ('o,'m) cat) M A B Cc f g.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
    C.comp A B Cc g f IN M
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_mono:
  !(C : ('o,'m) cat) M A B f.
    is_weak_adhesive_hlr_category C M /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
    mono C A B f
Proof
  rpt strip_tac >> metis_tac[fagt_4_13_def]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_mono_cancel:
  !(C : ('o,'m) cat) A B X f g h.
    mono C A B f /\ X IN C.obj /\
    g IN C.hom X A /\ h IN C.hom X A /\
    C.comp X A B f g = C.comp X A B f h ==> g = h
Proof
  rpt strip_tac >>
  qpat_x_assum `mono C A B f`
    (strip_assume_tac o REWRITE_RULE [fagt_A_12_def]) >>
  metis_tac[]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux_po_comp:
  !(C : ('o,'m) cat) A B Cc D E F f g f' g' e e' e''.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    is_pushout C (B,E,D,F) (e,g') (e',e'') ==>
    is_pushout C (A,E,Cc,F)
      (C.comp A B E e f, g)
      (C.comp Cc D F e' f', e'')
Proof
  rpt strip_tac >> metis_tac[fagt_A_21]
QED

(* aux for 6.5-u1 *)
Theorem fagt_6_5_u1_aux:
  !(C : ('o,'m) cat) M M' A A' D D' B Cc a d m n b u c.
    is_category C /\
    is_weak_adhesive_hlr_category C M /\
    pb_closed_along_M C M M' /\
    is_initial_pushout C M A A' a B Cc b u c /\
    a IN M' /\
    is_pushout C (D,A,D',A') (m,d) (n,a) /\
    m IN M ==>
    ?b' c'. b' IN C.hom B D /\ c' IN C.hom Cc D' /\
            b' IN M /\ c' IN M /\
            C.comp B D A m b' = b /\
            C.comp Cc D' A' n c' = c /\
            d IN M' /\
            is_initial_pushout C M D D' d B Cc b' u c'
Proof
  rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (D,A,D',A') (m,d) (n,a)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  qpat_x_assum `is_initial_pushout C M A A' a B Cc b u c`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_6_1_def] th)) >>
  `n IN M` by metis_tac[fagt_6_5_u1_aux_po_M] >>
  `d IN M'` by
    (qpat_x_assum `pb_closed_along_M C M M'`
       (strip_assume_tac o REWRITE_RULE [fagt_6_6_u1_pb_def]) >>
     metis_tac[fagt_6_5_u1_aux_po_pb]) >>
  `?b1 c1. b1 IN C.hom B D /\ c1 IN C.hom Cc D' /\
           b1 IN M /\ c1 IN M /\
           C.comp B D A m b1 = b /\
           C.comp Cc D' A' n c1 = c /\
           is_pushout C (B,D,Cc,D') (b1,u) (c1,d)` by
    (qspecl_then [`C`,`M`,`A`,`A'`,`a`,`B`,`Cc`,`b`,`u`,`c`,
                  `D`,`D'`,`m`,`d`,`n`] mp_tac fagt_6_4_aux_init_med >>
     impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `is_pushout C (B,D,Cc,D') (b1,u) (c1,d)`
    (fn th => assume_tac th >>
       strip_assume_tac (REWRITE_RULE [fagt_A_17_def] th)) >>
  `mono C D A m` by
    (qspecl_then [`C`,`M`,`D`,`A`,`m`] mp_tac fagt_6_5_u1_aux_mono >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `mono C D' A' n` by
    (qspecl_then [`C`,`M`,`D'`,`A'`,`n`] mp_tac fagt_6_5_u1_aux_mono >>
     impl_tac >- (rpt conj_tac >> fs[]) >>
     simp[]) >>
  `is_initial_pushout C M D D' d B Cc b1 u c1` by
    (rewrite_tac[fagt_6_1_def] >>
     rpt conj_tac
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- fs[fagt_A_17_def]
     >- (rpt gen_tac >> disch_tac >> pop_assum strip_assume_tac >>
     `c' IN M` by
       (qspecl_then [`C`,`M`,`D''`,`D`,`E`,`D'`,`b'`,`v`,`c'`,`d`]
          mp_tac fagt_6_5_u1_aux_po_M >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        simp[]) >>
     `mono C D'' D b'` by
       (qspecl_then [`C`,`M`,`D''`,`D`,`b'`] mp_tac fagt_6_5_u1_aux_mono >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `mono C E D' c'` by
       (qspecl_then [`C`,`M`,`E`,`D'`,`c'`] mp_tac fagt_6_5_u1_aux_mono >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `is_pushout C (D'',A,E,A')
         (C.comp D'' D A m b', v)
         (C.comp E D' A' n c', a)` by
       (qspecl_then [`C`,`D''`,`D`,`E`,`D'`,`A`,`A'`,
                      `b'`,`v`,`c'`,`d`,`m`,`n`,`a`] mp_tac
          fagt_6_5_u1_aux_po_comp >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `C.comp D'' D A m b' IN M` by
       (qspecl_then [`C`,`M`,`D''`,`D`,`A`,`b'`,`m`] mp_tac
          fagt_6_5_u1_aux_M_comp >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `?b0 c0. b0 IN C.hom B D'' /\ c0 IN C.hom Cc E /\
               b0 IN M /\ c0 IN M /\
               C.comp B D'' A (C.comp D'' D A m b') b0 = b /\
               C.comp Cc E A' (C.comp E D' A' n c') c0 = c /\
               is_pushout C (B,D'',Cc,E) (b0,u) (c0,v)` by
       (qspecl_then [`C`,`M`,`A`,`A'`,`a`,`B`,`Cc`,`b`,`u`,`c`,
                      `D''`,`E`,`C.comp D'' D A m b'`,`v`,
                      `C.comp E D' A' n c'`] mp_tac
          fagt_6_4_aux_init_med >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     pop_assum strip_assume_tac >>
     `C.comp B D'' D b' b0 IN C.hom B D` by
       (qspecl_then [`C`,`B`,`D''`,`D`,`b'`,`b0`] mp_tac
          fagt_6_4_aux_hom_comp >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `C.comp B D'' A (C.comp D'' D A m b') b0 =
      C.comp B D A m (C.comp B D'' D b' b0)` by
       (qspecl_then [`C`,`B`,`D''`,`D`,`A`,`b0`,`b'`,`m`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `C.comp B D A m (C.comp B D'' D b' b0) = C.comp B D A m b1` by
       metis_tac[] >>
     `C.comp B D'' D b' b0 = b1` by
       (qspecl_then [`C`,`D`,`A`,`B`,`m`,
                      `C.comp B D'' D b' b0`,`b1`] mp_tac
          fagt_6_5_u1_aux_mono_cancel >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        simp[]) >>
     `C.comp Cc E D' c' c0 IN C.hom Cc D'` by
       (qspecl_then [`C`,`Cc`,`E`,`D'`,`c'`,`c0`] mp_tac
          fagt_6_4_aux_hom_comp >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `C.comp Cc E A' (C.comp E D' A' n c') c0 =
      C.comp Cc D' A' n (C.comp Cc E D' c' c0)` by
       (qspecl_then [`C`,`Cc`,`E`,`D'`,`A'`,`c0`,`c'`,`n`] mp_tac
          fagt_6_4_aux_assoc >>
        impl_tac >- (rpt conj_tac >> fs[fagt_A_17_def]) >>
        simp[]) >>
     `C.comp Cc D' A' n (C.comp Cc E D' c' c0) = C.comp Cc D' A' n c1` by
       metis_tac[] >>
     `C.comp Cc E D' c' c0 = c1` by
       (qspecl_then [`C`,`D'`,`A'`,`Cc`,`n`,
                      `C.comp Cc E D' c' c0`,`c1`] mp_tac
          fagt_6_5_u1_aux_mono_cancel >>
        impl_tac >- (rpt conj_tac >> fs[]) >>
        simp[]) >>
     simp_tac bool_ss [EXISTS_UNIQUE_THM] >>
     conj_tac
     >- (qexists_tac `(b0,c0)` >> fs[])
     >- (rpt strip_tac >> fs[] >>
         `FST p = FST p'` by
           (qspecl_then [`C`,`D''`,`D`,`B`,`b'`,
                          `FST p`,`FST p'`] mp_tac
              fagt_6_5_u1_aux_mono_cancel >>
            impl_tac >- (rpt conj_tac >> fs[]) >>
            simp[]) >>
         `SND p = SND p'` by
           (qspecl_then [`C`,`E`,`D'`,`Cc`,`c'`,
                          `SND p`,`SND p'`] mp_tac
              fagt_6_5_u1_aux_mono_cancel >>
            impl_tac >- (rpt conj_tac >> fs[]) >>
            simp[]) >>
         Cases_on `p` >> Cases_on `p'` >> fs[]))) >>
  qexistsl_tac [`b1`,`c1`] >> fs[]
QED

(* Lem 6.5-u1 p128 l34 | deps: Def 6.1, Thm 4.26, Lem A.21, Def 6.6-u1, Def 4.9, Def 4.13 | proof: book *)
Theorem fagt_6_5_u1:
  !(C : ('o,'m) cat) M M' A A' D D' B Cc a d m n b u c.
    is_category C /\
    (is_adhesive_hlr_category C M \/ is_weak_adhesive_hlr_category C M) /\
    pb_closed_along_M C M M' /\
    is_initial_pushout C M A A' a B Cc b u c /\
    a IN M' /\
    is_pushout C (D,A,D',A') (m,d) (n,a) /\
    m IN M ==>
    ?b' c'. b' IN C.hom B D /\ c' IN C.hom Cc D' /\
            b' IN M /\ c' IN M /\
            C.comp B D A m b' = b /\
            C.comp Cc D' A' n c' = c /\
            d IN M' /\
            is_initial_pushout C M D D' d B Cc b' u c'
Proof
  rpt gen_tac >> disch_tac >>
  `is_weak_adhesive_hlr_category C M` by
    metis_tac[fagt_6_4_aux_adh_weak] >>
  qspecl_then [`C`,`M`,`M'`,`A`,`A'`,`D`,`D'`,`B`,`Cc`,`a`,
                `d`,`m`,`n`,`b`,`u`,`c`] mp_tac fagt_6_5_u1_aux >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  simp[]
QED
