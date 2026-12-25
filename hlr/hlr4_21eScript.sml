Theory hlr4_21e

Ancestors hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: an injective net morphism is injective on places and on
   transitions, as morphisms of Sets *)
Theorem fagt_4_21_aux_41:
  !(A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (m : ('p,'p,'t,'t) ptmor).
    is_ptmor A B m ==>
    (inj_ptmor A B m <=>
     mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT)
Proof
  rpt strip_tac >> imp_res_tac fagt_4_21_aux_21 >>
  asm_rewrite_tac[fagt_4_21_u1_inj_def, fagt_2_15_aux_1] >>
  fs[fagt_4_21_u1_ptmor_def, INJ_DEF] >> metis_tac[]
QED

(* aux for 4.21: an injective net morphism is injective on places *)
Theorem fagt_4_21_aux_42:
  !(A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (m : ('p,'p,'t,'t) ptmor).
    inj_ptmor A B m ==>
    is_ptmor A B m /\
    (!x y. x IN A.places /\ y IN A.places /\ m.fP x = m.fP y ==> x = y)
Proof
  simp[fagt_4_21_u1_inj_def]
QED

(* aux for 4.21: injective net morphisms are monomorphisms *)
Theorem fagt_4_21_aux_43:
  !(A : ('p,'t) ptnet) B m.
    wf_ptnet A /\ wf_ptnet B /\ inj_ptmor A B m ==> mono PTNets A B m
Proof
  rpt strip_tac >> fs[fagt_4_21_u1_inj_def] >>
  asm_simp_tac bool_ss [fagt_A_12_def, fagt_4_21_aux_51] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `ptmor_comp _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_21_aux_52]) >>
  `(!v. v IN A'.places ==> f.fP v IN A.places /\ g.fP v IN A.places) /\
   (!e. e IN A'.trans ==> f.fT e IN A.trans /\ g.fT e IN A.trans) /\
   (!v. v NOTIN A'.places ==> f.fP v = ARB /\ g.fP v = ARB) /\
   (!e. e NOTIN A'.trans ==> f.fT e = ARB /\ g.fT e = ARB)` by
    (rpt (qpat_x_assum `is_ptmor A' A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_21_u1_ptmor_def])) >>
     asm_simp_tac bool_ss []) >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM] >>
  conj_tac >> gen_tac
  >- (Cases_on `x IN A'.places`
      >- (qpat_x_assum `!p1 p2. _ ==> p1 = p2` irule >> asm_simp_tac bool_ss []) >>
      asm_simp_tac bool_ss [])
  >> Cases_on `x IN A'.trans`
  >- (qpat_x_assum `!t1 t2. _ ==> t1 = t2` irule >> asm_simp_tac bool_ss []) >>
  asm_simp_tac bool_ss []
QED

(* aux for 4.21: injective net morphisms are closed under pushouts *)
Theorem fagt_4_21_aux_44:
  !(A : ('p,'t) ptnet) B Cc D m f n g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout PTNets (A,B,Cc,D) (m,f) (n,g) ==>
    (inj_ptmor A B m ==> inj_ptmor Cc D n) /\
    (inj_ptmor A Cc f ==> inj_ptmor B D g)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ptmor A B m /\ is_ptmor A Cc f /\ is_ptmor Cc D n /\ is_ptmor B D g` by
    fs[fagt_2_16_def, fagt_4_21_aux_51] >>
  `is_pushout Sets (A.places,B.places,Cc.places,D.places) (m.fP,f.fP) (n.fP,g.fP) /\
   is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (m.fT,f.fT) (n.fT,g.fT)` by
    (irule fagt_4_21_aux_37 >> asm_rewrite_tac[]) >>
  `is_adhesive_category (Sets : ('p -> 'p, 'p set) cat) /\
   is_adhesive_category (Sets : ('t -> 't, 't set) cat)` by
    (conj_tac >> irule (cj 1 fagt_4_6) >> asm_rewrite_tac[]) >>
  `is_pushout Sets (A.places,Cc.places,B.places,D.places) (f.fP,m.fP) (g.fP,n.fP) /\
   is_pushout Sets (A.trans,Cc.trans,B.trans,D.trans) (f.fT,m.fT) (g.fT,n.fT)` by
    metis_tac[fagt_4_26_c1, fagt_2_12_c1] >>
  conj_tac >> strip_tac
  >- (`mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT` by
        metis_tac[fagt_4_21_aux_41] >>
      `mono Sets Cc.places D.places n.fP /\ mono Sets Cc.trans D.trans n.fT`
        suffices_by metis_tac[fagt_4_21_aux_41] >>
      conj_tac >> irule fagt_4_11_c6 >> rewrite_tac[fagt_2_12_c1] >>
      asm_rewrite_tac[] >> metis_tac[])
  >> `mono Sets A.places Cc.places f.fP /\ mono Sets A.trans Cc.trans f.fT` by
       metis_tac[fagt_4_21_aux_41] >>
  `mono Sets B.places D.places g.fP /\ mono Sets B.trans D.trans g.fT`
    suffices_by metis_tac[fagt_4_21_aux_41] >>
  conj_tac >> irule fagt_4_11_c6 >> rewrite_tac[fagt_2_12_c1] >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 4.21: injective net morphisms are closed under pullbacks *)
Theorem fagt_4_21_aux_45:
  !(A : ('p,'t) ptnet) B Cc D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pullback PTNets (A,B,Cc,D) (f,g) (f',g') ==>
    (inj_ptmor Cc D f ==> inj_ptmor A B f') /\
    (inj_ptmor B D g ==> inj_ptmor A Cc g')
Proof
  rpt gen_tac >> strip_tac >>
  `is_ptmor Cc D f /\ is_ptmor B D g /\ is_ptmor A B f' /\ is_ptmor A Cc g'` by
    fs[fagt_2_22_def, fagt_4_21_aux_51] >>
  conj_tac >> strip_tac >>
  `is_pullback Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
   is_pullback Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)` by
    (irule fagt_4_21_aux_40 >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_21_aux_42])
  >- (`mono Sets Cc.places D.places f.fP /\ mono Sets Cc.trans D.trans f.fT` by
        metis_tac[fagt_4_21_aux_41] >>
      `mono Sets A.places B.places f'.fP /\ mono Sets A.trans B.trans f'.fT`
        suffices_by metis_tac[fagt_4_21_aux_41] >>
      conj_tac >> irule fagt_4_11_c1_aux_pb_mono_f >>
      rewrite_tac[fagt_2_12_c1] >> metis_tac[])
  >> `mono Sets B.places D.places g.fP /\ mono Sets B.trans D.trans g.fT` by
       metis_tac[fagt_4_21_aux_41] >>
  `mono Sets A.places Cc.places g'.fP /\ mono Sets A.trans Cc.trans g'.fT`
    suffices_by metis_tac[fagt_4_21_aux_41] >>
  conj_tac >> irule fagt_4_11_c1_aux_pb_mono_g >>
  rewrite_tac[fagt_2_12_c1] >> metis_tac[]
QED
