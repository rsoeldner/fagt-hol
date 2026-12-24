Theory hlr4_25f

Ancestors hlr4_25e hlr4_25d hlr4_25c hlr4_25b hlr4_25a hlr4_25u1 hlr4_24u1 hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b algB_14 algB_7 algB_1 catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pair pred_set

(* aux for 4.25: an injective net morphism is injective on places and on
   transitions, as morphisms of Sets *)
Theorem fagt_4_25_aux_41:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (m : ('p,'p,'t,'t) ptmor).
    is_ahlmor A B m ==>
    (inj_ahlmor A B m <=>
     mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT)
Proof
  rpt strip_tac >> imp_res_tac fagt_4_25_aux_21 >>
  asm_rewrite_tac[fagt_4_25_u1_inj_def, fagt_2_15_aux_1] >>
  fs[fagt_4_25_aux_3, INJ_DEF] >> metis_tac[]
QED

(* aux for 4.25: an injective net morphism is injective on places *)
Theorem fagt_4_25_aux_42:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (B : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) (m : ('p,'p,'t,'t) ptmor).
    inj_ahlmor A B m ==>
    is_ahlmor A B m /\
    (!x y. x IN A.places /\ y IN A.places /\ m.fP x = m.fP y ==> x = y)
Proof
  simp[fagt_4_25_u1_inj_def]
QED

(* aux for 4.25: injective net morphisms are monomorphisms *)
Theorem fagt_4_25_aux_43:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B m.
    ahl_ob sp al A /\ ahl_ob sp al B /\ inj_ahlmor A B m ==> mono (AHLNets sp al) A B m
Proof
  rpt strip_tac >> fs[fagt_4_25_u1_inj_def] >>
  asm_simp_tac bool_ss [fagt_A_12_def, fagt_4_25_aux_51] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `ahlmor_comp _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [cj 1 fagt_4_25_aux_52]) >>
  `(!v. v IN A'.places ==> f.fP v IN A.places /\ g.fP v IN A.places) /\
   (!e. e IN A'.trans ==> f.fT e IN A.trans /\ g.fT e IN A.trans) /\
   (!v. v NOTIN A'.places ==> f.fP v = ARB /\ g.fP v = ARB) /\
   (!e. e NOTIN A'.trans ==> f.fT e = ARB /\ g.fT e = ARB)` by
    (rpt (qpat_x_assum `is_ahlmor A' A _`
            (strip_assume_tac o REWRITE_RULE [fagt_4_25_aux_3])) >>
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

(* aux for 4.25: injective net morphisms are closed under pushouts *)
Theorem fagt_4_25_aux_44:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B Cc D m f n g.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout (AHLNets sp al) (A,B,Cc,D) (m,f) (n,g) ==>
    (inj_ahlmor A B m ==> inj_ahlmor Cc D n) /\
    (inj_ahlmor A Cc f ==> inj_ahlmor B D g)
Proof
  rpt gen_tac >> strip_tac >>
  `is_ahlmor A B m /\ is_ahlmor A Cc f /\ is_ahlmor Cc D n /\ is_ahlmor B D g` by
    fs[fagt_2_16_def, fagt_4_25_aux_51] >>
  `is_pushout Sets (A.places,B.places,Cc.places,D.places) (m.fP,f.fP) (n.fP,g.fP) /\
   is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (m.fT,f.fT) (n.fT,g.fT)` by
    (irule fagt_4_25_aux_37 >> asm_rewrite_tac[] >>
     qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
  `is_adhesive_category (Sets : ('p -> 'p, 'p set) cat) /\
   is_adhesive_category (Sets : ('t -> 't, 't set) cat)` by
    (conj_tac >> irule (cj 1 fagt_4_6) >> asm_rewrite_tac[]) >>
  `is_pushout Sets (A.places,Cc.places,B.places,D.places) (f.fP,m.fP) (g.fP,n.fP) /\
   is_pushout Sets (A.trans,Cc.trans,B.trans,D.trans) (f.fT,m.fT) (g.fT,n.fT)` by
    metis_tac[fagt_4_26_c1, fagt_2_12_c1] >>
  conj_tac >> strip_tac
  >- (`mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT` by
        metis_tac[fagt_4_25_aux_41] >>
      `mono Sets Cc.places D.places n.fP /\ mono Sets Cc.trans D.trans n.fT`
        suffices_by metis_tac[fagt_4_25_aux_41] >>
      conj_tac >> irule fagt_4_11_c6 >> rewrite_tac[fagt_2_12_c1] >>
      asm_rewrite_tac[] >> metis_tac[])
  >> `mono Sets A.places Cc.places f.fP /\ mono Sets A.trans Cc.trans f.fT` by
       metis_tac[fagt_4_25_aux_41] >>
  `mono Sets B.places D.places g.fP /\ mono Sets B.trans D.trans g.fT`
    suffices_by metis_tac[fagt_4_25_aux_41] >>
  conj_tac >> irule fagt_4_11_c6 >> rewrite_tac[fagt_2_12_c1] >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 4.25: injective net morphisms are closed under pullbacks *)
Theorem fagt_4_25_aux_45:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B Cc D f g f' g'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pullback (AHLNets sp al) (A,B,Cc,D) (f,g) (f',g') ==>
    (inj_ahlmor Cc D f ==> inj_ahlmor A B f') /\
    (inj_ahlmor B D g ==> inj_ahlmor A Cc g')
Proof
  rpt gen_tac >> strip_tac >>
  `is_ahlmor Cc D f /\ is_ahlmor B D g /\ is_ahlmor A B f' /\ is_ahlmor A Cc g'` by
    fs[fagt_2_22_def, fagt_4_25_aux_51] >>
  conj_tac >> strip_tac >>
  `is_pullback Sets (A.places,B.places,Cc.places,D.places) (f.fP,g.fP) (f'.fP,g'.fP) /\
   is_pullback Sets (A.trans,B.trans,Cc.trans,D.trans) (f.fT,g.fT) (f'.fT,g'.fT)` by
    (irule fagt_4_25_aux_40 >> asm_rewrite_tac[] >>
     metis_tac[fagt_4_25_aux_42])
  >- (`mono Sets Cc.places D.places f.fP /\ mono Sets Cc.trans D.trans f.fT` by
        metis_tac[fagt_4_25_aux_41] >>
      `mono Sets A.places B.places f'.fP /\ mono Sets A.trans B.trans f'.fT`
        suffices_by metis_tac[fagt_4_25_aux_41] >>
      conj_tac >> irule fagt_4_11_c1_aux_pb_mono_f >>
      rewrite_tac[fagt_2_12_c1] >> metis_tac[])
  >> `mono Sets B.places D.places g.fP /\ mono Sets B.trans D.trans g.fT` by
       metis_tac[fagt_4_25_aux_41] >>
  `mono Sets A.places Cc.places g'.fP /\ mono Sets A.trans Cc.trans g'.fT`
    suffices_by metis_tac[fagt_4_25_aux_41] >>
  conj_tac >> irule fagt_4_11_c1_aux_pb_mono_g >>
  rewrite_tac[fagt_2_12_c1] >> metis_tac[]
QED

(* aux for 4.25: the weak van Kampen property of a pushout along an injective
   net morphism, for one cube *)
Theorem fagt_4_25_aux_46:
  !(A : ('aa,'oo,'p,'ss,'t,'vv) ahlnet) B Cc D m f n g A' B' Cc' D' a b c d m' f' g' n'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout (AHLNets sp al) (A,B,Cc,D) (m,f) (n,g) /\ inj_ahlmor A B m /\
    (inj_ahlmor A Cc f \/ inj_ahlmor Cc' Cc c /\ inj_ahlmor D' D d) /\
    ahl_ob sp al A' /\ ahl_ob sp al B' /\ ahl_ob sp al Cc' /\ ahl_ob sp al D' /\
    is_ahlmor A' A a /\ is_ahlmor B' B b /\ is_ahlmor Cc' Cc c /\ is_ahlmor D' D d /\
    is_ahlmor A' B' m' /\ is_ahlmor A' Cc' f' /\ is_ahlmor B' D' g' /\
    is_ahlmor Cc' D' n' /\
    ahlmor_comp A' f a = ahlmor_comp A' c f' /\
    ahlmor_comp A' m a = ahlmor_comp A' b m' /\
    ahlmor_comp A' g' m' = ahlmor_comp A' n' f' /\
    ahlmor_comp Cc' d n' = ahlmor_comp Cc' n c /\
    ahlmor_comp B' d g' = ahlmor_comp B' g b /\
    ahlmor_comp A g m = ahlmor_comp A n f /\
    is_pullback (AHLNets sp al) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (AHLNets sp al) (A',B',A,B) (m,b) (m',a) ==>
    (is_pushout (AHLNets sp al) (A',B',Cc',D') (m',f') (n',g') <=>
     is_pullback (AHLNets sp al) (Cc',D',Cc,D) (n,d) (n',c) /\
     is_pullback (AHLNets sp al) (B',D',B,D) (g,d) (g',b))
Proof
  rpt gen_tac >> strip_tac >>
  (`ahl_ob sp al A /\ ahl_ob sp al B /\ ahl_ob sp al Cc /\ ahl_ob sp al D /\
    is_ahlmor A B m /\ is_ahlmor A Cc f /\ is_ahlmor Cc D n /\ is_ahlmor B D g` by
     fs[fagt_2_16_def, fagt_4_25_aux_51] >>
   `is_pushout Sets (A.places,B.places,Cc.places,D.places) (m.fP,f.fP) (n.fP,g.fP) /\
    is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (m.fT,f.fT) (n.fT,g.fT)` by
     (irule fagt_4_25_aux_37 >> asm_rewrite_tac[] >>
      qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
   `mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT` by
     metis_tac[fagt_4_25_aux_41] >>
   `is_van_kampen_square Sets A.places B.places Cc.places D.places m.fP f.fP g.fP n.fP /\
    is_van_kampen_square Sets A.trans B.trans Cc.trans D.trans m.fT f.fT g.fT n.fT` by
     (conj_tac >> irule fagt_4_2 >> asm_rewrite_tac[]) >>
   `inj_ahlmor Cc D n` by metis_tac[fagt_4_25_aux_44] >>
   `!x y. x IN A.places /\ y IN A.places /\ m.fP x = m.fP y ==> x = y` by
     metis_tac[fagt_4_25_aux_42] >>
   `!x y. x IN Cc.places /\ y IN Cc.places /\ n.fP x = n.fP y ==> x = y` by
     metis_tac[fagt_4_25_aux_42] >>
   `(!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y) \/
    (!x y. x IN D'.places /\ y IN D'.places /\ d.fP x = d.fP y ==> x = y)` by
     metis_tac[fagt_4_25_aux_44, fagt_4_25_aux_42] >>
   `(!x y. x IN A.places /\ y IN A.places /\ f.fP x = f.fP y ==> x = y) \/
    (!x y. x IN Cc'.places /\ y IN Cc'.places /\ c.fP x = c.fP y ==> x = y)` by
     metis_tac[fagt_4_25_aux_42] >>
   `is_pullback Sets (A'.places,Cc'.places,A.places,Cc.places) (f.fP,c.fP) (f'.fP,a.fP) /\
    is_pullback Sets (A'.trans,Cc'.trans,A.trans,Cc.trans) (f.fT,c.fT) (f'.fT,a.fT)` by
     (irule fagt_4_25_aux_40 >> asm_rewrite_tac[] >>
      qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
   `is_pullback Sets (A'.places,B'.places,A.places,B.places) (m.fP,b.fP) (m'.fP,a.fP) /\
    is_pullback Sets (A'.trans,B'.trans,A.trans,B.trans) (m.fT,b.fT) (m'.fT,a.fT)` by
     (irule fagt_4_25_aux_40 >> asm_rewrite_tac[] >>
      qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
   `(is_pushout Sets (A'.places,B'.places,Cc'.places,D'.places) (m'.fP,f'.fP) (n'.fP,g'.fP) <=>
     is_pullback Sets (Cc'.places,D'.places,Cc.places,D.places) (n.fP,d.fP) (n'.fP,c.fP) /\
     is_pullback Sets (B'.places,D'.places,B.places,D.places) (g.fP,d.fP) (g'.fP,b.fP)) /\
    (is_pushout Sets (A'.trans,B'.trans,Cc'.trans,D'.trans) (m'.fT,f'.fT) (n'.fT,g'.fT) <=>
     is_pullback Sets (Cc'.trans,D'.trans,Cc.trans,D.trans) (n.fT,d.fT) (n'.fT,c.fT) /\
     is_pullback Sets (B'.trans,D'.trans,B.trans,D.trans) (g.fT,d.fT) (g'.fT,b.fT))` by
     (conj_tac
      >- (qpat_x_assum `is_van_kampen_square Sets A.places _ _ _ _ _ _ _`
            (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
          disch_then (qspecl_then [`A'.places`,`B'.places`,`Cc'.places`,
            `D'.places`,`a.fP`,`b.fP`,`c.fP`,`d.fP`,`m'.fP`,`f'.fP`,`g'.fP`,
            `n'.fP`] mp_tac) >>
          impl_tac
          >- (imp_res_tac fagt_4_25_aux_21 >>
              asm_rewrite_tac[fagt_4_17_aux_10] >>
              rewrite_tac[GSYM fagt_4_25_aux_20] >> asm_rewrite_tac[]) >>
          disch_then ACCEPT_TAC)
      >> qpat_x_assum `is_van_kampen_square Sets A.trans _ _ _ _ _ _ _`
           (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
      disch_then (qspecl_then [`A'.trans`,`B'.trans`,`Cc'.trans`,
        `D'.trans`,`a.fT`,`b.fT`,`c.fT`,`d.fT`,`m'.fT`,`f'.fT`,`g'.fT`,
        `n'.fT`] mp_tac) >>
      impl_tac
      >- (imp_res_tac fagt_4_25_aux_21 >>
          asm_rewrite_tac[fagt_4_17_aux_10] >>
          rewrite_tac[GSYM fagt_4_25_aux_20] >> asm_rewrite_tac[]) >>
      disch_then ACCEPT_TAC) >>
   rpt (qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _` kall_tac) >>
   (eq_tac >> strip_tac
   >- (`is_pushout Sets (A'.places,B'.places,Cc'.places,D'.places) (m'.fP,f'.fP) (n'.fP,g'.fP) /\
        is_pushout Sets (A'.trans,B'.trans,Cc'.trans,D'.trans) (m'.fT,f'.fT) (n'.fT,g'.fT)` by
         (irule fagt_4_25_aux_37 >> asm_rewrite_tac[] >>
          qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
       `is_pullback Sets (Cc'.places,D'.places,Cc.places,D.places) (n.fP,d.fP) (n'.fP,c.fP) /\
        is_pullback Sets (B'.places,D'.places,B.places,D.places) (g.fP,d.fP) (g'.fP,b.fP) /\
        is_pullback Sets (Cc'.trans,D'.trans,Cc.trans,D.trans) (n.fT,d.fT) (n'.fT,c.fT) /\
        is_pullback Sets (B'.trans,D'.trans,B.trans,D.trans) (g.fT,d.fT) (g'.fT,b.fT)` by
         metis_tac[] >>
       conj_tac >> irule fagt_4_25_aux_29 >> asm_rewrite_tac[])
   >> `(is_pullback Sets (Cc'.places,D'.places,Cc.places,D.places) (n.fP,d.fP) (n'.fP,c.fP) /\
        is_pullback Sets (Cc'.trans,D'.trans,Cc.trans,D.trans) (n.fT,d.fT) (n'.fT,c.fT)) /\
       (is_pullback Sets (B'.places,D'.places,B.places,D.places) (g.fP,d.fP) (g'.fP,b.fP) /\
        is_pullback Sets (B'.trans,D'.trans,B.trans,D.trans) (g.fT,d.fT) (g'.fT,b.fT))` by
        (conj_tac >> irule fagt_4_25_aux_40 >> asm_rewrite_tac[] >>
         qexistsl_tac [`al`,`sp`] >> asm_rewrite_tac[]) >>
   irule fagt_4_25_aux_30 >> asm_rewrite_tac[] >> metis_tac[]))
QED
