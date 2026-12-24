Theory hlr4_21f

Ancestors hlr4_21e hlr4_21d hlr4_21c hlr4_21b hlr4_21a hlr4_21u1 hlr4_17b hlr4_17a agraph11_11 hlr4_13 hlr4_11c6 hlr4_11c1 hlr4_6 hlr4_6t hlr4_27 hlr4_26c1 hlr4_15c4 hlr4_4 hlr4_1 hlr4_1b catA_40 catA_4 catA_1b catA_1 graph2_3 graph2_2b graph2_2 graph2_1 pred_set

(* aux for 4.21: the weak van Kampen property of a pushout along an injective
   net morphism, for one cube *)
Theorem fagt_4_21_aux_46:
  !(A : ('p,'t) ptnet) B Cc D m f n g A' B' Cc' D' a b c d m' f' g' n'.
    INFINITE univ(:'p) /\ INFINITE univ(:'t) /\
    is_pushout PTNets (A,B,Cc,D) (m,f) (n,g) /\ inj_ptmor A B m /\
    (inj_ptmor A Cc f \/ inj_ptmor Cc' Cc c /\ inj_ptmor D' D d) /\
    wf_ptnet A' /\ wf_ptnet B' /\ wf_ptnet Cc' /\ wf_ptnet D' /\
    is_ptmor A' A a /\ is_ptmor B' B b /\ is_ptmor Cc' Cc c /\ is_ptmor D' D d /\
    is_ptmor A' B' m' /\ is_ptmor A' Cc' f' /\ is_ptmor B' D' g' /\
    is_ptmor Cc' D' n' /\
    ptmor_comp A' f a = ptmor_comp A' c f' /\
    ptmor_comp A' m a = ptmor_comp A' b m' /\
    ptmor_comp A' g' m' = ptmor_comp A' n' f' /\
    ptmor_comp Cc' d n' = ptmor_comp Cc' n c /\
    ptmor_comp B' d g' = ptmor_comp B' g b /\
    ptmor_comp A g m = ptmor_comp A n f /\
    is_pullback PTNets (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback PTNets (A',B',A,B) (m,b) (m',a) ==>
    (is_pushout PTNets (A',B',Cc',D') (m',f') (n',g') <=>
     is_pullback PTNets (Cc',D',Cc,D) (n,d) (n',c) /\
     is_pullback PTNets (B',D',B,D) (g,d) (g',b))
Proof
  rpt gen_tac >> strip_tac >>
  (`wf_ptnet A /\ wf_ptnet B /\ wf_ptnet Cc /\ wf_ptnet D /\
    is_ptmor A B m /\ is_ptmor A Cc f /\ is_ptmor Cc D n /\ is_ptmor B D g` by
     fs[fagt_2_16_def, fagt_4_21_aux_51] >>
   `is_pushout Sets (A.places,B.places,Cc.places,D.places) (m.fP,f.fP) (n.fP,g.fP) /\
    is_pushout Sets (A.trans,B.trans,Cc.trans,D.trans) (m.fT,f.fT) (n.fT,g.fT)` by
     (irule fagt_4_21_aux_37 >> asm_rewrite_tac[]) >>
   `mono Sets A.places B.places m.fP /\ mono Sets A.trans B.trans m.fT` by
     metis_tac[fagt_4_21_aux_41] >>
   `is_van_kampen_square Sets A.places B.places Cc.places D.places m.fP f.fP g.fP n.fP /\
    is_van_kampen_square Sets A.trans B.trans Cc.trans D.trans m.fT f.fT g.fT n.fT` by
     (conj_tac >> irule fagt_4_2 >> asm_rewrite_tac[]) >>
   `inj_ptmor Cc D n` by metis_tac[fagt_4_21_aux_44] >>
   `!x y. x IN A.places /\ y IN A.places /\ m.fP x = m.fP y ==> x = y` by
     metis_tac[fagt_4_21_aux_42] >>
   `!x y. x IN Cc.places /\ y IN Cc.places /\ n.fP x = n.fP y ==> x = y` by
     metis_tac[fagt_4_21_aux_42] >>
   `(!x y. x IN B.places /\ y IN B.places /\ g.fP x = g.fP y ==> x = y) \/
    (!x y. x IN D'.places /\ y IN D'.places /\ d.fP x = d.fP y ==> x = y)` by
     metis_tac[fagt_4_21_aux_44, fagt_4_21_aux_42] >>
   `(!x y. x IN A.places /\ y IN A.places /\ f.fP x = f.fP y ==> x = y) \/
    (!x y. x IN Cc'.places /\ y IN Cc'.places /\ c.fP x = c.fP y ==> x = y)` by
     metis_tac[fagt_4_21_aux_42] >>
   `is_pullback Sets (A'.places,Cc'.places,A.places,Cc.places) (f.fP,c.fP) (f'.fP,a.fP) /\
    is_pullback Sets (A'.trans,Cc'.trans,A.trans,Cc.trans) (f.fT,c.fT) (f'.fT,a.fT)` by
     (irule fagt_4_21_aux_40 >> asm_rewrite_tac[]) >>
   `is_pullback Sets (A'.places,B'.places,A.places,B.places) (m.fP,b.fP) (m'.fP,a.fP) /\
    is_pullback Sets (A'.trans,B'.trans,A.trans,B.trans) (m.fT,b.fT) (m'.fT,a.fT)` by
     (irule fagt_4_21_aux_40 >> asm_rewrite_tac[]) >>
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
          >- (imp_res_tac fagt_4_21_aux_21 >>
              asm_rewrite_tac[fagt_4_17_aux_10] >>
              rewrite_tac[GSYM fagt_4_21_aux_20] >> asm_rewrite_tac[]) >>
          disch_then ACCEPT_TAC)
      >> qpat_x_assum `is_van_kampen_square Sets A.trans _ _ _ _ _ _ _`
           (mp_tac o CONJUNCT2 o REWRITE_RULE [fagt_4_1_def]) >>
      disch_then (qspecl_then [`A'.trans`,`B'.trans`,`Cc'.trans`,
        `D'.trans`,`a.fT`,`b.fT`,`c.fT`,`d.fT`,`m'.fT`,`f'.fT`,`g'.fT`,
        `n'.fT`] mp_tac) >>
      impl_tac
      >- (imp_res_tac fagt_4_21_aux_21 >>
          asm_rewrite_tac[fagt_4_17_aux_10] >>
          rewrite_tac[GSYM fagt_4_21_aux_20] >> asm_rewrite_tac[]) >>
      disch_then ACCEPT_TAC) >>
   rpt (qpat_x_assum `is_van_kampen_square _ _ _ _ _ _ _ _ _` kall_tac) >>
   (eq_tac >> strip_tac
   >- (`is_pushout Sets (A'.places,B'.places,Cc'.places,D'.places) (m'.fP,f'.fP) (n'.fP,g'.fP) /\
        is_pushout Sets (A'.trans,B'.trans,Cc'.trans,D'.trans) (m'.fT,f'.fT) (n'.fT,g'.fT)` by
         (irule fagt_4_21_aux_37 >> asm_rewrite_tac[]) >>
       `is_pullback Sets (Cc'.places,D'.places,Cc.places,D.places) (n.fP,d.fP) (n'.fP,c.fP) /\
        is_pullback Sets (B'.places,D'.places,B.places,D.places) (g.fP,d.fP) (g'.fP,b.fP) /\
        is_pullback Sets (Cc'.trans,D'.trans,Cc.trans,D.trans) (n.fT,d.fT) (n'.fT,c.fT) /\
        is_pullback Sets (B'.trans,D'.trans,B.trans,D.trans) (g.fT,d.fT) (g'.fT,b.fT)` by
         metis_tac[] >>
       conj_tac >> irule fagt_4_21_aux_29 >> asm_rewrite_tac[])
   >> `(is_pullback Sets (Cc'.places,D'.places,Cc.places,D.places) (n.fP,d.fP) (n'.fP,c.fP) /\
        is_pullback Sets (Cc'.trans,D'.trans,Cc.trans,D.trans) (n.fT,d.fT) (n'.fT,c.fT)) /\
       (is_pullback Sets (B'.places,D'.places,B.places,D.places) (g.fP,d.fP) (g'.fP,b.fP) /\
        is_pullback Sets (B'.trans,D'.trans,B.trans,D.trans) (g.fT,d.fT) (g'.fT,b.fT))` by
        (conj_tac >> irule fagt_4_21_aux_40 >> asm_rewrite_tac[]) >>
   irule fagt_4_21_aux_30 >> asm_rewrite_tac[] >> metis_tac[]))
QED
