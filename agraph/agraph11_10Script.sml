Theory agraph11_10

Ancestors agraph11_9 agraph11_8 agraph11_7 agraph11_5 hlr4_1 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1 graph2_2 catA_1 pred_set

(* aux for 11.10: a commuting square of Alg commutes in Sets for every sort *)
Theorem fagt_11_10_aux_1:
  !SIG (X : ('a,'o,'s) alg) (Y : ('a,'o,'s) alg) (Y' : ('a,'o,'s) alg)
     (Z : ('a,'o,'s) alg) g f g' f'.
    (Alg SIG).comp X Y Z g f = (Alg SIG).comp X Y' Z g' f' ==>
    !s. Sets.comp (X.carrier s) (Y.carrier s) (Z.carrier s) (g s) (f s) =
        Sets.comp (X.carrier s) (Y'.carrier s) (Z.carrier s) (g' s) (f' s)
Proof
  rw[fagt_B_9_def, Sets_def, FUN_EQ_THM]
QED

(* aux for 11.10: a morphism of AGSIG-Alg is a map of Sets for every sort *)
Theorem fagt_11_10_aux_2:
  !GSIG DSIG (A : ('a,'o,'s) alg) B h.
    h IN (AGSIG_Alg GSIG DSIG).hom A B ==>
    !s. h s IN Sets.hom (A.carrier s) (B.carrier s)
Proof
  rw[fagt_11_2_cat_def, fagt_B_9_def] >> metis_tac[fagt_11_9_aux_hom_sets]
QED

(* aux for 11.10: a pullback of AGSIG-Alg is a pullback in Sets for every sort *)
Theorem fagt_11_10_aux_3:
  !GSIG DSIG (A : ('a,'o,'s) alg) B Cc D m f g n.
    INFINITE univ(:'a) /\
    is_pullback (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (n,g) (m,f) ==>
    !s. is_pullback Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                         (n s, g s) (m s, f s)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`] mp_tac
    (CONJUNCT1 (CONJUNCT2 fagt_11_9)) >>
  impl_tac >- fs[fagt_2_22_def] >>
  simp[]
QED

(* aux for 11.10: a pushout of AGSIG-Alg along M is a pushout in Sets for every sort *)
Theorem fagt_11_10_aux_4:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    (A,(m,B)) IN agsig_M GSIG DSIG ==>
    !s. is_pushout Sets (A.carrier s, B.carrier s, Cc.carrier s, D.carrier s)
                        (m s, f s) (n s, g s)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`GSIG`,`DSIG`,`A`,`B`,`Cc`,`D`,`m`,`f`,`n`,`g`] mp_tac
    (CONJUNCT1 (CONJUNCT2 fagt_11_8)) >>
  impl_tac >- fs[fagt_2_16_def] >>
  simp[]
QED

(* aux for 11.10: the bottom is a VK square in Sets for every sort *)
Theorem fagt_11_10_aux_5:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    (A,(m,B)) IN agsig_M GSIG DSIG ==>
    !s. is_van_kampen_square Sets (A.carrier s) (B.carrier s) (Cc.carrier s)
                             (D.carrier s) (m s) (f s) (g s) (n s)
Proof
  rpt strip_tac >> match_mp_tac fagt_4_2 >>
  drule_all fagt_11_10_aux_4 >> strip_tac >>
  drule_all fagt_11_8_aux_34 >> strip_tac >>
  simp[fagt_2_15_aux_1] >>
  metis_tac[fagt_11_9_aux_hom_sets]
QED

(* aux for 11.10: the VK equivalence of the cube in Sets for every sort *)
Theorem fagt_11_10_aux_6:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g
     A' B' Cc' D' a b c d m' f' g' n'.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    (A,(m,B)) IN agsig_M GSIG DSIG /\
    a IN (AGSIG_Alg GSIG DSIG).hom A' A /\ b IN (AGSIG_Alg GSIG DSIG).hom B' B /\
    c IN (AGSIG_Alg GSIG DSIG).hom Cc' Cc /\ d IN (AGSIG_Alg GSIG DSIG).hom D' D /\
    m' IN (AGSIG_Alg GSIG DSIG).hom A' B' /\ f' IN (AGSIG_Alg GSIG DSIG).hom A' Cc' /\
    g' IN (AGSIG_Alg GSIG DSIG).hom B' D' /\ n' IN (AGSIG_Alg GSIG DSIG).hom Cc' D' /\
    (AGSIG_Alg GSIG DSIG).comp A' A Cc f a = (AGSIG_Alg GSIG DSIG).comp A' Cc' Cc c f' /\
    (AGSIG_Alg GSIG DSIG).comp A' A B m a = (AGSIG_Alg GSIG DSIG).comp A' B' B b m' /\
    (AGSIG_Alg GSIG DSIG).comp A' B' D' g' m' = (AGSIG_Alg GSIG DSIG).comp A' Cc' D' n' f' /\
    (AGSIG_Alg GSIG DSIG).comp Cc' D' D d n' = (AGSIG_Alg GSIG DSIG).comp Cc' Cc D n c /\
    (AGSIG_Alg GSIG DSIG).comp B' D' D d g' = (AGSIG_Alg GSIG DSIG).comp B' B D g b /\
    (AGSIG_Alg GSIG DSIG).comp A B D g m = (AGSIG_Alg GSIG DSIG).comp A Cc D n f /\
    is_pullback (AGSIG_Alg GSIG DSIG) (A',Cc',A,Cc) (f,c) (f',a) /\
    is_pullback (AGSIG_Alg GSIG DSIG) (A',B',A,B) (m,b) (m',a) ==>
    !s. is_pushout Sets (A'.carrier s, B'.carrier s, Cc'.carrier s, D'.carrier s)
                        (m' s, f' s) (n' s, g' s) <=>
        is_pullback Sets (Cc'.carrier s, D'.carrier s, Cc.carrier s, D.carrier s)
                         (n s, d s) (n' s, c s) /\
        is_pullback Sets (B'.carrier s, D'.carrier s, B.carrier s, D.carrier s)
                         (g s, d s) (g' s, b s)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  drule_all fagt_11_10_aux_5 >>
  disch_then (qspec_then `s` (mp_tac o REWRITE_RULE [fagt_4_1_def])) >>
  strip_tac >>
  pop_assum (qspecl_then [`A'.carrier s`,`B'.carrier s`,`Cc'.carrier s`,`D'.carrier s`,
                          `a s`,`b s`,`c s`,`d s`,`m' s`,`f' s`,`g' s`,`n' s`] mp_tac) >>
  disch_then match_mp_tac >>
  imp_res_tac fagt_11_10_aux_2 >>
  imp_res_tac fagt_11_10_aux_3 >>
  fs[fagt_11_2_cat_def] >>
  imp_res_tac fagt_11_10_aux_1 >>
  rpt conj_tac >> TRY (first_assum MATCH_ACCEPT_TAC) >> simp[Sets_def]
QED

(* Lem 11.10 p229 l29 | deps: Lem 11.8, Lem 11.9, Def 4.1, Fact 4.2, Def 11.5 | proof: book *)
Theorem fagt_11_10:
  !(GSIG : ('o,'s) alg_sig) DSIG (A : ('a,'o,'s) alg) B Cc D m f n g.
    INFINITE univ(:'a) /\ is_attr_graph_sig GSIG DSIG /\
    is_pushout (AGSIG_Alg GSIG DSIG) (A,B,Cc,D) (m,f) (n,g) /\
    (A,(m,B)) IN agsig_M GSIG DSIG ==>
    is_van_kampen_square (AGSIG_Alg GSIG DSIG) A B Cc D m f g n
Proof
  rpt strip_tac >> simp[fagt_4_1_def] >> rpt gen_tac >> strip_tac >>
  (* 1 *)
  drule_all fagt_11_10_aux_6 >> strip_tac >>
  (* 4 *)
  `(A',(m',B')) IN agsig_M GSIG DSIG` by
    (qspecl_then [`GSIG`,`DSIG`,`A'`,`B'`,`A`,`B`,`m'`,`a`,`b`,`m`] mp_tac
       (UNDISCH (CONJUNCT2 (CONJUNCT2 fagt_11_9))) >>
     fs[fagt_11_7_aux_2]) >>
  eq_tac >> strip_tac
  (* 6-8 *)
  >- (drule_all fagt_11_10_aux_4 >> strip_tac >>
      `!s. is_pullback Sets (Cc'.carrier s, D'.carrier s, Cc.carrier s, D.carrier s)
                            (n s, d s) (n' s, c s) /\
           is_pullback Sets (B'.carrier s, D'.carrier s, B.carrier s, D.carrier s)
                            (g s, d s) (g' s, b s)` by metis_tac[] >>
      conj_tac >> irule (cj 1 (SPEC_ALL (CONJUNCT1 (CONJUNCT2 fagt_11_9)))) >>
      fs[fagt_2_16_def]) >>
  (* 2, 3, 5 *)
  irule (cj 1 (SPEC_ALL (CONJUNCT1 (CONJUNCT2 fagt_11_8)))) >>
  imp_res_tac fagt_11_10_aux_3 >>
  simp[] >> metis_tac[]
QED
