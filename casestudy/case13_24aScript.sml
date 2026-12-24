Theory case13_24a

Ancestors case13_24u1 case13_23 case13_22 case13_20 case13_18 case13_17 case13_16 case13_14 case13_8 agraph8_6 agraph8_4 agraph8_1 graph2_2 relation pred_set

(* aux for 13.24: every production of P-hat lies over a production of P *)
Theorem fagt_13_24_aux_1:
  !SIG Sd zc TG Ig A P p t NACbar.
    (p,t,NACbar) IN atgi_phat SIG Sd zc TG Ig A P ==> p IN P
Proof
  rw[fagt_13_24_u1_def] >> gvs[]
QED

(* aux for 13.24: the productions of P with their conditions in the shape Def 13.18 and Def 13.23 use *)
Definition fagt_13_24_aux_P_def:
  f1324_P P =
    {(L,Kg,R,l,r,tys,fagt_13_20_nacs NAC) | (L,Kg,R,l,r,tys,NAC) IN P}
End

(* aux for 13.24: a direct transformation of GG-hat, by a concrete production of P-hat (Def 13.17) *)
Definition fagt_13_24_aux_hstep_def:
  atgi_hat_step SIG Sd zc TG Ig A Mp Phat (G,tyG) (H,tyH) <=>
    ?L K R l r tys NAC tL tK tR NACbar m D k l' r' m' tyD.
      ((L,K,R,l,r,tys,NAC),(tL,tK,tR),NACbar) IN Phat /\
      fagt_13_17_trans SIG Sd zc TG Ig A Mp L K R l r tL tK tR
        (fagt_13_20_nacs NACbar) G tyG m D H k l' r' m' tyD tyH
End

(* aux for 13.24: the language of GG-hat *)
Definition fagt_13_24_aux_hlang_def:
  atgi_hat_language SIG Sd zc TG Ig A Mp G tyG Phat =
    {(H,tyH) | RTC (atgi_hat_step SIG Sd zc TG Ig A Mp Phat) (G,tyG) (H,tyH)}
End

(* aux for 13.24: a concrete clan morphism stays one when changed off the carriers *)
Theorem fagt_13_24_aux_2:
  !SIG Sd zc TG Ig A G D ty ty'.
    is_concrete_clan_morphism SIG Sd zc TG Ig A G D ty /\
    (!v. v IN G.VG ==> ty'.fVG v = ty.fVG v) /\
    (!v. v IN G.VD ==> ty'.fVD v = ty.fVD v) /\
    (!e. e IN G.EG ==> ty'.fEG e = ty.fEG e) /\
    (!e. e IN G.ENA ==> ty'.fENA e = ty.fENA e) /\
    (!e. e IN G.EEA ==> ty'.fEEA e = ty.fEEA e) ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A G D ty'
Proof
  rpt strip_tac >>
  fs[fagt_13_8_concrete_def] >>
  `is_attr_graph SIG Sd G D` by fs[fagt_13_8_def] >>
  `wf_egraph G` by fs[fagt_8_4_def] >>
  `!s d. s IN Sd /\ d IN D.carrier s ==> d IN G.VD` by
    (fs[fagt_8_4_def] >> rw[IN_BIGUNION, PULL_EXISTS] >> metis_tac[]) >>
  fs[fagt_8_1_def] >>
  fs[fagt_13_8_def] >> rw[] >> metis_tac[]
QED

(* aux for 13.24: Def 13.18's transformation does not see type_H off the carriers of H *)
Theorem fagt_13_24_aux_3:
  !SIG Sd zc TG Ig A Mp L K R l r tyL tyR NAC G tyG m D H k l' r' m' tyD tyH tyH'.
    fagt_13_18_trans SIG Sd zc TG Ig A Mp L K R l r tyL tyR NAC G tyG m D H
      k l' r' m' tyD tyH /\
    (!v. v IN (FST H).VG ==> tyH'.fVG v = tyH.fVG v) /\
    (!v. v IN (FST H).VD ==> tyH'.fVD v = tyH.fVD v) /\
    (!e. e IN (FST H).EG ==> tyH'.fEG e = tyH.fEG e) /\
    (!e. e IN (FST H).ENA ==> tyH'.fENA e = tyH.fENA e) /\
    (!e. e IN (FST H).EEA ==> tyH'.fEEA e = tyH.fEEA e) ==>
    fagt_13_18_trans SIG Sd zc TG Ig A Mp L K R l r tyL tyR NAC G tyG m D H
      k l' r' m' tyD tyH'
Proof
  rpt gen_tac >> strip_tac >>
  `is_egmor (FST D) (FST H) (FST r') /\ is_egmor (FST R) (FST H) (FST m')` by
    fs[fagt_13_18_trans_def, fagt_2_16_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH'` by
    (irule fagt_13_24_aux_2 >> qexists_tac `tyH` >> fs[fagt_13_18_trans_def]) >>
  fs[fagt_8_1_egmor_def] >>
  fs[fagt_13_18_trans_def]
QED

(* aux for 13.24: Def 13.17's transformation does not see type_H off the carriers of H *)
Theorem fagt_13_24_aux_4:
  !SIG Sd zc TG Ig A Mp L K R l r tL tK tR NACbar G tyG m D H k l' r' m' tyD tyH tyH'.
    fagt_13_17_trans SIG Sd zc TG Ig A Mp L K R l r tL tK tR NACbar G tyG m D H
      k l' r' m' tyD tyH /\
    (!v. v IN (FST H).VG ==> tyH'.fVG v = tyH.fVG v) /\
    (!v. v IN (FST H).VD ==> tyH'.fVD v = tyH.fVD v) /\
    (!e. e IN (FST H).EG ==> tyH'.fEG e = tyH.fEG e) /\
    (!e. e IN (FST H).ENA ==> tyH'.fENA e = tyH.fENA e) /\
    (!e. e IN (FST H).EEA ==> tyH'.fEEA e = tyH.fEEA e) ==>
    fagt_13_17_trans SIG Sd zc TG Ig A Mp L K R l r tL tK tR NACbar G tyG m D H
      k l' r' m' tyD tyH'
Proof
  rpt gen_tac >> strip_tac >>
  `is_egmor (FST D) (FST H) (FST r') /\ is_egmor (FST R) (FST H) (FST m')` by
    fs[fagt_13_17_trans_def, fagt_2_16_def, fagt_8_6_def, fagt_8_4_mor_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH'` by
    (irule fagt_13_24_aux_2 >> qexists_tac `tyH` >> fs[fagt_13_17_trans_def]) >>
  `egmor_comp (FST D) tyH' (FST r') = egmor_comp (FST D) tyH (FST r') /\
   egmor_comp (FST R) tyH' (FST m') = egmor_comp (FST R) tyH (FST m')` by
    (fs[fagt_8_1_egmor_def] >>
     simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[]) >>
  fs[fagt_13_17_trans_def]
QED

(* aux for 13.24: two relations that agree on an invariant have the same reachable sets *)
Theorem fagt_13_24_aux_5:
  !Q R1 R2.
    (!x y. Q x ==> (R1 x y <=> R2 x y)) /\ (!x y. Q x /\ R1 x y ==> Q y) ==>
    !x y. Q x ==> (RTC R1 x y <=> RTC R2 x y)
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. RTC R1 x y ==> Q x ==> RTC R2 x y` by
    (ho_match_mp_tac RTC_INDUCT >> rw[] >> metis_tac[RTC_RULES]) >>
  `!x y. RTC R2 x y ==> Q x ==> RTC R1 x y` by
    (ho_match_mp_tac RTC_INDUCT >> rw[] >> metis_tac[RTC_RULES]) >>
  metis_tac[]
QED

(* aux for 13.24: Thm 13.22 for a typing of H that need not be ARB off the carriers *)
Theorem fagt_13_24_aux_6:
  !SIG Sd zc TG Ig A Mp (L : ('eea,'eg,'ena,'vd,'vg) egraph) (DL : ('vd,'o,'s) alg)
     (Kg : ('eea,'eg,'ena,'vd,'vg) egraph) DK
     (R : ('eea,'eg,'ena,'vd,'vg) egraph) DR lG lD rG rD tyL tyK tyR NAC
     (G : ('eea,'eg,'ena,'vd,'vg) egraph) DG tyG mG mD AD AH d l' r' m' tyH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    fagt_13_16 SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
      (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A G DG tyG /\
    gluing_condition_AGraphs SIG Sd (L,DL) (Kg,DK) (R,DR) (G,DG) (lG,lD) (rG,rD)
      (mG,mD) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(L,DL),AD,(G,DG)) ((lG,lD),d) (l',(mG,mD)) /\
    is_pushout (AGraphs SIG Sd) ((Kg,DK),(R,DR),AD,AH) ((rG,rD),d) (r',m') ==>
    (fagt_13_18_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
       tyL tyR (fagt_13_20_nacs NAC) (G,DG) tyG (mG,mD) AD AH d l' r' m'
       (egmor_comp (FST AD) tyG (FST l')) tyH <=>
     ?tK tR NACbar.
       fagt_13_16_concrete SIG Sd zc TG Ig A (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (tyL,tyK,tyR) NAC (egmor_comp L tyG mG,tK,tR) NACbar /\
       fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (egmor_comp L tyG mG) tK tR (fagt_13_20_nacs NACbar) (G,DG) tyG (mG,mD)
         AD AH d l' r' m' (egmor_comp (FST AD) tyG (FST l')) tyH)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `ty0 = egmor_comp (FST AH) tyH (egmor_id (FST AH))` >>
  `(!v. v IN (FST AH).VG ==> ty0.fVG v = tyH.fVG v) /\
   (!v. v IN (FST AH).VD ==> ty0.fVD v = tyH.fVD v) /\
   (!e. e IN (FST AH).EG ==> ty0.fEG e = tyH.fEG e) /\
   (!e. e IN (FST AH).ENA ==> ty0.fENA e = tyH.fENA e) /\
   (!e. e IN (FST AH).EEA ==> ty0.fEEA e = tyH.fEEA e) /\
   (!v. v NOTIN (FST AH).VG ==> ty0.fVG v = ARB) /\
   (!v. v NOTIN (FST AH).VD ==> ty0.fVD v = ARB) /\
   (!e. e NOTIN (FST AH).EG ==> ty0.fEG e = ARB) /\
   (!e. e NOTIN (FST AH).ENA ==> ty0.fENA e = ARB) /\
   (!e. e NOTIN (FST AH).EEA ==> ty0.fEEA e = ARB)` by
    simp[Abbr `ty0`, egmor_comp_def, egmor_id_def] >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`L`,`DL`,`Kg`,`DK`,`R`,`DR`,`lG`,`lD`,
    `rG`,`rD`,`tyL`,`tyK`,`tyR`,`NAC`,`G`,`DG`,`tyG`,`mG`,`mD`,`AD`,`AH`,`d`,`l'`,
    `r'`,`m'`,`ty0`] mp_tac fagt_13_22 >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> eq_tac >> strip_tac
  >- (qpat_x_assum `_ <=> _` (mp_tac o iffLR) >>
      impl_tac
      >- (irule fagt_13_24_aux_3 >> qexists_tac `tyH` >> asm_rewrite_tac[]) >>
      strip_tac >>
      qexistsl_tac [`tK`,`tR`,`NACbar`] >> asm_rewrite_tac[] >>
      irule fagt_13_24_aux_4 >> qexists_tac `ty0` >>
      asm_rewrite_tac[] >> metis_tac[])
  >- (`fagt_13_17_trans SIG Sd zc TG Ig A Mp (L,DL) (Kg,DK) (R,DR) (lG,lD) (rG,rD)
         (egmor_comp L tyG mG) tK tR (fagt_13_20_nacs NACbar) (G,DG) tyG (mG,mD)
         AD AH d l' r' m' (egmor_comp (FST AD) tyG (FST l')) ty0` by
        (irule fagt_13_24_aux_4 >> qexists_tac `tyH` >> asm_rewrite_tac[]) >>
      `tR = egmor_comp R ty0 (FST m')` by fs[fagt_13_17_trans_def] >>
      `(!v. v NOTIN R.VG ==> tR.fVG v = ARB) /\ (!v. v NOTIN R.VD ==> tR.fVD v = ARB) /\
       (!e. e NOTIN R.EG ==> tR.fEG e = ARB) /\ (!e. e NOTIN R.ENA ==> tR.fENA e = ARB) /\
       (!e. e NOTIN R.EEA ==> tR.fEEA e = ARB)` by
        (pop_assum SUBST1_TAC >> simp[egmor_comp_def]) >>
      qpat_x_assum `_ <=> _` (mp_tac o iffRL) >>
      impl_tac
      >- (qexistsl_tac [`tK`,`tR`,`NACbar`] >> asm_rewrite_tac[]) >>
      strip_tac >>
      irule fagt_13_24_aux_3 >> qexists_tac `ty0` >> asm_rewrite_tac[] >>
      metis_tac[])
QED

(* aux for 13.24: the same, with the objects and morphisms of AGraphs as variables *)
Theorem fagt_13_24_aux_7:
  !SIG Sd zc TG Ig A Mp
     (L : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) Kg R l r tyL tyK tyR NAC
     G tyG m D H d l' r' m' tyH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    fagt_13_16 SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\
    gluing_condition_AGraphs SIG Sd L Kg R G l r m /\
    is_pushout (AGraphs SIG Sd) (Kg,L,D,G) (l,d) (l',m) /\
    is_pushout (AGraphs SIG Sd) (Kg,R,D,H) (r,d) (r',m') ==>
    (fagt_13_18_trans SIG Sd zc TG Ig A Mp L Kg R l r tyL tyR (fagt_13_20_nacs NAC)
       G tyG m D H d l' r' m' (egmor_comp (FST D) tyG (FST l')) tyH <=>
     ?tK tR NACbar.
       fagt_13_16_concrete SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC
         (egmor_comp (FST L) tyG (FST m),tK,tR) NACbar /\
       fagt_13_17_trans SIG Sd zc TG Ig A Mp L Kg R l r
         (egmor_comp (FST L) tyG (FST m)) tK tR (fagt_13_20_nacs NACbar) G tyG m
         D H d l' r' m' (egmor_comp (FST D) tyG (FST l')) tyH)
Proof
  rpt gen_tac >>
  PairCases_on `L` >> PairCases_on `Kg` >> PairCases_on `R` >>
  PairCases_on `l` >> PairCases_on `r` >> PairCases_on `G` >>
  PairCases_on `m` >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >>
  strip_tac >> drule_all fagt_13_24_aux_6 >>
  disch_then MATCH_ACCEPT_TAC
QED

(* aux for 13.24: from a concretely typed graph, GG and GG-hat have the same direct transformations *)
Theorem fagt_13_24_aux_8:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG H tyH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    (!p. p IN P ==>
       ?L Kg R l r tyL tyK tyR NAC.
         p = (L,Kg,R,l,r,(tyL,tyK,tyR),NAC) /\
         fagt_13_16 SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC) /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG ==>
    (atgi_step SIG Sd zc TG Ig A Mp (f1324_P P) (G,tyG) (H,tyH) <=>
     atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P) (G,tyG) (H,tyH))
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[fagt_13_23_step_def, fagt_13_24_aux_hstep_def] >>
  eq_tac >> strip_tac
  >- (rename1 `fagt_13_18_trans SIG Sd zc TG Ig A Mp L Kg R` >>
      `?NAC0. NAC = fagt_13_20_nacs NAC0 /\ (L,Kg,R,l,r,(tyL,tyK,tyR),NAC0) IN P` by
        (fs[fagt_13_24_aux_P_def] >> metis_tac[]) >>
      `fagt_13_16 SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC0` by
        (first_x_assum drule >> simp[]) >>
      `gluing_condition_AGraphs SIG Sd L Kg R G l r m /\
       is_pushout (AGraphs SIG Sd) (Kg,L,D,G) (l,k) (l',m) /\
       is_pushout (AGraphs SIG Sd) (Kg,R,D,H) (r,k) (r',m') /\
       tyD = egmor_comp (FST D) tyG (FST l')` by
        fs[fagt_13_18_trans_def, fagt_13_18_def] >>
      qpat_x_assum `NAC = _` SUBST_ALL_TAC >>
      qpat_x_assum `tyD = _` SUBST_ALL_TAC >>
      drule_all (iffLR fagt_13_24_aux_7) >> strip_tac >>
      qexistsl_tac [`L`,`Kg`,`R`,`l`,`r`,`(tyL,tyK,tyR)`,`NAC0`,
                    `egmor_comp (FST L) tyG (FST m)`,`tK`,`tR`,`NACbar`,`m`,`D`,`k`,
                    `l'`,`r'`,`m'`,`egmor_comp (FST D) tyG (FST l')`] >>
      asm_rewrite_tac[] >>
      PairCases_on `L` >> PairCases_on `Kg` >> PairCases_on `R` >>
      PairCases_on `l` >> PairCases_on `r` >>
      simp[fagt_13_24_u1_def] >> fs[])
  >- (rename1 `fagt_13_17_trans SIG Sd zc TG Ig A Mp L Kg R` >>
      `?tyL tyK tyR. tys = (tyL,tyK,tyR) /\ (L,Kg,R,l,r,(tyL,tyK,tyR),NAC) IN P /\
         fagt_13_16_concrete SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC (tL,tK,tR) NACbar` by
        (PairCases_on `L` >> PairCases_on `Kg` >> PairCases_on `R` >>
         PairCases_on `l` >> PairCases_on `r` >> PairCases_on `tys` >>
         fs[fagt_13_24_u1_def]) >>
      `fagt_13_16 SIG Sd zc TG Ig A L Kg R l r (tyL,tyK,tyR) NAC` by
        (first_x_assum drule >> simp[]) >>
      `gluing_condition_AGraphs SIG Sd L Kg R G l r m /\
       is_pushout (AGraphs SIG Sd) (Kg,L,D,G) (l,k) (l',m) /\
       is_pushout (AGraphs SIG Sd) (Kg,R,D,H) (r,k) (r',m') /\
       egmor_comp (FST D) tyG (FST l') = tyD /\
       egmor_comp (FST L) tyG (FST m) = tL` by
        fs[fagt_13_17_trans_def, fagt_13_17_def] >>
      qpat_x_assum `_ = tyD` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `_ = tL` (SUBST_ALL_TAC o SYM) >>
      qexistsl_tac [`L`,`Kg`,`R`,`l`,`r`,`tyL`,`tyK`,`tyR`,`fagt_13_20_nacs NAC`,`m`,`D`,`k`,
                    `l'`,`r'`,`m'`,`egmor_comp (FST D) tyG (FST l')`] >>
      conj_tac >- (simp[fagt_13_24_aux_P_def] >> metis_tac[]) >>
      irule (iffRL fagt_13_24_aux_7) >> asm_rewrite_tac[] >>
      metis_tac[])
QED

(* Thm 13.24(1) p279 l36 | deps: Thm 13.22, Constr 13.24-u1, Def 13.23, Def 13.16, Def 13.17, Def 13.18, Lem 13.20 | proof: book *)
Theorem fagt_13_24_1:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    atgi_grammar SIG Sd zc TG Ig A G tyG P ==>
    atgi_language SIG Sd zc TG Ig A Mp G tyG (f1324_P P) =
    atgi_hat_language SIG Sd zc TG Ig A Mp G tyG (atgi_phat SIG Sd zc TG Ig A P)
Proof
  rpt gen_tac >> rewrite_tac[fagt_13_23_def] >> strip_tac >>
  (* 1 *)
  qspecl_then [`\x. is_concrete_clan_morphism SIG Sd zc TG Ig A (FST (FST x)) (SND (FST x)) (SND x)`,
               `atgi_step SIG Sd zc TG Ig A Mp (f1324_P P)`,
               `atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P)`]
    mp_tac fagt_13_24_aux_5 >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> PairCases_on `x` >> PairCases_on `y` >>
          simp[] >> strip_tac >>
          qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`(x0,x1)`,`x2`,`(y0,y1)`,`y2`]
            mp_tac fagt_13_24_aux_8 >>
          simp[])
      >- (rpt gen_tac >> PairCases_on `x` >> PairCases_on `y` >>
          simp[fagt_13_23_step_def, fagt_13_18_trans_def] >> rpt strip_tac >> fs[])) >>
  (* 2 *)
  disch_then (qspec_then `(G,tyG)` mp_tac) >> simp[] >> strip_tac >>
  simp[fagt_13_23_lang_def, fagt_13_24_aux_hlang_def]
QED
