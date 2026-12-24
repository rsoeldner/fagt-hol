Theory case13_25c2

Ancestors case13_25c1 case13_24 case13_24c case13_24b case13_24a case13_24u1 case13_23 case13_17 case13_12 case13_10 case13_9 case13_8 case13_4 case13_1 agraph8_12 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_8 catA_1b catA_1 relation pair pred_set

(* aux for 13.25-c2: the concrete closure sits inside the abstract closure (the inclusion j) *)
Theorem fagt_13_25_c2_aux_1:
  !Ig A TG.
    (concrete_closure Ig A TG).VG SUBSET (abstract_closure Ig TG).VG /\
    (concrete_closure Ig A TG).EG SUBSET (abstract_closure Ig TG).EG /\
    (concrete_closure Ig A TG).ENA SUBSET (abstract_closure Ig TG).ENA /\
    (concrete_closure Ig A TG).EEA SUBSET (abstract_closure Ig TG).EEA
Proof
  rw[fagt_13_4_concrete_def, fagt_13_4_def, SUBSET_DEF] >> gvs[fagt_13_4_def]
QED

(* aux for 13.25-c2: the inclusion j of ATG-hat into ATG-bar, identities on the carriers *)
Definition fagt_13_25_c2_aux_j_def:
  f1325_j zc SIG Ig A TG =
    (egmor_id (concrete_closure Ig A TG),
     (\s x. if x IN (final_alg_on zc SIG).carrier s then x else ARB))
End

(* aux for 13.25-c2: a typing of an attributed graph over ATG-hat *)
Definition fagt_13_25_c2_aux_cty_def:
  f1325_cty SIG Sd zc TG Ig A X t <=>
    is_attr_gmor SIG Sd (FST X) (SND X) (concrete_closure Ig A TG) (final_alg_on zc SIG)
      (FST t) (SND t)
End

(* aux for 13.25-c2: a production typed over ATG-hat: all its typings and NAC typings go to ATG-hat *)
Definition fagt_13_25_c2_aux_cprod_def:
  f1325_cprod SIG Sd zc TG Ig A ((L,Kg,R,l,r),(tL,tK,tR),NACs) <=>
    f1325_cty SIG Sd zc TG Ig A L tL /\ f1325_cty SIG Sd zc TG Ig A Kg tK /\
    f1325_cty SIG Sd zc TG Ig A R tR /\
    (!N DN n tN. (N,DN,n,tN) IN NACs ==> f1325_cty SIG Sd zc TG Ig A (N,DN) tN)
End

(* aux for 13.25-c2: a direct transformation of GG-bar', a double pushout of graphs typed over ATG-hat, with NACs *)
Definition fagt_13_25_c2_aux_cstep_def:
  f1325_cstep SIG Sd zc TG Ig A Mp Pc (G,tG) (H,tH) <=>
    ?L Kg R l r tL tK tR NACc m D k l' r' m' tD.
      ((L,Kg,R,l,r),(tL,tK,tR),NACc) IN Pc /\
      gluing_condition_AGraphs SIG Sd L Kg R G l r m /\
      is_pushout (AGraphs SIG Sd) (Kg,L,D,G) (l,k) (l',m) /\
      is_pushout (AGraphs SIG Sd) (Kg,R,D,H) (r,k) (r',m') /\
      f1325_cty SIG Sd zc TG Ig A G tG /\ f1325_cty SIG Sd zc TG Ig A H tH /\
      f1324_comp L tG m = tL /\ f1324_comp D tG l' = tD /\
      f1324_comp Kg tD k = tK /\ f1324_comp D tH r' = tD /\
      f1324_comp R tH m' = tR /\
      (!N DN n tN o'.
         (N,DN,n,tN) IN NACc /\ o' IN Mp /\
         o' IN (AGraphs SIG Sd).hom (N,DN) G /\
         (AGraphs SIG Sd).comp L (N,DN) G o' n = m /\
         f1324_comp (N,DN) tG o' = tN ==> F)
End

(* aux for 13.25-c2: the language of GG-bar' *)
Definition fagt_13_25_c2_aux_clang_def:
  f1325_clang SIG Sd zc TG Ig A Mp G tG Pc =
    {(H,tH) | RTC (f1325_cstep SIG Sd zc TG Ig A Mp Pc) (G,tG) (H,tH)}
End

(* aux for 13.25-c2: ATG-hat is an attributed graph over the final algebra *)
Theorem fagt_13_25_c2_aux_2:
  !SIG Sd zc TG Ig A.
    is_atgi SIG Sd zc TG Ig A ==>
    is_attr_graph SIG Sd (concrete_closure Ig A TG) (final_alg_on zc SIG)
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd TG (final_alg_on zc SIG)` by fs[fagt_13_1_def, fagt_8_7_atg_def] >>
  `!x n. n IN clan Ig x ==> n IN TG.VG` by fs[fagt_13_1_clan_def, fagt_13_1_def] >>
  fs[fagt_8_4_def, fagt_8_1_def] >>
  rw[fagt_13_4_concrete_def, fagt_13_4_def] >> gvs[] >> metis_tac[]
QED

(* aux for 13.25-c2: a typing over ATG-bar whose u_ATG image is concrete is a typing over ATG-hat *)
Theorem fagt_13_25_c2_aux_3:
  !SIG Sd zc TG Ig A X t.
    is_atgi SIG Sd zc TG Ig A /\ f1324_bty SIG Sd zc TG Ig X t /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X) (f1324_U zc SIG (FST X) t) ==>
    f1325_cty SIG Sd zc TG Ig A X t
Proof
  rpt strip_tac >>
  drule fagt_13_25_c2_aux_2 >> strip_tac >>
  fs[fagt_13_25_c2_aux_cty_def, fagt_13_24_aux_bty_def, fagt_8_4_mor_def] >>
  `wf_egraph (FST X)` by fs[fagt_8_4_def] >>
  `!v. v IN (FST X).VG ==> (FST t).fVG v NOTIN A` by
    (fs[fagt_13_8_concrete_def, fagt_13_24_aux_U_def, egmor_comp_def, fagt_13_9_def] >>
     metis_tac[]) >>
  qabbrev_tac `C = abstract_closure Ig TG` >>
  qabbrev_tac `f = FST t` >>
  `(concrete_closure Ig A TG).VG = C.VG DIFF A /\
   (concrete_closure Ig A TG).VD = C.VD /\
   (concrete_closure Ig A TG).EG =
     {x | x IN C.EG /\ FST x IN C.VG DIFF A /\ SND (SND x) IN C.VG DIFF A} /\
   (concrete_closure Ig A TG).ENA = {x | x IN C.ENA /\ FST x IN C.VG DIFF A} /\
   (concrete_closure Ig A TG).EEA =
     {x | x IN C.EEA /\ FST x IN {y | y IN C.EG /\ FST y IN C.VG DIFF A /\
                                       SND (SND y) IN C.VG DIFF A}} /\
   (concrete_closure Ig A TG).sourceG = C.sourceG /\
   (concrete_closure Ig A TG).targetG = C.targetG /\
   (concrete_closure Ig A TG).sourceNA = C.sourceNA /\
   (concrete_closure Ig A TG).targetNA = C.targetNA /\
   (concrete_closure Ig A TG).sourceEA = C.sourceEA /\
   (concrete_closure Ig A TG).targetEA = C.targetEA` by
    simp[Abbr `C`, fagt_13_4_concrete_def, fagt_13_4_def] >>
  `(!x. C.sourceG x = FST x /\ C.targetG x = SND (SND x)) /\
   (!y. C.sourceNA y = FST y) /\ (!z. C.sourceEA z = FST z)` by
    simp[Abbr `C`, fagt_13_4_def] >>
  fs[fagt_8_1_egmor_def, fagt_8_1_def] >>
  `!e. e IN (FST X).EG ==> f.fEG e IN (concrete_closure Ig A TG).EG` by
    (rw[] >> metis_tac[]) >>
  rw[] >> metis_tac[]
QED

(* aux for 13.25-c2: a typing over ATG-hat is a typing over ATG-bar *)
Theorem fagt_13_25_c2_aux_4:
  !SIG Sd zc TG Ig A X t.
    is_atgi SIG Sd zc TG Ig A /\ f1325_cty SIG Sd zc TG Ig A X t ==> f1324_bty SIG Sd zc TG Ig X t
Proof
  rpt strip_tac >>
  `is_attr_graph SIG Sd (abstract_closure Ig TG) (final_alg_on zc SIG)` by
    metis_tac[fagt_13_10, fagt_13_8_def] >>
  fs[fagt_13_25_c2_aux_cty_def, fagt_13_24_aux_bty_def, fagt_8_4_mor_def,
     fagt_8_1_egmor_def] >>
  `(concrete_closure Ig A TG).VD = (abstract_closure Ig TG).VD /\
   (concrete_closure Ig A TG).sourceG = (abstract_closure Ig TG).sourceG /\
   (concrete_closure Ig A TG).targetG = (abstract_closure Ig TG).targetG /\
   (concrete_closure Ig A TG).sourceNA = (abstract_closure Ig TG).sourceNA /\
   (concrete_closure Ig A TG).targetNA = (abstract_closure Ig TG).targetNA /\
   (concrete_closure Ig A TG).sourceEA = (abstract_closure Ig TG).sourceEA /\
   (concrete_closure Ig A TG).targetEA = (abstract_closure Ig TG).targetEA` by
    simp[fagt_13_4_concrete_def] >>
  fs[] >> rpt conj_tac >> rpt strip_tac >> fs[] >>
  metis_tac[SUBSET_DEF, fagt_13_25_c2_aux_1]
QED

(* aux for 13.25-c2: u_ATG after a typing over ATG-hat is a concrete clan morphism *)
Theorem fagt_13_25_c2_aux_5:
  !SIG Sd zc TG Ig A X t.
    is_atgi SIG Sd zc TG Ig A /\ f1325_cty SIG Sd zc TG Ig A X t ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X) (f1324_U zc SIG (FST X) t)
Proof
  rpt strip_tac >>
  `f1324_bty SIG Sd zc TG Ig X t` by metis_tac[fagt_13_25_c2_aux_4] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X) (f1324_U zc SIG (FST X) t)` by
    metis_tac[fagt_13_24_aux_13] >>
  rw[fagt_13_8_concrete_def] >>
  fs[fagt_13_25_c2_aux_cty_def, fagt_8_4_mor_def, fagt_8_1_egmor_def] >>
  `(FST t).fVG n IN (concrete_closure Ig A TG).VG` by metis_tac[] >>
  fs[fagt_13_4_concrete_def, fagt_13_24_aux_U_def, egmor_comp_def, fagt_13_9_def]
QED

(* aux for 13.25-c2: j after a typing over ATG-hat is the same typing *)
Theorem fagt_13_25_c2_aux_6:
  !SIG Sd zc TG Ig A X t.
    f1325_cty SIG Sd zc TG Ig A X t ==> f1324_comp X (f1325_j zc SIG Ig A TG) t = t
Proof
  rw[fagt_13_25_c2_aux_cty_def, fagt_8_4_mor_def] >>
  Cases_on `t` >> fs[] >>
  rw[fagt_13_24_aux_comp_def, fagt_13_25_c2_aux_j_def, egmor_comp_def, egmor_id_def,
     egmor_component_equality, FUN_EQ_THM] >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >> rw[] >> metis_tac[]
QED

(* aux for 13.25-c2: the lift of a concrete clan morphism is a typing over ATG-hat *)
Theorem fagt_13_25_c2_aux_8:
  !SIG Sd zc TG Ig A G D ty.
    is_concrete_clan_morphism SIG Sd zc TG Ig A G D ty /\ f1324_ext G ty ==>
    f1325_cty SIG Sd zc TG Ig A (G,D) (atgi_lift SIG Sd zc TG Ig A G D ty)
Proof
  rpt strip_tac >> qabbrev_tac `X = (G,D)` >>
  `G = FST X /\ D = SND X` by simp[Abbr `X`] >> fs[] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST X) (SND X) ty /\ is_atgi SIG Sd zc TG Ig A` by
    fs[fagt_13_8_concrete_def, fagt_13_8_def] >>
  drule_all fagt_13_24_aux_15 >> strip_tac >>
  irule fagt_13_25_c2_aux_3 >> simp[]
QED

(* aux for 13.25-c2: the productions of P-bar are typed over ATG-hat *)
Theorem fagt_13_25_c2_aux_7:
  !SIG Sd zc TG Ig A P L Kg R l r tLb tKb tRb NACb.
    ((L,Kg,R,l,r),(tLb,tKb,tRb),NACb) IN f1324_Pbar SIG Sd zc TG Ig A P ==>
    f1325_cprod SIG Sd zc TG Ig A ((L,Kg,R,l,r),(tLb,tKb,tRb),NACb)
Proof
  rpt strip_tac >>
  drule fagt_13_24_aux_21 >> strip_tac >>
  drule fagt_13_24_aux_22 >> strip_tac >>
  PairCases_on `L` >> PairCases_on `Kg` >> PairCases_on `R` >> fs[] >>
  rw[fagt_13_25_c2_aux_cprod_def] >> irule fagt_13_25_c2_aux_8 >> metis_tac[]
QED

(* aux for 13.25-c2: between typings over ATG-hat, a step of GG-bar' is a step of GG-bar *)
Theorem fagt_13_25_c2_aux_10:
  !SIG Sd zc TG Ig A Mp Pc G tG H tH.
    is_atgi SIG Sd zc TG Ig A /\
    f1325_cty SIG Sd zc TG Ig A G tG /\ f1325_cty SIG Sd zc TG Ig A H tH ==>
    (f1325_cstep SIG Sd zc TG Ig A Mp Pc (G,tG) (H,tH) <=>
     atgi_bar_step SIG Sd zc TG Ig Mp Pc (G,tG) (H,tH))
Proof
  rpt strip_tac >>
  `f1324_bty SIG Sd zc TG Ig G tG /\ f1324_bty SIG Sd zc TG Ig H tH` by
    metis_tac[fagt_13_25_c2_aux_4] >>
  simp[fagt_13_25_c2_aux_cstep_def, fagt_13_24_aux_bstep_def]
QED

(* aux for 13.25-c2: from a typing over ATG-hat, derivations of GG-bar are derivations of GG-bar' *)
Theorem fagt_13_25_c2_aux_11:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_atgi SIG Sd zc TG Ig A /\ f1325_cty SIG Sd zc TG Ig A G tG ==>
    (RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) (G,tG) (H,tH) <=>
     RTC (f1325_cstep SIG Sd zc TG Ig A Mp (f1324_Pbar SIG Sd zc TG Ig A P)) (G,tG) (H,tH)) /\
    (RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) (G,tG) (H,tH) ==>
     f1325_cty SIG Sd zc TG Ig A H tH)
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y ==>
         f1325_cty SIG Sd zc TG Ig A (FST x) (SND x) ==>
         f1325_cty SIG Sd zc TG Ig A (FST y) (SND y) /\
         RTC (f1325_cstep SIG Sd zc TG Ig A Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y` by
    (ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> Cases_on `x` >> Cases_on `x'` >> simp[] >>
     ntac 2 strip_tac >>
     `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST q) (SND q) (f1324_U zc SIG (FST q) r)` by
       metis_tac[fagt_13_25_c2_aux_5] >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`q`,`r`,`q'`,`r'`]
       mp_tac fagt_13_24_aux_25 >> simp[] >> strip_tac >>
     `f1324_bty SIG Sd zc TG Ig q' r'` by
       (qpat_x_assum `atgi_bar_step _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[fagt_13_24_aux_bstep_def] >> metis_tac[]) >>
     `f1325_cty SIG Sd zc TG Ig A q' r'` by metis_tac[fagt_13_25_c2_aux_3] >>
     `f1325_cstep SIG Sd zc TG Ig A Mp (f1324_Pbar SIG Sd zc TG Ig A P) (q,r) (q',r')` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`f1324_Pbar SIG Sd zc TG Ig A P`,
                     `q`,`r`,`q'`,`r'`] mp_tac fagt_13_25_c2_aux_10 >> simp[]) >>
     fs[] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> metis_tac[]) >>
  `!x y. RTC (f1325_cstep SIG Sd zc TG Ig A Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y ==>
         RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y` by
    (ho_match_mp_tac RTC_INDUCT >> rw[] >>
     Cases_on `x` >> Cases_on `x'` >>
     `f1325_cty SIG Sd zc TG Ig A q r /\ f1325_cty SIG Sd zc TG Ig A q' r'` by
       (qpat_x_assum `f1325_cstep _ _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[fagt_13_25_c2_aux_cstep_def] >> metis_tac[]) >>
     `atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P) (q,r) (q',r')` by
       (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`f1324_Pbar SIG Sd zc TG Ig A P`,
                     `q`,`r`,`q'`,`r'`] mp_tac fagt_13_25_c2_aux_10 >> simp[]) >>
     irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> metis_tac[]) >>
  first_x_assum (qspecl_then [`(G,tG)`,`(H,tH)`] mp_tac) >>
  first_x_assum (qspecl_then [`(G,tG)`,`(H,tH)`] mp_tac) >>
  simp[] >> rpt strip_tac >> fs[] >> eq_tac >> simp[]
QED

(* aux for 13.25-c2: g o f only reads g on the carriers of f's target *)
Theorem fagt_13_25_c2_aux_12:
  !X Y f g g'.
    is_egmor X Y f /\
    (!v. v IN Y.VG ==> g.fVG v = g'.fVG v) /\ (!v. v IN Y.VD ==> g.fVD v = g'.fVD v) /\
    (!e. e IN Y.EG ==> g.fEG e = g'.fEG e) /\ (!e. e IN Y.ENA ==> g.fENA e = g'.fENA e) /\
    (!e. e IN Y.EEA ==> g.fEEA e = g'.fEEA e) ==>
    egmor_comp X g f = egmor_comp X g' f
Proof
  rw[fagt_8_1_egmor_def, egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
  rw[] >> metis_tac[]
QED

(* aux for 13.25-c2: a step of GG-hat reads the start typing only on the carriers *)
Theorem fagt_13_25_c2_aux_13:
  !SIG Sd zc TG Ig A Mp Phat G ty1 ty2 y.
    atgi_hat_step SIG Sd zc TG Ig A Mp Phat (G,ty1) y /\
    (!v. v IN (FST G).VG ==> ty1.fVG v = ty2.fVG v) /\
    (!v. v IN (FST G).VD ==> ty1.fVD v = ty2.fVD v) /\
    (!e. e IN (FST G).EG ==> ty1.fEG e = ty2.fEG e) /\
    (!e. e IN (FST G).ENA ==> ty1.fENA e = ty2.fENA e) /\
    (!e. e IN (FST G).EEA ==> ty1.fEEA e = ty2.fEEA e) ==>
    atgi_hat_step SIG Sd zc TG Ig A Mp Phat (G,ty2) y
Proof
  rpt gen_tac >> Cases_on `y` >>
  simp[fagt_13_24_aux_hstep_def, fagt_13_17_trans_def, fagt_13_17_def] >>
  strip_tac >>
  `m IN (AGraphs SIG Sd).hom L G /\ l' IN (AGraphs SIG Sd).hom D G` by
    fs[fagt_A_17_def] >>
  `is_egmor (FST L) (FST G) (FST m) /\ is_egmor (FST D) (FST G) (FST l')` by
    fs[fagt_8_6_def, fagt_8_4_mor_def] >>
  `egmor_comp (FST L) ty1 (FST m) = egmor_comp (FST L) ty2 (FST m) /\
   egmor_comp (FST D) ty1 (FST l') = egmor_comp (FST D) ty2 (FST l')` by
    (fs[fagt_8_1_egmor_def] >>
     rw[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[] >> metis_tac[]) >>
  fs[] >>
  qexistsl_tac [`L`,`K'`,`R`,`l`,`r'`,`tys`,`NAC`,`NACbar`,`m`,`D`,`k`,`l'`,`r''`,`m'`] >>
  simp[] >> rpt strip_tac >>
  Cases_on `o' IN Mp /\ o' IN (AGraphs SIG Sd).hom N G` >- (
    `is_egmor (FST N) (FST G) (FST o')` by fs[fagt_8_6_def, fagt_8_4_mor_def] >>
    `egmor_comp (FST N) ty1 (FST o') = egmor_comp (FST N) ty2 (FST o')` by
      (fs[fagt_8_1_egmor_def] >>
       rw[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >> rw[] >> metis_tac[]) >>
    pop_assum (SUBST1_TAC o SYM) >>
    qpat_x_assum `!N n o'. _ ==> _` (qspecl_then [`N`,`n`,`o'`] mp_tac) >>
    simp[]) >>
  fs[]
QED

(* "typed attributed graph grammar over ATG-hat" is stated by its parts: ATG-hat is an attributed type graph, type'_G and all typings of P' go to ATG-hat, and GG-bar' derives by f1325_cstep *)
(* Claim 13.25-c2 p280 l16 | deps: Thm 13.24, Claim 13.25-c1, Def 13.4, Def 13.6, Def 13.23, Thm 13.12, Def 13.16 | proof: own *)
Theorem fagt_13_25_c2:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    atgi_grammar SIG Sd zc TG Ig A G tyG P ==>
    ?tG' Pc.
      is_attr_type_graph SIG Sd zc (concrete_closure Ig A TG) /\
      f1325_cty SIG Sd zc TG Ig A G tG' /\
      (!q. q IN Pc ==> f1325_cprod SIG Sd zc TG Ig A q) /\
      f1324_comp G (f1325_j zc SIG Ig A TG) tG' = f1324_L SIG Sd zc TG Ig A G tyG /\
      (!H t'.
         f1325_cty SIG Sd zc TG Ig A H t' ==>
         ((H,t') IN f1325_clang SIG Sd zc TG Ig A Mp G tG' Pc <=>
          (H,f1324_comp H (f1325_j zc SIG Ig A TG) t') IN
          atgi_bar_language SIG Sd zc TG Ig Mp G (f1324_L SIG Sd zc TG Ig A G tyG)
            (f1324_Pbar SIG Sd zc TG Ig A P))) /\
      (!H tH.
         (H,tH) IN atgi_bar_language SIG Sd zc TG Ig Mp G (f1324_L SIG Sd zc TG Ig A G tyG)
           (f1324_Pbar SIG Sd zc TG Ig A P) ==>
         ?t'. f1325_cty SIG Sd zc TG Ig A H t' /\
              tH = f1324_comp H (f1325_j zc SIG Ig A TG) t') /\
      (* consequently, for typings kept extensional on the carriers (ENCODING.md point 2) *)
      (f1324_ext (FST G) tyG ==>
       !H tyH t'.
         is_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH /\ f1324_ext (FST H) tyH /\
         f1325_cty SIG Sd zc TG Ig A H t' /\
         f1324_comp H (f1325_j zc SIG Ig A TG) t' = f1324_L SIG Sd zc TG Ig A H tyH ==>
         ((H,tyH) IN atgi_language SIG Sd zc TG Ig A Mp G tyG (f1324_P P) <=>
          (H,t') IN f1325_clang SIG Sd zc TG Ig A Mp G tG' Pc))
Proof
  rpt gen_tac >> strip_tac >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG` by fs[fagt_13_23_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\ is_atgi SIG Sd zc TG Ig A` by
    fs[fagt_13_8_concrete_def, fagt_13_8_def] >>
  qabbrev_tac `bG = f1324_L SIG Sd zc TG Ig A G tyG` >>
  `f1324_bty SIG Sd zc TG Ig G bG` by metis_tac[fagt_13_24_aux_24] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) (f1324_U zc SIG (FST G) bG)` by
    metis_tac[fagt_13_25_c1_aux_start] >>
  `f1325_cty SIG Sd zc TG Ig A G bG` by metis_tac[fagt_13_25_c2_aux_3] >>
  qexistsl_tac [`bG`,`f1324_Pbar SIG Sd zc TG Ig A P`] >>
  rpt conj_tac
  >- (`INJ zc SIG.sorts UNIV` by fs[fagt_13_1_def, fagt_8_7_atg_def] >>
      metis_tac[fagt_13_25_c2_aux_2, fagt_8_7_atg_def])
  >- simp[]
  >- (simp[FORALL_PROD] >> metis_tac[fagt_13_25_c2_aux_7])
  >- metis_tac[fagt_13_25_c2_aux_6]
  >- (rpt strip_tac >>
      `f1324_comp H (f1325_j zc SIG Ig A TG) t' = t'` by metis_tac[fagt_13_25_c2_aux_6] >>
      simp[fagt_13_25_c2_aux_clang_def, fagt_13_24_aux_blang_def] >>
      metis_tac[fagt_13_25_c2_aux_11])
  >- (rpt strip_tac >> qexists_tac `tH` >>
      fs[fagt_13_24_aux_blang_def] >>
      `f1325_cty SIG Sd zc TG Ig A H tH` by metis_tac[fagt_13_25_c2_aux_11] >>
      metis_tac[fagt_13_25_c2_aux_6])
  >- (rpt strip_tac >>
      `t' = f1324_L SIG Sd zc TG Ig A H tyH` by metis_tac[fagt_13_25_c2_aux_6] >>
      `t' = atgi_lift SIG Sd zc TG Ig A (FST H) (SND H) tyH` by metis_tac[fagt_13_24_aux_24] >>
      `bG = atgi_tyG_bar SIG Sd zc TG Ig A (FST G) (SND G) tyG` by
        metis_tac[fagt_13_24_aux_24, fagt_13_24_u1_tyG_def] >>
      drule_all fagt_13_24 >> disch_then (qspec_then `Mp` strip_assume_tac) >>
      first_x_assum (qspecl_then [`H`,`tyH`] mp_tac) >> simp[] >> disch_then kall_tac >>
      simp[fagt_13_25_c2_aux_clang_def, fagt_13_24_aux_blang_def] >>
      metis_tac[fagt_13_25_c2_aux_11])
QED
