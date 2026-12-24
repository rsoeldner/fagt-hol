Theory case13_25c1

Ancestors case13_24 case13_24c case13_24b case13_24a case13_24u1 case13_23 case13_9 case13_8 agraph8_1 relation pred_set

(* aux for 13.25-c1: derivations of GG-bar keep u_ATG o t concrete *)
Theorem fagt_13_25_c1_aux_rtc:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) (f1324_U zc SIG (FST G) tG) /\
    RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) (G,tG) (H,tH) ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) (f1324_U zc SIG (FST H) tH)
Proof
  rpt strip_tac >>
  `!x y. RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y ==>
         is_concrete_clan_morphism SIG Sd zc TG Ig A (FST (FST x)) (SND (FST x))
           (f1324_U zc SIG (FST (FST x)) (SND x)) ==>
         is_concrete_clan_morphism SIG Sd zc TG Ig A (FST (FST y)) (SND (FST y))
           (f1324_U zc SIG (FST (FST y)) (SND y))` by
    (ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> Cases_on `x` >> Cases_on `x'` >> simp[] >>
     ntac 2 strip_tac >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`q`,`r`,`q'`,`r'`]
       mp_tac fagt_13_24_aux_25 >> simp[]) >>
  first_x_assum (qspecl_then [`(G,tG)`,`(H,tH)`] mp_tac) >> simp[]
QED

(* aux for 13.25-c1: the start typing of GG-bar, the lift of type_G cut down to the carriers, lies over a concrete typing *)
Theorem fagt_13_25_c1_aux_start:
  !SIG Sd zc TG Ig A (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG.
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G)
      (f1324_U zc SIG (FST G) (f1324_L SIG Sd zc TG Ig A G tyG))
Proof
  rpt strip_tac >>
  qabbrev_tac `cty = egmor_comp (FST G) tyG (egmor_id (FST G))` >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG` by fs[fagt_13_8_concrete_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) cty` by
    metis_tac[fagt_13_24_aux_23] >>
  `f1324_ext (FST G) cty` by
    rw[Abbr `cty`, fagt_13_24_aux_ext_def, egmor_comp_def, egmor_id_def] >>
  `f1324_U zc SIG (FST G) (f1324_L SIG Sd zc TG Ig A G tyG) = cty` by
    (simp[fagt_13_24_aux_L_def] >> metis_tac[fagt_13_24_aux_15]) >>
  pop_assum SUBST1_TAC >>
  irule fagt_13_24_aux_2 >> qexists_tac `tyG` >>
  rw[Abbr `cty`, egmor_comp_def, egmor_id_def]
QED

(* "type_G-bar" is the lift of type_G's extensional representative (ENCODING.md point 2); "factors through the concrete closure" is stated in its equivalent form on graph nodes *)
(* Claim 13.25-c1 p280 l14 | deps: Thm 13.24, Def 13.23, Lem 13.20, Thm 13.12, Def 13.9, Def 13.4, Def 13.8, Def 13.6 | proof: own *)
Theorem fagt_13_25_c1:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    atgi_grammar SIG Sd zc TG Ig A G tyG P /\
    (H,tH) IN atgi_bar_language SIG Sd zc TG Ig Mp G
       (f1324_L SIG Sd zc TG Ig A G tyG)
       (f1324_Pbar SIG Sd zc TG Ig A P) ==>
    !n. n IN (FST H).VG ==> (FST tH).fVG n NOTIN A
Proof
  rpt gen_tac >> strip_tac >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG` by fs[fagt_13_23_def] >>
  fs[fagt_13_24_aux_blang_def] >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) (f1324_U zc SIG (FST H) tH)` by
    (irule fagt_13_25_c1_aux_rtc >> simp[] >>
     metis_tac[fagt_13_25_c1_aux_start]) >>
  rpt strip_tac >>
  fs[fagt_13_8_concrete_def, fagt_13_24_aux_U_def, egmor_comp_def, fagt_13_9_def] >>
  metis_tac[]
QED
