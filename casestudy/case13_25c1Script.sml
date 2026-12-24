Theory case13_25c1

Ancestors case13_24 case13_24c case13_24b case13_24a case13_24u1 case13_23 case13_9 case13_8 agraph8_1 relation pred_set

(* aux for 13.25-c1: derivations of GG-bar keep u_ATG o t concrete *)
Theorem fagt_13_25_c1_aux_rtc:
  !SIG Sd TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) (f1324_U SIG (FST G) tG) /\
    RTC (atgi_bar_step SIG Sd TG Ig Mp (f1324_Pbar SIG Sd TG Ig A P)) (G,tG) (H,tH) ==>
    is_concrete_clan_morphism SIG Sd TG Ig A (FST H) (SND H) (f1324_U SIG (FST H) tH)
Proof
  rpt strip_tac >>
  `!x y. RTC (atgi_bar_step SIG Sd TG Ig Mp (f1324_Pbar SIG Sd TG Ig A P)) x y ==>
         is_concrete_clan_morphism SIG Sd TG Ig A (FST (FST x)) (SND (FST x))
           (f1324_U SIG (FST (FST x)) (SND x)) ==>
         is_concrete_clan_morphism SIG Sd TG Ig A (FST (FST y)) (SND (FST y))
           (f1324_U SIG (FST (FST y)) (SND y))` by
    (ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> Cases_on `x` >> Cases_on `x'` >> simp[] >>
     ntac 2 strip_tac >>
     qspecl_then [`SIG`,`Sd`,`TG`,`Ig`,`A`,`Mp`,`P`,`q`,`r`,`q'`,`r'`]
       mp_tac fagt_13_24_aux_25 >> simp[]) >>
  first_x_assum (qspecl_then [`(G,tG)`,`(H,tH)`] mp_tac) >> simp[]
QED

(* "factors through the concrete closure" is stated in its equivalent form on graph nodes *)
(* Claim 13.25-c1 p280 l14 | deps: Thm 13.24, Def 13.23, Lem 13.20, Thm 13.12, Def 13.9, Def 13.4, Def 13.8, Def 13.6 | proof: own *)
Theorem fagt_13_25_c1:
  !SIG Sd TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    atgi_grammar SIG Sd TG Ig A G tyG P /\ f1324_ext (FST G) tyG /\
    (H,tH) IN atgi_bar_language SIG Sd TG Ig Mp G
       (atgi_tyG_bar SIG Sd TG Ig A (FST G) (SND G) tyG)
       (f1324_Pbar SIG Sd TG Ig A P) ==>
    !n. n IN (FST H).VG ==> (FST tH).fVG n NOTIN A
Proof
  rpt gen_tac >> strip_tac >>
  `is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG` by fs[fagt_13_23_def] >>
  `is_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG` by
    fs[fagt_13_8_concrete_def] >>
  `f1324_U SIG (FST G) (atgi_lift SIG Sd TG Ig A (FST G) (SND G) tyG) = tyG` by
    metis_tac[fagt_13_24_aux_15] >>
  fs[fagt_13_24_aux_blang_def, fagt_13_24_u1_tyG_def] >>
  `is_concrete_clan_morphism SIG Sd TG Ig A (FST H) (SND H) (f1324_U SIG (FST H) tH)` by
    (irule fagt_13_25_c1_aux_rtc >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  fs[fagt_13_8_concrete_def, fagt_13_24_aux_U_def, egmor_comp_def, fagt_13_9_def] >>
  metis_tac[]
QED
