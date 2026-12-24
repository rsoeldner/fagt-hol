Theory case13_24

Ancestors case13_24c case13_24b case13_24a case13_24u1 case13_23 case13_8 relation pred_set

(* aux for 13.24: derivations of GG-hat lift to derivations of GG-bar *)
Theorem fagt_13_24_aux_28:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG H tyH.
    is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\
    RTC (atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P)) (G,tyG) (H,tyH) ==>
    RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P))
      (G,f1324_L SIG Sd zc TG Ig A G tyG) (H,f1324_L SIG Sd zc TG Ig A H tyH)
Proof
  rpt strip_tac >>
  `!x y. RTC (atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P)) x y ==>
         is_clan_morphism SIG Sd zc TG Ig A (FST (FST x)) (SND (FST x)) (SND x) ==>
         is_clan_morphism SIG Sd zc TG Ig A (FST (FST y)) (SND (FST y)) (SND y) /\
         RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P))
           (FST x, f1324_L SIG Sd zc TG Ig A (FST x) (SND x))
           (FST y, f1324_L SIG Sd zc TG Ig A (FST y) (SND y))` by
    (ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> PairCases_on `x` >> PairCases_on `x'` >> simp[] >>
     ntac 2 strip_tac >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`(x0,x1)`,`x2`,`(x'0,x'1)`,`x'2`]
       mp_tac fagt_13_24_aux_26 >> simp[] >> strip_tac >> fs[] >>
     metis_tac[RTC_RULES]) >>
  first_x_assum (qspecl_then [`(G,tyG)`,`(H,tyH)`] mp_tac) >> simp[]
QED

(* aux for 13.24: derivations of GG-bar go down to derivations of GG-hat by u_ATG *)
Theorem fagt_13_24_aux_29:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tG H tH.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    f1324_bty SIG Sd zc TG Ig G tG /\
    is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) (f1324_U zc SIG (FST G) tG) /\
    RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) (G,tG) (H,tH) ==>
    f1324_bty SIG Sd zc TG Ig H tH /\
    RTC (atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P))
      (G,f1324_U zc SIG (FST G) tG) (H,f1324_U zc SIG (FST H) tH)
Proof
  rpt gen_tac >> strip_tac >>
  `!x y. RTC (atgi_bar_step SIG Sd zc TG Ig Mp (f1324_Pbar SIG Sd zc TG Ig A P)) x y ==>
         f1324_bty SIG Sd zc TG Ig (FST x) (SND x) /\
         is_concrete_clan_morphism SIG Sd zc TG Ig A (FST (FST x)) (SND (FST x))
           (f1324_U zc SIG (FST (FST x)) (SND x)) ==>
         f1324_bty SIG Sd zc TG Ig (FST y) (SND y) /\
         RTC (atgi_hat_step SIG Sd zc TG Ig A Mp (atgi_phat SIG Sd zc TG Ig A P))
           (FST x, f1324_U zc SIG (FST (FST x)) (SND x))
           (FST y, f1324_U zc SIG (FST (FST y)) (SND y))` by
    (ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
     rpt gen_tac >> Cases_on `x` >> Cases_on `x'` >> simp[] >>
     ntac 2 strip_tac >>
     qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`q`,`r`,`q'`,`r'`]
       mp_tac fagt_13_24_aux_25 >> simp[] >> strip_tac >>
     `f1324_bty SIG Sd zc TG Ig q' r'` by
       (qpat_x_assum `atgi_bar_step _ _ _ _ _ _ _ _ _` mp_tac >>
        simp[fagt_13_24_aux_bstep_def] >> metis_tac[]) >>
     fs[] >> metis_tac[RTC_RULES]) >>
  first_x_assum (qspecl_then [`(G,tG)`,`(H,tH)`] mp_tac) >> simp[]
QED

(* Thm 13.24 p279 l36 | deps: Constr 13.24-u1, Thm 13.22, Thm 13.12, Def 13.23, Def 13.16, Def 13.17, Def 13.18, Def 13.4, Def 13.9, Def 9.4, Def 12.5, Def 8.8, Lem 13.20 | proof: book *)
Theorem fagt_13_24:
  !SIG Sd zc TG Ig A Mp P
     (G : ('eea,'eg,'ena,'vd,'vg) egraph # ('vd,'o,'s) alg) tyG.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
    atgi_grammar SIG Sd zc TG Ig A G tyG P /\ f1324_ext (FST G) tyG ==>
    (* 1 *)
    atgi_language SIG Sd zc TG Ig A Mp G tyG (f1324_P P) =
    atgi_hat_language SIG Sd zc TG Ig A Mp G tyG (atgi_phat SIG Sd zc TG Ig A P) /\
    (* 2 *)
    (!H tyH.
       is_clan_morphism SIG Sd zc TG Ig A (FST H) (SND H) tyH /\ f1324_ext (FST H) tyH ==>
       ((H,tyH) IN atgi_language SIG Sd zc TG Ig A Mp G tyG (f1324_P P) <=>
        (H,atgi_lift SIG Sd zc TG Ig A (FST H) (SND H) tyH) IN
        atgi_bar_language SIG Sd zc TG Ig Mp G
          (atgi_tyG_bar SIG Sd zc TG Ig A (FST G) (SND G) tyG)
          (f1324_Pbar SIG Sd zc TG Ig A P))) /\
    (!H tH.
       (H,tH) IN atgi_bar_language SIG Sd zc TG Ig Mp G
          (atgi_tyG_bar SIG Sd zc TG Ig A (FST G) (SND G) tyG)
          (f1324_Pbar SIG Sd zc TG Ig A P) ==>
       (H,f1324_U zc SIG (FST H) tH) IN atgi_language SIG Sd zc TG Ig A Mp G tyG (f1324_P P) /\
       atgi_lift SIG Sd zc TG Ig A (FST H) (SND H) (f1324_U zc SIG (FST H) tH) = tH)
Proof
  rpt gen_tac >> strip_tac >>
  (* 1, 2 *)
  drule_all fagt_13_24_1 >>
  disch_then (qspec_then `Mp` assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  pop_assum SUBST1_TAC >>
  `is_concrete_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG` by fs[fagt_13_23_def] >>
  `is_clan_morphism SIG Sd zc TG Ig A (FST G) (SND G) tyG /\ is_atgi SIG Sd zc TG Ig A` by
    fs[fagt_13_8_concrete_def, fagt_13_8_def] >>
  qabbrev_tac `bG = atgi_lift SIG Sd zc TG Ig A (FST G) (SND G) tyG` >>
  `f1324_bty SIG Sd zc TG Ig G bG /\ f1324_U zc SIG (FST G) bG = tyG` by
    metis_tac[fagt_13_24_aux_15] >>
  `f1324_L SIG Sd zc TG Ig A G tyG = bG` by metis_tac[fagt_13_24_aux_24] >>
  simp[fagt_13_24_aux_hlang_def, fagt_13_24_aux_blang_def, fagt_13_24_u1_tyG_def] >>
  conj_tac
  >- (rpt strip_tac >> eq_tac >> strip_tac
      (* 3, 4, 7 *)
      >- (drule_all fagt_13_24_aux_28 >> metis_tac[fagt_13_24_aux_24])
      (* 5, 6, 7 *)
      >- (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`G`,`bG`,`H`,
                       `atgi_lift SIG Sd zc TG Ig A (FST H) (SND H) tyH`]
            mp_tac fagt_13_24_aux_29 >>
          asm_rewrite_tac[] >> metis_tac[fagt_13_24_aux_15]))
  >- (rpt gen_tac >> strip_tac >>
      qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`Ig`,`A`,`Mp`,`P`,`G`,`bG`,`H`,`tH`]
        mp_tac fagt_13_24_aux_29 >>
      asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
      irule fagt_13_24_aux_14 >> asm_rewrite_tac[])
QED
