Theory graph3_35c2l

Ancestors graph3_35c2k graph3_35c2j graph3_35c2i graph3_35c2h graph3_35c2g graph3_35c2f graph3_35c2e graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_32 graph3_31 graph3_6u1 graph3_2 graph2_2 pred_set relation

(* aux for 3.35-c2: a direct step keeps the eight states *)
Theorem fagt_3_35_c2_aux_inv_direct:
  c2_st XX /\ tgt_direct ME_TG ME_prods XX HH ==> c2_st HH
Proof
  strip_tac >>
  qpat_x_assum `c2_st XX` (strip_assume_tac o REWRITE_RULE [c2_st_def]) >>
  `?j. iso (GraphsTG ME_TG) YY XX j` by metis_tac[fagt_3_32_aux_iso_sym] >>
  `tgt_direct ME_TG ME_prods YY HH` by metis_tac[fagt_3_32_aux_tiso_step] >>
  fs[c2_states_def] >> rpt BasicProvers.VAR_EQ_TAC >>
  metis_tac[fagt_3_35_c2_aux_cl_0, fagt_3_35_c2_aux_cl_1, fagt_3_35_c2_aux_cl_2,
            fagt_3_35_c2_aux_cl_3, fagt_3_35_c2_aux_cl_4, fagt_3_35_c2_aux_cl_5,
            fagt_3_35_c2_aux_cl_6, fagt_3_35_c2_aux_cl_7]
QED

(* aux for 3.35-c2: an isomorphism keeps the eight states *)
Theorem fagt_3_35_c2_aux_inv_iso:
  c2_st XX /\ iso (GraphsTG ME_TG) XX HH i ==> c2_st HH
Proof
  rw[c2_st_def] >>
  `?j. iso (GraphsTG ME_TG) HH XX j` by metis_tac[fagt_3_32_aux_iso_sym] >>
  metis_tac[fagt_3_31_aux_iso_trans, fagt_2_12_c3]
QED

(* aux for 3.35-c2: every graph derivable from S is, up to isomorphism, one of the eight states *)
Theorem fagt_3_35_c2_aux_reach:
  !XX. tgt_star ME_TG ME_prods (sf_S,sf_tS) XX ==> c2_st XX
Proof
  `!X Y. RTC (\G1 H1. tgt_direct ME_TG ME_prods G1 H1 \/
                      ?i. iso (GraphsTG ME_TG) G1 H1 i) X Y ==> c2_st X ==> c2_st Y` by
    (ho_match_mp_tac RTC_INDUCT >> rw[] >>
     metis_tac[fagt_3_35_c2_aux_inv_direct, fagt_3_35_c2_aux_inv_iso]) >>
  rw[tgt_star_def] >> first_x_assum irule >>
  qexists_tac `(sf_S,sf_tS)` >> simp[] >>
  irule fagt_3_35_c2_aux_st_0 >> irule fagt_3_31_aux_iso_refl >>
  simp[fagt_2_12_c3, GraphsTG_def, fagt_3_6_u1_aux_S_typed] >>
  metis_tac[fagt_3_35_c2_aux_s1_wf]
QED

(* aux for 3.35-c2: one direct step is a derivation *)
Theorem fagt_3_35_c2_aux_step_star:
  tdpo_step ME_TG L tL K0 tK R tR l r G tG m D tD k f H tH n g /\
  ((L,tL),(K0,tK),(R,tR),l,r) IN ME_prods /\ tgt_star ME_TG ME_prods (H,tH) ZZ ==>
  tgt_star ME_TG ME_prods (G,tG) ZZ
Proof
  rw[tgt_star_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `(H,tH)` >> simp[tgt_direct_def] >> metis_tac[]
QED

(* aux for 3.35-c2: S is derivable from each of the eight states *)
Theorem fagt_3_35_c2_aux_back0:
  !YY. YY IN c2_states ==> tgt_star ME_TG ME_prods YY (sf_S,sf_tS)
Proof
  `ME_setFlag IN ME_prods /\ ME_setTurn1 IN ME_prods /\ ME_setTurn2 IN ME_prods /\
   ME_enter IN ME_prods /\ ME_exit IN ME_prods` by simp[ME_prods_def] >>
  fs[ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  `tgt_star ME_TG ME_prods (sf_S,sf_tS) (sf_S,sf_tS)` by simp[tgt_star_def] >>
  `tgt_star ME_TG ME_prods (c2_A,c2_tG) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s4_step] >>
  `tgt_star ME_TG ME_prods (c2_A,c2_tE) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s3_step] >>
  `tgt_star ME_TG ME_prods (c2_A,c2_tA) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s2_step] >>
  `tgt_star ME_TG ME_prods (c2_B,c2_tB) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s8_step] >>
  `tgt_star ME_TG ME_prods (c2_C,c2_tC7) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s13_step] >>
  `tgt_star ME_TG ME_prods (c2_C,c2_tC5) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s11_step] >>
  `tgt_star ME_TG ME_prods (c2_C,c2_tC) (sf_S,sf_tS)` by
    metis_tac[fagt_3_35_c2_aux_step_star, fagt_3_35_c2_aux_s9_step] >>
  rw[c2_states_def] >> asm_rewrite_tac[]
QED

(* aux for 3.35-c2: S is derivable from every graph derivable from S *)
Theorem fagt_3_35_c2_aux_back:
  !XX. tgt_star ME_TG ME_prods (sf_S,sf_tS) XX ==>
       tgt_star ME_TG ME_prods XX (sf_S,sf_tS)
Proof
  rpt strip_tac >> imp_res_tac fagt_3_35_c2_aux_reach >>
  fs[c2_st_def] >> imp_res_tac fagt_3_35_c2_aux_back0 >>
  fs[tgt_star_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
  qexists_tac `YY` >> simp[] >> metis_tac[]
QED

(* aux for 3.35-c2: part (b), confluence and local confluence on the graphs derivable from S *)
Theorem fagt_3_35_c2_aux_conf:
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_star ME_TG ME_prods XX HH1 /\ tgt_star ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY) /\
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_direct ME_TG ME_prods XX HH1 /\ tgt_direct ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY)
Proof
  MATCH_MP_TAC fagt_3_35_c2_aux_red >> ACCEPT_TAC fagt_3_35_c2_aux_back
QED
