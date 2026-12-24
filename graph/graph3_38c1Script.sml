Theory graph3_38c1

Ancestors graph3_36u1 graph3_6u1 graph2_1 graph2_2 pred_set

(* aux for 3.38-c1: setTurn1 deletes and creates an edge of type 6 *)
Theorem fagt_3_38_c1_aux_1:
  g336_deletes ME_setTurn1 (G336Edge 6) /\
  g336_creates ME_setTurn1 (G336Edge 6)
Proof
  simp[ME_setTurn1_def, g336_deletes_def, g336_creates_def, st1_L_def,
       st1_R_def, st1_K_def, st1_tL_def, st1_tR_def, st1_l_def, st1_r_def] >>
  conj_tac >> qexists_tac `2` >> simp[]
QED

(* aux for 3.38-c1: no layering makes setTurn1 satisfy its layer conditions *)
Theorem fagt_3_38_c1_aux_2:
  !pl k0 NACp cl dl del.
    ~(g336_fin_graph st1_L /\ g336_fin_graph st1_K /\ g336_fin_graph st1_R /\
      (if del (pl ME_setTurn1) then g336_del_conds ME_TG pl k0 cl dl ME_setTurn1
       else g336_nondel_conds ME_TG pl (NACp ME_setTurn1) cl ME_setTurn1))
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac fagt_3_38_c1_aux_1 >> strip_tac >>
  Cases_on `del (pl ME_setTurn1)` >> fs[]
  >- (fs[g336_del_conds_def] >>
      `dl (G336Edge 6) <= pl ME_setTurn1` by metis_tac[] >>
      `cl (G336Edge 6) > pl ME_setTurn1` by metis_tac[] >>
      `cl (G336Edge 6) <= dl (G336Edge 6)` by metis_tac[] >>
      decide_tac)
  >> `g336_deletes ((st1_L,st1_tL),(st1_K,st1_tK),(st1_R,st1_tR),st1_l,st1_r) (G336Edge 6)` by fs[ME_setTurn1_def] >>
     fs[ME_setTurn1_def, g336_nondel_conds_def] >> metis_tac[]
QED

(* Claim 3.38-c1 p64 l14 | deps: Thm 3.37, Ex 3.6, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_38_c1:
  ~?pl k0 NACp cl dl del.
    fagt_3_36_u1 mutual_exclusion pl k0 NACp cl dl del
Proof
  rpt strip_tac >>
  fs[fagt_3_6_u1_def, fagt_3_36_u1_def] >>
  first_x_assum (qspecl_then [`st1_L`,`st1_tL`,`st1_K`,`st1_tK`,`st1_R`,
    `st1_tR`,`st1_l`,`st1_r`] mp_tac) >>
  impl_tac >- simp[ME_prods_def, ME_setTurn1_def] >>
  strip_tac >>
  mp_tac (Q.SPECL [`pl`,`k0`,`NACp`,`cl`,`dl`,`del`] fagt_3_38_c1_aux_2) >>
  fs[ME_setTurn1_def]
QED
