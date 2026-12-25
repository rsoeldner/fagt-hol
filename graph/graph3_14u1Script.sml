Theory graph3_14u1

Ancestors graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 pred_set

(* Constr 3.14-u1 p47 l21 | deps: Fact 3.13, Constr 3.6-u1 | proof: book *)
Definition fagt_3_14_u1_def:
  fagt_3_14_u1 =
    ((sf_S,sf_tS), sf_m, (sf_D,sf_tD), sf_k, sf_f, (sf_H,sf_tH), sf_n, sf_g)
End

(* aux for 3.14-u1: the edge images of the match and comatch *)
Theorem fagt_3_14_u1_aux_img:
  IMAGE sf_m.fE sf_L.E = {2n; 3n} /\ IMAGE sf_n.fE sf_R.E = {2n; 3n; 6n; 7n}
Proof
  PURE_REWRITE_TAC [sf_m_def, sf_L_def, sf_n_def, sf_R_def] >>
  SIMP_TAC (srw_ss()) [IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.14-u1: D is S without the two matched loops, and keeps all nodes *)
Theorem fagt_3_14_u1_aux_D:
  sf_D.V = sf_S.V /\
  sf_D.E = sf_S.E DIFF IMAGE sf_m.fE sf_L.E /\
  IMAGE sf_m.fE sf_L.E = {2n; 3n} /\
  (!e. e IN {2n; 3n} ==> sf_S.s e = sf_m.fV 0 /\ sf_S.t e = sf_m.fV 0) /\
  (!e. e IN sf_D.E ==> sf_D.s e = sf_S.s e /\ sf_D.t e = sf_S.t e)
Proof
  REWRITE_TAC [fagt_3_14_u1_aux_img] >>
  PURE_REWRITE_TAC [sf_D_def, sf_S_def, sf_m_def, sf_L_def] >>
  SIMP_TAC (srw_ss()) [IMAGE_INSERT, IMAGE_EMPTY, EXTENSION, IN_INSERT,
                       NOT_IN_EMPTY, IN_DIFF] >>
  rw[] >> rw[] >> metis_tac[]
QED

(* aux for 3.14-u1: G1 is D plus the two new loops at the process node, the flag node and its edges *)
Theorem fagt_3_14_u1_aux_H:
  sf_H.V = sf_D.V UNION {sf_n.fV 1} /\ sf_n.fV 1 NOTIN sf_D.V /\
  sf_H.E = sf_D.E UNION IMAGE sf_n.fE sf_R.E /\
  DISJOINT sf_D.E (IMAGE sf_n.fE sf_R.E) /\
  IMAGE sf_n.fE sf_R.E = {2n; 3n; 6n; 7n} /\
  (!e. e IN {2n; 3n} ==> sf_H.s e = sf_m.fV 0 /\ sf_H.t e = sf_m.fV 0) /\
  sf_H.s 6 = sf_m.fV 0 /\ sf_H.t 6 = sf_n.fV 1 /\
  sf_H.s 7 = sf_n.fV 1 /\ sf_H.t 7 = sf_m.fV 1 /\
  sf_tH.fV (sf_n.fV 1) = sf_tR.fV 1 /\
  (!e. e IN sf_R.E ==> sf_tH.fE (sf_n.fE e) = sf_tR.fE e) /\
  (!e. e IN sf_D.E ==> sf_H.s e = sf_D.s e /\ sf_H.t e = sf_D.t e)
Proof
  REWRITE_TAC [fagt_3_14_u1_aux_img] >>
  PURE_REWRITE_TAC [sf_D_def, sf_S_def, sf_H_def, sf_n_def, sf_R_def, sf_m_def,
                    sf_tH_def, sf_tR_def] >>
  SIMP_TAC (srw_ss()) [IMAGE_INSERT, IMAGE_EMPTY, EXTENSION, IN_INSERT,
                       NOT_IN_EMPTY, IN_UNION, DISJOINT_DEF, IN_INTER] >>
  rw[] >> rw[] >> metis_tac[]
QED

(* Constr 3.14-u1 p47 l21 | deps: Fact 3.13, Constr 3.6-u1 | proof: book *)
Theorem fagt_3_14_u1_po:
  tdpo_step ME_TG sf_L sf_tL sf_K sf_tK sf_R sf_tR sf_l sf_r sf_S sf_tS sf_m
            sf_D sf_tD sf_k sf_f sf_H sf_tH sf_n sf_g /\
  is_pushout (GraphsTG ME_TG) ((sf_K,sf_tK),(sf_L,sf_tL),(sf_D,sf_tD),(sf_S,sf_tS))
    (sf_l,sf_k) (sf_f,sf_m) /\
  is_pushout (GraphsTG ME_TG) ((sf_K,sf_tK),(sf_R,sf_tR),(sf_D,sf_tD),(sf_H,sf_tH))
    (sf_r,sf_k) (sf_g,sf_n)
Proof
  assume_tac fagt_3_6_c3 >> fs[tdpo_step_def]
QED
