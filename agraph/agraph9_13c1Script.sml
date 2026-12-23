Theory agraph9_13c1

Ancestors agraph9_12 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_7 pred_set

(* aux for 9.13-c1: an M-morphism maps V_D of its source onto V_D of its target *)
Theorem fagt_9_13_c1_aux_vd:
  !SIG Sd P Q f. is_M_attr_mor SIG Sd P Q f ==>
    IMAGE (FST f).fVD (FST P).VD = (FST Q).VD
Proof
  rw[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def] >>
  ONCE_REWRITE_TAC[EXTENSION] >> simp[IN_BIGUNION, IN_IMAGE, PULL_EXISTS] >>
  rw[] >> eq_tac >> rw[] >>
  rename1 `k IN Sd` >> `k IN SIG.sorts` by metis_tac[SUBSET_DEF] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >>
  metis_tac[]
QED

(* aux for 9.13-c1: likewise on each carrier of the data algebra *)
Theorem fagt_9_13_c1_aux_car:
  !SIG Sd P Q f s. is_M_attr_mor SIG Sd P Q f /\ s IN SIG.sorts ==>
    IMAGE (SND f s) ((SND P).carrier s) = (SND Q).carrier s
Proof
  rw[fagt_8_10_def] >> res_tac >> fs[BIJ_DEF, SURJ_DEF, EXTENSION] >> metis_tac[]
QED

(* the sequential case is the same statement with n1, r1 in place of m1, l1 *)
(* Claim 9.13-c1 p191 l42 | deps: Def 8.10, Def 9.1, Def 9.12 | proof: own *)
Theorem fagt_9_13_c1:
  !SIG Sd zc TG K1 tK1 L1 tL1 l1 m1 K2 tK2 L2 tL2 l2 m2 G tG.
    is_M_typed_mor SIG Sd zc TG K1 tK1 L1 tL1 l1 /\
    is_M_typed_mor SIG Sd zc TG K2 tK2 L2 tL2 l2 /\
    is_typed_attr_gmor SIG Sd zc TG L1 tL1 G tG m1 /\
    is_typed_attr_gmor SIG Sd zc TG L2 tL2 G tG m2 ==>
    IMAGE (FST m1).fVD (IMAGE (FST l1).fVD (FST K1).VD) =
      IMAGE (FST m1).fVD (FST L1).VD /\
    IMAGE (FST m2).fVD (IMAGE (FST l2).fVD (FST K2).VD) =
      IMAGE (FST m2).fVD (FST L2).VD /\
    IMAGE (FST m1).fVD (FST L1).VD INTER IMAGE (FST m2).fVD (FST L2).VD =
      IMAGE (FST m1).fVD (IMAGE (FST l1).fVD (FST K1).VD) INTER
      IMAGE (FST m2).fVD (IMAGE (FST l2).fVD (FST K2).VD) /\
    !s. s IN SIG.sorts ==>
      IMAGE (SND m1 s) ((SND L1).carrier s) INTER IMAGE (SND m2 s) ((SND L2).carrier s) =
      IMAGE (SND m1 s) (IMAGE (SND l1 s) ((SND K1).carrier s)) INTER
      IMAGE (SND m2 s) (IMAGE (SND l2 s) ((SND K2).carrier s))
Proof
  rw[fagt_8_10_typed_def] >>
  imp_res_tac fagt_9_13_c1_aux_vd >> imp_res_tac fagt_9_13_c1_aux_car >> simp[]
QED
