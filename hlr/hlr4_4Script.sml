Theory hlr4_4

Ancestors hlr4_1 hlr4_1b catA_1b graph2_1 graph2_2 graph2_2b graph2_3 catA_1 relation pred_set cardinal list

Definition ex44_A_def:
  ex44_A = {0n; 1}
End

Definition ex44_B_def:
  ex44_B = {0}
End

Definition ex44_C_def:
  ex44_C = {0}
End

Definition ex44_D_def:
  ex44_D = {0}
End

Definition ex44_Ap_def:
  ex44_Ap = {0; 1; 2; 3}
End

Definition ex44_Bp_def:
  ex44_Bp = {0; 1}
End

Definition ex44_Cp_def:
  ex44_Cp = {0; 1}
End

Definition ex44_Dp_def:
  ex44_Dp = {0}
End

Definition ex44_m_def:
  ex44_m = \x. if x IN ex44_A then 0 else ARB
End

Definition ex44_f_def:
  ex44_f = \x. if x IN ex44_A then 0 else ARB
End

Definition ex44_n_def:
  ex44_n = \x. if x IN ex44_C then 0 else ARB
End

Definition ex44_g_def:
  ex44_g = \x. if x IN ex44_B then 0 else ARB
End

Definition ex44_a_def:
  ex44_a = \x. if x IN ex44_Ap then (if x = 1 \/ x = 2 then 1 else 0) else ARB
End

Definition ex44_b_def:
  ex44_b = \x. if x IN ex44_Bp then 0 else ARB
End

Definition ex44_c_def:
  ex44_c = \x. if x IN ex44_Cp then 0 else ARB
End

Definition ex44_d_def:
  ex44_d = \x. if x IN ex44_Dp then 0 else ARB
End

Definition ex44_mp_def:
  ex44_mp = \x. if x IN ex44_Ap then (if x = 1 \/ x = 3 then 1 else 0) else ARB
End

Definition ex44_fp_def:
  ex44_fp = \x. if x IN ex44_Ap then (if x = 2 \/ x = 3 then 1 else 0) else ARB
End

Definition ex44_np_def:
  ex44_np = \x. if x IN ex44_Cp then 0 else ARB
End

Definition ex44_gp_def:
  ex44_gp = \x. if x IN ex44_Bp then 0 else ARB
End

Theorem ex44_po_bot:
  is_pushout Sets (ex44_A,ex44_B,ex44_C,ex44_D) (ex44_m,ex44_f) (ex44_n,ex44_g)
Proof
  rw[fagt_2_16_def, Sets_def, fagt_4_2_aux_hom,
     ex44_A_def, ex44_B_def, ex44_C_def, ex44_D_def,
     ex44_m_def, ex44_f_def, ex44_n_def, ex44_g_def] >> metis_tac[]
QED

Theorem ex44_po_top:
  is_pushout Sets (ex44_Ap,ex44_Bp,ex44_Cp,ex44_Dp) (ex44_mp,ex44_fp) (ex44_np,ex44_gp)
Proof
  rw[fagt_2_16_def, Sets_def, fagt_4_2_aux_hom,
     ex44_Ap_def, ex44_Bp_def, ex44_Cp_def, ex44_Dp_def,
     ex44_mp_def, ex44_fp_def, ex44_np_def, ex44_gp_def] >>
  `k 0 = h 0` by
    (qpat_assum `(λx. if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then k (if x = 2 ∨ x = 3 then 1 else 0) else ARB) = _`
       (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (AP_THM th ``0``)))) >>
  `k 0 = h 1` by
    (qpat_assum `(λx. if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then k (if x = 2 ∨ x = 3 then 1 else 0) else ARB) = _`
       (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (AP_THM th ``1``)))) >>
  `k 1 = h 0` by
    (qpat_assum `(λx. if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then k (if x = 2 ∨ x = 3 then 1 else 0) else ARB) = _`
       (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (AP_THM th ``2``)))) >>
  `k 1 = h 1` by
    (qpat_assum `(λx. if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then k (if x = 2 ∨ x = 3 then 1 else 0) else ARB) = _`
       (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (AP_THM th ``3``)))) >>
  rw[EXISTS_UNIQUE_DEF]
  >- (qexists_tac `\u. if u = 0 then h 0 else ARB` >> rw[] >> metis_tac[])
  >- (`x 0 = y 0` by
        (qpat_assum `(λx'. if x' = 0 ∨ x' = 1 then x 0 else ARB) = _`
           (fn th => ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (AP_THM th ``0``)))) >>
      rw[FUN_EQ_THM] >> rpt strip_tac >> Cases_on `x' = 0` >> fs[] >> metis_tac[])
QED

Theorem ex44_comms:
  Sets.comp ex44_Ap ex44_A ex44_C ex44_f ex44_a =
    Sets.comp ex44_Ap ex44_Cp ex44_C ex44_c ex44_fp /\
  Sets.comp ex44_Ap ex44_A ex44_B ex44_m ex44_a =
    Sets.comp ex44_Ap ex44_Bp ex44_B ex44_b ex44_mp /\
  Sets.comp ex44_Ap ex44_Bp ex44_Dp ex44_gp ex44_mp =
    Sets.comp ex44_Ap ex44_Cp ex44_Dp ex44_np ex44_fp /\
  Sets.comp ex44_Cp ex44_Dp ex44_D ex44_d ex44_np =
    Sets.comp ex44_Cp ex44_C ex44_D ex44_n ex44_c /\
  Sets.comp ex44_Bp ex44_Dp ex44_D ex44_d ex44_gp =
    Sets.comp ex44_Bp ex44_B ex44_D ex44_g ex44_b /\
  Sets.comp ex44_A ex44_B ex44_D ex44_g ex44_m =
    Sets.comp ex44_A ex44_C ex44_D ex44_n ex44_f
Proof
  rw[ex44_A_def,ex44_B_def,ex44_C_def,ex44_D_def,
     ex44_Ap_def,ex44_Bp_def,ex44_Cp_def,ex44_Dp_def,
     ex44_m_def,ex44_f_def,ex44_n_def,ex44_g_def,
     ex44_a_def,ex44_b_def,ex44_c_def,ex44_d_def,
     ex44_mp_def,ex44_fp_def,ex44_np_def,ex44_gp_def,
     Sets_def, fagt_4_2_aux_comp]
QED

Theorem ex44_pb_left:
  is_pullback Sets (ex44_Ap,ex44_Cp,ex44_A,ex44_C) (ex44_f,ex44_c) (ex44_fp,ex44_a)
Proof
  irule fagt_4_2_aux_pb_mk >>
  rw[fagt_4_2_aux_hom, Sets_def, ex44_Ap_def, ex44_Cp_def, ex44_A_def,
     ex44_C_def, ex44_f_def, ex44_c_def, ex44_fp_def, ex44_a_def]
  >- rw[EXISTS_UNIQUE_DEF]
  >- rw[EXISTS_UNIQUE_DEF]
  >- rw[EXISTS_UNIQUE_DEF]
  >- rw[EXISTS_UNIQUE_DEF]
QED

Theorem ex44_pb_right:
  is_pullback Sets (ex44_Ap,ex44_Bp,ex44_A,ex44_B) (ex44_m,ex44_b) (ex44_mp,ex44_a)
Proof
  irule fagt_4_2_aux_pb_mk >>
  rw[fagt_4_2_aux_hom, Sets_def, ex44_Ap_def, ex44_Bp_def, ex44_A_def,
     ex44_B_def, ex44_m_def, ex44_b_def, ex44_mp_def, ex44_a_def] >>
  SIMP_TAC bool_ss [EXISTS_UNIQUE_ALT]
  >- (qexists_tac `0` >> rw[ex44_Ap_def,ex44_mp_def,ex44_a_def])
  >- (qexists_tac `3` >> rw[ex44_Ap_def,ex44_mp_def,ex44_a_def])
  >- (qexists_tac `2` >> rw[ex44_Ap_def,ex44_mp_def,ex44_a_def])
  >- (qexists_tac `1` >> rw[ex44_Ap_def,ex44_mp_def,ex44_a_def])
QED

Theorem ex44_not_pb_left:
  ~ is_pullback Sets (ex44_Cp,ex44_Dp,ex44_C,ex44_D) (ex44_n,ex44_d) (ex44_np,ex44_c)
Proof
  strip_tac >>
  `!b c. b IN ex44_Dp ∧ c IN ex44_C ∧ ex44_d b = ex44_n c ⇒
     ?!a. a IN ex44_Cp ∧ ex44_np a = b ∧ ex44_c a = c` by
    metis_tac[fagt_4_2_aux_pb] >>
  qpat_assum `!b c. b IN ex44_Dp ∧ c IN ex44_C ∧ ex44_d b = ex44_n c ⇒
     ?!a. a IN ex44_Cp ∧ ex44_np a = b ∧ ex44_c a = c`
    (qspecl_then [`0`,`0`] mp_tac) >>
  impl_tac >- rw[ex44_Dp_def,ex44_C_def,ex44_d_def,ex44_n_def] >>
  rw[EXISTS_UNIQUE_DEF] >> rw[ex44_Cp_def,ex44_np_def,ex44_c_def]
QED

Theorem ex44_not_pb_right:
  ~ is_pullback Sets (ex44_Bp,ex44_Dp,ex44_B,ex44_D) (ex44_g,ex44_d) (ex44_gp,ex44_b)
Proof
  strip_tac >>
  `!b c. b IN ex44_Dp ∧ c IN ex44_B ∧ ex44_d b = ex44_g c ⇒
     ?!a. a IN ex44_Bp ∧ ex44_gp a = b ∧ ex44_b a = c` by
    metis_tac[fagt_4_2_aux_pb] >>
  qpat_assum `!b c. b IN ex44_Dp ∧ c IN ex44_B ∧ ex44_d b = ex44_g c ⇒
     ?!a. a IN ex44_Bp ∧ ex44_gp a = b ∧ ex44_b a = c`
    (qspecl_then [`0`,`0`] mp_tac) >>
  impl_tac >- rw[ex44_Dp_def,ex44_B_def,ex44_d_def,ex44_g_def] >>
  rw[EXISTS_UNIQUE_DEF] >> rw[ex44_Bp_def,ex44_gp_def,ex44_b_def]
QED

Theorem ex44_not_vk:
  ~ is_van_kampen_square Sets ex44_A ex44_B ex44_C ex44_D ex44_m ex44_f ex44_g ex44_n
Proof
  strip_tac >>
  `ex44_Ap IN Sets.obj ∧ ex44_Bp IN Sets.obj ∧ ex44_Cp IN Sets.obj ∧
   ex44_Dp IN Sets.obj ∧ ex44_a IN Sets.hom ex44_Ap ex44_A ∧
   ex44_b IN Sets.hom ex44_Bp ex44_B ∧ ex44_c IN Sets.hom ex44_Cp ex44_C ∧
   ex44_d IN Sets.hom ex44_Dp ex44_D ∧ ex44_mp IN Sets.hom ex44_Ap ex44_Bp ∧
   ex44_fp IN Sets.hom ex44_Ap ex44_Cp ∧ ex44_gp IN Sets.hom ex44_Bp ex44_Dp ∧
   ex44_np IN Sets.hom ex44_Cp ex44_Dp` by
    rw[Sets_def, fagt_4_2_aux_hom, ex44_A_def, ex44_B_def, ex44_C_def,
       ex44_D_def, ex44_Ap_def, ex44_Bp_def, ex44_Cp_def, ex44_Dp_def,
       ex44_m_def, ex44_f_def, ex44_n_def, ex44_g_def, ex44_a_def,
       ex44_b_def, ex44_c_def, ex44_d_def, ex44_mp_def, ex44_fp_def,
       ex44_np_def, ex44_gp_def] >>
  qpat_x_assum `is_van_kampen_square Sets ex44_A ex44_B ex44_C ex44_D ex44_m ex44_f ex44_g ex44_n`
    (fn th => assume_tac (REWRITE_RULE [fagt_4_1_def] th)) >>
  pop_assum strip_assume_tac >>
  `is_pushout Sets (ex44_Ap,ex44_Bp,ex44_Cp,ex44_Dp) (ex44_mp,ex44_fp) (ex44_np,ex44_gp) ⇔
   (is_pullback Sets (ex44_Cp,ex44_Dp,ex44_C,ex44_D) (ex44_n,ex44_d) (ex44_np,ex44_c) ∧
    is_pullback Sets (ex44_Bp,ex44_Dp,ex44_B,ex44_D) (ex44_g,ex44_d) (ex44_gp,ex44_b))` by
    metis_tac[ex44_comms, ex44_pb_left, ex44_pb_right] >>
  metis_tac[ex44_po_top, ex44_not_pb_left, ex44_not_pb_right]
QED

(* Claim 4.4-c2 p84 l9 | deps: Def 4.1, Fact 2.17, Fact 2.23 | proof: book *)
Theorem fagt_4_4_c2:
  is_pushout Sets (ex44_A,ex44_B,ex44_C,ex44_D) (ex44_m,ex44_f) (ex44_n,ex44_g) /\
  is_pushout Sets (ex44_Ap,ex44_Bp,ex44_Cp,ex44_Dp) (ex44_mp,ex44_fp) (ex44_np,ex44_gp) /\
  Sets.comp ex44_Ap ex44_A ex44_C ex44_f ex44_a =
    Sets.comp ex44_Ap ex44_Cp ex44_C ex44_c ex44_fp /\
  Sets.comp ex44_Ap ex44_A ex44_B ex44_m ex44_a =
    Sets.comp ex44_Ap ex44_Bp ex44_B ex44_b ex44_mp /\
  Sets.comp ex44_Ap ex44_Bp ex44_Dp ex44_gp ex44_mp =
    Sets.comp ex44_Ap ex44_Cp ex44_Dp ex44_np ex44_fp /\
  Sets.comp ex44_Cp ex44_Dp ex44_D ex44_d ex44_np =
    Sets.comp ex44_Cp ex44_C ex44_D ex44_n ex44_c /\
  Sets.comp ex44_Bp ex44_Dp ex44_D ex44_d ex44_gp =
    Sets.comp ex44_Bp ex44_B ex44_D ex44_g ex44_b /\
  Sets.comp ex44_A ex44_B ex44_D ex44_g ex44_m =
    Sets.comp ex44_A ex44_C ex44_D ex44_n ex44_f /\
  is_pullback Sets (ex44_Ap,ex44_Cp,ex44_A,ex44_C) (ex44_f,ex44_c) (ex44_fp,ex44_a) /\
  is_pullback Sets (ex44_Ap,ex44_Bp,ex44_A,ex44_B) (ex44_m,ex44_b) (ex44_mp,ex44_a) /\
  ~ is_pullback Sets (ex44_Cp,ex44_Dp,ex44_C,ex44_D) (ex44_n,ex44_d) (ex44_np,ex44_c) /\
  ~ is_pullback Sets (ex44_Bp,ex44_Dp,ex44_B,ex44_D) (ex44_g,ex44_d) (ex44_gp,ex44_b) /\
  ~ is_van_kampen_square Sets ex44_A ex44_B ex44_C ex44_D ex44_m ex44_f ex44_g ex44_n
Proof
  metis_tac[ex44_po_bot, ex44_po_top, ex44_comms, ex44_pb_left, ex44_pb_right,
            ex44_not_pb_left, ex44_not_pb_right, ex44_not_vk]
QED

(* Def 4.5 p84 l33 | deps: Def 4.1, Def A.12, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_5_def:
  is_adhesive_category C <=>
    (!A B Cc m f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\
       (mono C A B m \/ mono C A Cc f) ==>
       ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B Cc D m f g n.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
       (mono C A B m \/ mono C A Cc f) ==>
       is_van_kampen_square C A B Cc D m f g n)
End

(* Def 4.9 p86 l32 | deps: Def 4.1, Def A.12, Def A.17, Def A.22, Rem 4.10-u1 | proof: book *)
Definition fagt_4_9_def:
  is_adhesive_hlr_category C M <=>
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
       mono C A B f) /\
    (!A B A' B' f i j.
       A IN C.obj /\ B IN C.obj /\ A' IN C.obj /\ B' IN C.obj /\
       f IN C.hom A B /\ f IN M /\
       iso C A' A i /\ iso C B B' j ==>
       C.comp A' B B' j (C.comp A' A B f i) IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
       C.comp A B Cc g f IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\
       C.comp A B Cc g f IN M /\ g IN M ==>
       f IN M) /\
    (!A B Cc m f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\
       (m IN M \/ f IN M) ==>
       ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D /\
       (f IN M \/ g IN M) ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B Cc D m f n g.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
       (m IN M \/ f IN M) ==>
       (m IN M ==> n IN M) /\ (f IN M ==> g IN M)) /\
    (!A B Cc D f g f' g'.
       is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
       (f IN M \/ g IN M) ==>
       (f IN M ==> f' IN M) /\ (g IN M ==> g' IN M)) /\
    (!A B Cc D m f g n.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
       (m IN M \/ f IN M) ==>
       is_van_kampen_square C A B Cc D m f g n)
End
