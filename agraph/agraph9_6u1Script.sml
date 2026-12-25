Theory agraph9_6u1

Ancestors agraph9_6u1a agraph9_4 agraph9_1 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 algB_15 algB_1 catA_1 alist list pred_set

(* aux for 9.6-u1: the variable n of sort nat *)
Definition mm_vn_def:
  mm_vn = MM_tm (TVar DS_nat MV_n)
End

(* aux for 9.6-u1: the variable x of sort nat *)
Definition mm_vx_def:
  mm_vx = MM_tm (TVar DS_nat MV_x)
End

(* aux for 9.6-u1: the variable y of sort nat *)
Definition mm_vy_def:
  mm_vy = MM_tm (TVar DS_nat MV_y)
End

(* aux for 9.6-u1: the variable m of sort string *)
Definition mm_vm_def:
  mm_vm = MM_tm (TVar DS_string MV_m)
End

(* aux for 9.6-u1: the variable p of sort string *)
Definition mm_vp_def:
  mm_vp = MM_tm (TVar DS_string MV_p)
End

(* aux for 9.6-u1: the variable ptype of sort string *)
Definition mm_vptype_def:
  mm_vptype = MM_tm (TVar DS_string MV_ptype)
End

(* aux for 9.6-u1: the variable k of sort pDK *)
Definition mm_vk_def:
  mm_vk = MM_tm (TVar DS_pDK MV_k)
End

(* aux for 9.6-u1: the term zero *)
Definition mm_zero_def:
  mm_zero = MM_tm (TConst DS_nat DS_zero)
End

(* aux for 9.6-u1: the term n+1 = add(n, succ(zero)) *)
Definition mm_n1_def:
  mm_n1 = MM_tm (TOp DS_nat DS_add [TVar DS_nat MV_n; TOp DS_nat DS_succ [TConst DS_nat DS_zero]])
End

(* aux for 9.6-u1: the terms used lie in the carriers of mm_T *)
Theorem fagt_9_6_u1_aux_terms:
  mm_vn IN mm_T.carrier (MM_sort DS_nat) /\ mm_vx IN mm_T.carrier (MM_sort DS_nat) /\
  mm_vy IN mm_T.carrier (MM_sort DS_nat) /\ mm_zero IN mm_T.carrier (MM_sort DS_nat) /\
  mm_n1 IN mm_T.carrier (MM_sort DS_nat) /\
  mm_vm IN mm_T.carrier (MM_sort DS_string) /\ mm_vp IN mm_T.carrier (MM_sort DS_string) /\
  mm_vptype IN mm_T.carrier (MM_sort DS_string) /\ mm_vk IN mm_T.carrier (MM_sort DS_pDK)
Proof
  simp[fagt_9_6_u1_aux_car, fagt_B_15_def, fagt_B_13_def, mm_vn_def, mm_vx_def, mm_vy_def,
       mm_zero_def, mm_n1_def, mm_vm_def, mm_vp_def, mm_vptype_def, mm_vk_def] >>
  simp[wf_term_def, term_sort_def, mm_X_def, dsig_def] >>
  qexists_tac `[DS_nat; DS_nat]` >>
  simp[] >> conj_tac
  >- (Cases >> simp[term_sort_def] >> Cases_on `n` >> simp[term_sort_def])
  >> qexists_tac `[DS_nat]` >> simp[term_sort_def]
QED

(* aux for 9.6-u1: source and target maps of the graphs of addMethod *)
Definition mm_addMethod_F_def:
  mm_addMethod_F =
    ([],
     [],
     [(MM_it 2,MM_it 1); (MM_it 3,MM_it 1)],
     [(MM_it 2,mm_vm); (MM_it 3,mm_zero)],
     [],
     [])
End

(* aux for 9.6-u1: the types of the items of addMethod *)
Definition mm_addMethod_typ_def:
  mm_addMethod_typ = [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_ena T_mname); (MM_it 3,MM_ena T_noOfPars)]
End

(* aux for 9.6-u1: the graph L of addMethod *)
Definition mm_addMethod_L_def:
  mm_addMethod_L = mm_gr mm_T mm_addMethod_F ({} : mm_el set) ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph K of addMethod *)
Definition mm_addMethod_K_def:
  mm_addMethod_K = mm_gr mm_T mm_addMethod_F ({} : mm_el set) ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph R of addMethod *)
Definition mm_addMethod_R_def:
  mm_addMethod_R = mm_gr mm_T mm_addMethod_F {MM_it 1} ({} : mm_el set) {MM_it 2; MM_it 3} ({} : mm_el set)
End

(* aux for 9.6-u1: the typing of L of addMethod *)
Definition mm_addMethod_tL_def:
  mm_addMethod_tL = mm_ty mm_T mm_addMethod_typ mm_addMethod_L
End

(* aux for 9.6-u1: the typing of K of addMethod *)
Definition mm_addMethod_tK_def:
  mm_addMethod_tK = mm_ty mm_T mm_addMethod_typ mm_addMethod_K
End

(* aux for 9.6-u1: the typing of R of addMethod *)
Definition mm_addMethod_tR_def:
  mm_addMethod_tR = mm_ty mm_T mm_addMethod_typ mm_addMethod_R
End

(* aux for 9.6-u1: the morphisms l = r : K -> L, K -> R of addMethod, the inclusion *)
Definition mm_addMethod_k_def:
  mm_addMethod_k = mm_inc mm_T mm_addMethod_K
End

(* aux for 9.6-u1: the production addMethod *)
Definition mm_addMethod_def:
  mm_addMethod = (mm_T, (mm_addMethod_L,mm_addMethod_tL), (mm_addMethod_K,mm_addMethod_tK), (mm_addMethod_R,mm_addMethod_tR), mm_addMethod_k, mm_addMethod_k)
End

(* aux for 9.6-u1: source and target maps of the graphs of addClass *)
Definition mm_addClass_F_def:
  mm_addClass_F =
    ([],
     [],
     [(MM_it 2,MM_it 1)],
     [(MM_it 2,mm_vptype)],
     [],
     [])
End

(* aux for 9.6-u1: the types of the items of addClass *)
Definition mm_addClass_typ_def:
  mm_addClass_typ = [(MM_it 1,MM_vg T_Class); (MM_it 2,MM_ena T_cname)]
End

(* aux for 9.6-u1: the graph L of addClass *)
Definition mm_addClass_L_def:
  mm_addClass_L = mm_gr mm_T mm_addClass_F ({} : mm_el set) ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph K of addClass *)
Definition mm_addClass_K_def:
  mm_addClass_K = mm_gr mm_T mm_addClass_F ({} : mm_el set) ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph R of addClass *)
Definition mm_addClass_R_def:
  mm_addClass_R = mm_gr mm_T mm_addClass_F {MM_it 1} ({} : mm_el set) {MM_it 2} ({} : mm_el set)
End

(* aux for 9.6-u1: the typing of L of addClass *)
Definition mm_addClass_tL_def:
  mm_addClass_tL = mm_ty mm_T mm_addClass_typ mm_addClass_L
End

(* aux for 9.6-u1: the typing of K of addClass *)
Definition mm_addClass_tK_def:
  mm_addClass_tK = mm_ty mm_T mm_addClass_typ mm_addClass_K
End

(* aux for 9.6-u1: the typing of R of addClass *)
Definition mm_addClass_tR_def:
  mm_addClass_tR = mm_ty mm_T mm_addClass_typ mm_addClass_R
End

(* aux for 9.6-u1: the morphisms l = r : K -> L, K -> R of addClass, the inclusion *)
Definition mm_addClass_k_def:
  mm_addClass_k = mm_inc mm_T mm_addClass_K
End

(* aux for 9.6-u1: the production addClass *)
Definition mm_addClass_def:
  mm_addClass = (mm_T, (mm_addClass_L,mm_addClass_tL), (mm_addClass_K,mm_addClass_tK), (mm_addClass_R,mm_addClass_tR), mm_addClass_k, mm_addClass_k)
End

(* aux for 9.6-u1: source and target maps of the graphs of addParameter *)
Definition mm_addParameter_F_def:
  mm_addParameter_F =
    ([(MM_it 5,MM_it 1); (MM_it 6,MM_it 3)],
     [(MM_it 5,MM_it 3); (MM_it 6,MM_it 2)],
     [(MM_it 4,MM_it 1); (MM_it 7,MM_it 1); (MM_it 8,MM_it 3); (MM_it 9,MM_it 3)],
     [(MM_it 4,mm_vn); (MM_it 7,mm_n1); (MM_it 8,mm_vp); (MM_it 9,mm_vk)],
     [(MM_it 10,MM_it 5)],
     [(MM_it 10,mm_n1)])
End

(* aux for 9.6-u1: the types of the items of addParameter *)
Definition mm_addParameter_typ_def:
  mm_addParameter_typ = [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_vg T_Class); (MM_it 3,MM_vg T_Parameter); (MM_it 5,MM_eg T_param); (MM_it 6,MM_eg T_type); (MM_it 4,MM_ena T_noOfPars); (MM_it 7,MM_ena T_noOfPars); (MM_it 8,MM_ena T_pname); (MM_it 9,MM_ena T_kind); (MM_it 10,MM_eea T_order)]
End

(* aux for 9.6-u1: the graph L of addParameter *)
Definition mm_addParameter_L_def:
  mm_addParameter_L = mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} ({} : mm_el set) {MM_it 4} ({} : mm_el set)
End

(* aux for 9.6-u1: the graph K of addParameter *)
Definition mm_addParameter_K_def:
  mm_addParameter_K = mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} ({} : mm_el set) ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph R of addParameter *)
Definition mm_addParameter_R_def:
  mm_addParameter_R = mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}
End

(* aux for 9.6-u1: the typing of L of addParameter *)
Definition mm_addParameter_tL_def:
  mm_addParameter_tL = mm_ty mm_T mm_addParameter_typ mm_addParameter_L
End

(* aux for 9.6-u1: the typing of K of addParameter *)
Definition mm_addParameter_tK_def:
  mm_addParameter_tK = mm_ty mm_T mm_addParameter_typ mm_addParameter_K
End

(* aux for 9.6-u1: the typing of R of addParameter *)
Definition mm_addParameter_tR_def:
  mm_addParameter_tR = mm_ty mm_T mm_addParameter_typ mm_addParameter_R
End

(* aux for 9.6-u1: the morphisms l = r : K -> L, K -> R of addParameter, the inclusion *)
Definition mm_addParameter_k_def:
  mm_addParameter_k = mm_inc mm_T mm_addParameter_K
End

(* aux for 9.6-u1: the production addParameter *)
Definition mm_addParameter_def:
  mm_addParameter = (mm_T, (mm_addParameter_L,mm_addParameter_tL), (mm_addParameter_K,mm_addParameter_tK), (mm_addParameter_R,mm_addParameter_tR), mm_addParameter_k, mm_addParameter_k)
End

(* aux for 9.6-u1: source and target maps of the graphs of exchangeParameter *)
Definition mm_exchangeParameter_F_def:
  mm_exchangeParameter_F =
    ([(MM_it 4,MM_it 3); (MM_it 5,MM_it 3)],
     [(MM_it 4,MM_it 1); (MM_it 5,MM_it 2)],
     [],
     [],
     [(MM_it 6,MM_it 4); (MM_it 7,MM_it 5); (MM_it 8,MM_it 4); (MM_it 9,MM_it 5)],
     [(MM_it 6,mm_vx); (MM_it 7,mm_vy); (MM_it 8,mm_vy); (MM_it 9,mm_vx)])
End

(* aux for 9.6-u1: the types of the items of exchangeParameter *)
Definition mm_exchangeParameter_typ_def:
  mm_exchangeParameter_typ = [(MM_it 1,MM_vg T_Parameter); (MM_it 2,MM_vg T_Parameter); (MM_it 3,MM_vg T_Method); (MM_it 4,MM_eg T_param); (MM_it 5,MM_eg T_param); (MM_it 6,MM_eea T_order); (MM_it 7,MM_eea T_order); (MM_it 8,MM_eea T_order); (MM_it 9,MM_eea T_order)]
End

(* aux for 9.6-u1: the graph L of exchangeParameter *)
Definition mm_exchangeParameter_L_def:
  mm_exchangeParameter_L = mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} ({} : mm_el set) {MM_it 6; MM_it 7}
End

(* aux for 9.6-u1: the graph K of exchangeParameter *)
Definition mm_exchangeParameter_K_def:
  mm_exchangeParameter_K = mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} ({} : mm_el set) ({} : mm_el set)
End

(* aux for 9.6-u1: the graph R of exchangeParameter *)
Definition mm_exchangeParameter_R_def:
  mm_exchangeParameter_R = mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} ({} : mm_el set) {MM_it 8; MM_it 9}
End

(* aux for 9.6-u1: the typing of L of exchangeParameter *)
Definition mm_exchangeParameter_tL_def:
  mm_exchangeParameter_tL = mm_ty mm_T mm_exchangeParameter_typ mm_exchangeParameter_L
End

(* aux for 9.6-u1: the typing of K of exchangeParameter *)
Definition mm_exchangeParameter_tK_def:
  mm_exchangeParameter_tK = mm_ty mm_T mm_exchangeParameter_typ mm_exchangeParameter_K
End

(* aux for 9.6-u1: the typing of R of exchangeParameter *)
Definition mm_exchangeParameter_tR_def:
  mm_exchangeParameter_tR = mm_ty mm_T mm_exchangeParameter_typ mm_exchangeParameter_R
End

(* aux for 9.6-u1: the morphisms l = r : K -> L, K -> R of exchangeParameter, the inclusion *)
Definition mm_exchangeParameter_k_def:
  mm_exchangeParameter_k = mm_inc mm_T mm_exchangeParameter_K
End

(* aux for 9.6-u1: the production exchangeParameter *)
Definition mm_exchangeParameter_def:
  mm_exchangeParameter = (mm_T, (mm_exchangeParameter_L,mm_exchangeParameter_tL), (mm_exchangeParameter_K,mm_exchangeParameter_tK), (mm_exchangeParameter_R,mm_exchangeParameter_tR), mm_exchangeParameter_k, mm_exchangeParameter_k)
End

(* aux for 9.6-u1: source and target maps of the graphs of checkNewParameter *)
Definition mm_checkNewParameter_F_def:
  mm_checkNewParameter_F =
    ([(MM_it 4,MM_it 1); (MM_it 5,MM_it 3); (MM_it 7,MM_it 1); (MM_it 8,MM_it 6)],
     [(MM_it 4,MM_it 3); (MM_it 5,MM_it 2); (MM_it 7,MM_it 6); (MM_it 8,MM_it 2)],
     [(MM_it 9,MM_it 3); (MM_it 10,MM_it 3); (MM_it 11,MM_it 6); (MM_it 12,MM_it 6); (MM_it 13,MM_it 1); (MM_it 15,MM_it 1)],
     [(MM_it 9,mm_vp); (MM_it 10,mm_vk); (MM_it 11,mm_vp); (MM_it 12,mm_vk); (MM_it 13,mm_n1); (MM_it 15,mm_vn)],
     [(MM_it 14,MM_it 7)],
     [(MM_it 14,mm_n1)])
End

(* aux for 9.6-u1: the types of the items of checkNewParameter *)
Definition mm_checkNewParameter_typ_def:
  mm_checkNewParameter_typ = [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_vg T_Class); (MM_it 3,MM_vg T_Parameter); (MM_it 6,MM_vg T_Parameter); (MM_it 4,MM_eg T_param); (MM_it 5,MM_eg T_type); (MM_it 7,MM_eg T_param); (MM_it 8,MM_eg T_type); (MM_it 9,MM_ena T_pname); (MM_it 10,MM_ena T_kind); (MM_it 11,MM_ena T_pname); (MM_it 12,MM_ena T_kind); (MM_it 13,MM_ena T_noOfPars); (MM_it 15,MM_ena T_noOfPars); (MM_it 14,MM_eea T_order)]
End

(* aux for 9.6-u1: the graph L of checkNewParameter *)
Definition mm_checkNewParameter_L_def:
  mm_checkNewParameter_L = mm_gr mm_T mm_checkNewParameter_F {MM_it 1; MM_it 2; MM_it 3; MM_it 6} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}
End

(* aux for 9.6-u1: the graph K of checkNewParameter *)
Definition mm_checkNewParameter_K_def:
  mm_checkNewParameter_K = mm_gr mm_T mm_checkNewParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} ({} : mm_el set)
End

(* aux for 9.6-u1: the graph R of checkNewParameter *)
Definition mm_checkNewParameter_R_def:
  mm_checkNewParameter_R = mm_gr mm_T mm_checkNewParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} ({} : mm_el set)
End

(* aux for 9.6-u1: the typing of L of checkNewParameter *)
Definition mm_checkNewParameter_tL_def:
  mm_checkNewParameter_tL = mm_ty mm_T mm_checkNewParameter_typ mm_checkNewParameter_L
End

(* aux for 9.6-u1: the typing of K of checkNewParameter *)
Definition mm_checkNewParameter_tK_def:
  mm_checkNewParameter_tK = mm_ty mm_T mm_checkNewParameter_typ mm_checkNewParameter_K
End

(* aux for 9.6-u1: the typing of R of checkNewParameter *)
Definition mm_checkNewParameter_tR_def:
  mm_checkNewParameter_tR = mm_ty mm_T mm_checkNewParameter_typ mm_checkNewParameter_R
End

(* aux for 9.6-u1: the morphisms l = r : K -> L, K -> R of checkNewParameter, the inclusion *)
Definition mm_checkNewParameter_k_def:
  mm_checkNewParameter_k = mm_inc mm_T mm_checkNewParameter_K
End

(* aux for 9.6-u1: the production checkNewParameter *)
Definition mm_checkNewParameter_def:
  mm_checkNewParameter = (mm_T, (mm_checkNewParameter_L,mm_checkNewParameter_tL), (mm_checkNewParameter_K,mm_checkNewParameter_tK), (mm_checkNewParameter_R,mm_checkNewParameter_tR), mm_checkNewParameter_k, mm_checkNewParameter_k)
End

(* aux for 9.6-u1: L <- K -> R built from one map tuple and typing, with K a subgraph of L and R, is a production *)
Theorem fagt_9_6_u1_aux_prod:
  !Fm ty VL EL NAL EAL VK EK NAK EAK VR ER NAR EAR.
    mm_ok mm_T Fm ty VL EL NAL EAL /\ mm_ok mm_T Fm ty VK EK NAK EAK /\
    mm_ok mm_T Fm ty VR ER NAR EAR /\
    VK SUBSET VL /\ EK SUBSET EL /\ NAK SUBSET NAL /\ EAK SUBSET EAL /\
    VK SUBSET VR /\ EK SUBSET ER /\ NAK SUBSET NAR /\ EAK SUBSET EAR ==>
    is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
      (mm_gr mm_T Fm VL EL NAL EAL, mm_ty mm_T ty (mm_gr mm_T Fm VL EL NAL EAL))
      (mm_gr mm_T Fm VK EK NAK EAK, mm_ty mm_T ty (mm_gr mm_T Fm VK EK NAK EAK))
      (mm_gr mm_T Fm VR ER NAR EAR, mm_ty mm_T ty (mm_gr mm_T Fm VR ER NAR EAR))
      (mm_inc mm_T (mm_gr mm_T Fm VK EK NAK EAK)) (mm_inc mm_T (mm_gr mm_T Fm VK EK NAK EAK))
Proof
  rpt strip_tac >>
  `is_alg mm_sig mm_T` by simp[fagt_9_6_u1_aux_alg] >>
  `!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==>
           DISJOINT (mm_T.carrier s1) (mm_T.carrier s2)` by simp[fagt_9_6_u1_aux_disj] >>
  simp[fagt_9_1_def] >> metis_tac[fagt_9_6_u1_aux_incl]
QED

(* aux for 9.6-u1: unfolding for the side conditions of the productions *)
val mm_ok_ss = [mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms,
                DISJ_IMP_THM, FORALL_AND_THM, SUBSET_DEF];

(* aux for 9.6-u1: addMethod is a typed attributed production *)
Theorem fagt_9_6_u1_aux_addMethod:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addMethod_L, mm_addMethod_tL) (mm_addMethod_K, mm_addMethod_tK)
    (mm_addMethod_R, mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
Proof
  simp[mm_addMethod_L_def, mm_addMethod_K_def, mm_addMethod_R_def, mm_addMethod_tL_def,
       mm_addMethod_tK_def, mm_addMethod_tR_def, mm_addMethod_k_def] >>
  irule fagt_9_6_u1_aux_prod >>
  simp(mm_addMethod_F_def :: mm_addMethod_typ_def :: mm_ok_ss)
QED

(* aux for 9.6-u1: addClass is a typed attributed production *)
Theorem fagt_9_6_u1_aux_addClass:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addClass_L, mm_addClass_tL) (mm_addClass_K, mm_addClass_tK)
    (mm_addClass_R, mm_addClass_tR) mm_addClass_k mm_addClass_k
Proof
  simp[mm_addClass_L_def, mm_addClass_K_def, mm_addClass_R_def, mm_addClass_tL_def,
       mm_addClass_tK_def, mm_addClass_tR_def, mm_addClass_k_def] >>
  irule fagt_9_6_u1_aux_prod >>
  simp(mm_addClass_F_def :: mm_addClass_typ_def :: mm_ok_ss)
QED

(* aux for 9.6-u1: addParameter is a typed attributed production *)
Theorem fagt_9_6_u1_aux_addParameter:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_addParameter_L, mm_addParameter_tL) (mm_addParameter_K, mm_addParameter_tK)
    (mm_addParameter_R, mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
Proof
  simp[mm_addParameter_L_def, mm_addParameter_K_def, mm_addParameter_R_def, mm_addParameter_tL_def,
       mm_addParameter_tK_def, mm_addParameter_tR_def, mm_addParameter_k_def] >>
  irule fagt_9_6_u1_aux_prod >>
  simp(mm_addParameter_F_def :: mm_addParameter_typ_def :: mm_ok_ss)
QED

(* aux for 9.6-u1: exchangeParameter is a typed attributed production *)
Theorem fagt_9_6_u1_aux_exchangeParameter:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_exchangeParameter_L, mm_exchangeParameter_tL)
    (mm_exchangeParameter_K, mm_exchangeParameter_tK)
    (mm_exchangeParameter_R, mm_exchangeParameter_tR)
    mm_exchangeParameter_k mm_exchangeParameter_k
Proof
  simp[mm_exchangeParameter_L_def, mm_exchangeParameter_K_def, mm_exchangeParameter_R_def,
       mm_exchangeParameter_tL_def, mm_exchangeParameter_tK_def, mm_exchangeParameter_tR_def,
       mm_exchangeParameter_k_def] >>
  irule fagt_9_6_u1_aux_prod >>
  simp(mm_exchangeParameter_F_def :: mm_exchangeParameter_typ_def :: mm_ok_ss)
QED

(* aux for 9.6-u1: checkNewParameter is a typed attributed production *)
Theorem fagt_9_6_u1_aux_checkNewParameter:
  is_typed_attr_production mm_sig mm_SD I mm_TG mm_T
    (mm_checkNewParameter_L, mm_checkNewParameter_tL)
    (mm_checkNewParameter_K, mm_checkNewParameter_tK)
    (mm_checkNewParameter_R, mm_checkNewParameter_tR)
    mm_checkNewParameter_k mm_checkNewParameter_k
Proof
  simp[mm_checkNewParameter_L_def, mm_checkNewParameter_K_def, mm_checkNewParameter_R_def,
       mm_checkNewParameter_tL_def, mm_checkNewParameter_tK_def, mm_checkNewParameter_tR_def,
       mm_checkNewParameter_k_def] >>
  irule fagt_9_6_u1_aux_prod >>
  simp(mm_checkNewParameter_F_def :: mm_checkNewParameter_typ_def :: mm_ok_ss)
QED

(* aux for 9.6-u1: the start graph S, empty, over the copy of the algebra D of Ex 8.5 *)
Definition mm_S_def:
  mm_S = ((mm_gr mm_D ([],[],[],[],[],[]) {} {} {} {}, mm_D),
          mm_ty mm_D [] (mm_gr mm_D ([],[],[],[],[],[]) {} {} {} {}))
End

(* aux for 9.6-u1: the productions P *)
Definition mm_P_def:
  mm_P = {mm_addMethod; mm_addClass; mm_addParameter; mm_exchangeParameter; mm_checkNewParameter}
End

(* Def 9.6-u1 p183 l48 | deps: Ex 8.5, Ex 8.9, Def 9.1, Def 9.4, Def B.15, Def 8.7, 8.9-u1 | proof: book *)
Definition fagt_9_6_u1_def:
  fagt_9_6_u1 = ((mm_sig, mm_SD, (I : mm_el -> mm_el), mm_TG, mm_P), mm_S)
End

(* aux for 9.6-u1: MethodModeling is a typed attributed graph grammar, over DSIG and ATG renamed, with S empty *)
Theorem fagt_9_6_u1_aux_grammar:
  is_typed_attr_grammar fagt_9_6_u1 /\
  (FST (FST mm_S)).VG = {} /\ (FST (FST mm_S)).EG = {} /\
  (FST (FST mm_S)).ENA = {} /\ (FST (FST mm_S)).EEA = {} /\
  (!w s. mm_sig.ops (MAP MM_sort w, MM_sort s) = dsig.ops (w,s)) /\
  mm_sig.sorts = IMAGE MM_sort dsig.sorts /\ mm_SD = IMAGE MM_sort dsig_SD /\
  (!s. BIJ MM_tm ((term_alg dsig mm_X).carrier s) (mm_T.carrier (MM_sort s))) /\
  (!s. BIJ MM_val (fagt_8_5_c2.carrier s) (mm_D.carrier (MM_sort s)))
Proof
  rpt conj_tac
  >- (simp[fagt_9_6_u1_def, fagt_9_4_grammar_def, fagt_9_4_def, fagt_9_6_u1_aux_atg] >>
      conj_tac
      >- (simp[mm_P_def] >> rpt strip_tac >> gvs[] >>
          gvs[mm_addMethod_def, mm_addClass_def, mm_addParameter_def,
              mm_exchangeParameter_def, mm_checkNewParameter_def] >>
          simp[fagt_9_6_u1_aux_addMethod, fagt_9_6_u1_aux_addClass,
               fagt_9_6_u1_aux_addParameter, fagt_9_6_u1_aux_exchangeParameter,
               fagt_9_6_u1_aux_checkNewParameter])
      >> simp[mm_S_def] >> irule fagt_9_6_u1_aux_obj >>
      simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, mm_ok_def])
  >> simp[mm_S_def, mm_gr_def, fagt_9_6_u1_aux_ops, fagt_9_6_u1_aux_car] >>
  simp[mm_sig_def, mm_SD_def] >>
  simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> metis_tac[]
QED
