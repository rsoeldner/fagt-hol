Theory agraph10_20c1c2c

Ancestors agraph10_20c1c1b agraph10_20c1c3a agraph10_20c1x2 agraph10_20c1x agraph10_20c1a agraph10_16c2j agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_9c2 pred_set

(* aux for 10.20-c1: the overlap of checkNewParameter with Class c, the added Parameter 21, and the later numbers of parameters and orders *)
Definition c1020b_F_def:
  c1020b_F c n N M p k p' k' =
    ([(MM_it 4,MM_it 1); (MM_it 5,MM_it 3); (MM_it 7,MM_it 1); (MM_it 8,MM_it 6);
      (MM_it 22,MM_it 1); (MM_it 23,MM_it 21)],
     [(MM_it 4,MM_it 3); (MM_it 5,MM_it 2); (MM_it 7,MM_it 6); (MM_it 8,MM_it 2);
      (MM_it 22,MM_it 21); (MM_it 23,c)],
     [(MM_it 9,MM_it 3); (MM_it 10,MM_it 3); (MM_it 11,MM_it 6); (MM_it 12,MM_it 6);
      (MM_it 13,MM_it 1); (MM_it 15,MM_it 1); (MM_it 24,MM_it 1); (MM_it 30,MM_it 1);
      (MM_it 25,MM_it 21); (MM_it 26,MM_it 21)],
     [(MM_it 9,p); (MM_it 10,k); (MM_it 11,p); (MM_it 12,k);
      (MM_it 13,N); (MM_it 15,n); (MM_it 24,M); (MM_it 30,N); (MM_it 25,p'); (MM_it 26,k')],
     [(MM_it 14,MM_it 7); (MM_it 28,MM_it 7); (MM_it 27,MM_it 22); (MM_it 29,MM_it 22)],
     [(MM_it 14,N); (MM_it 28,M); (MM_it 27,M); (MM_it 29,N)])
End

(* aux for 10.20-c1: the types of these items *)
Definition c1020b_ty_def:
  c1020b_ty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_vg T_Class); (MM_it 16,MM_vg T_Class);
     (MM_it 3,MM_vg T_Parameter); (MM_it 6,MM_vg T_Parameter); (MM_it 21,MM_vg T_Parameter);
     (MM_it 4,MM_eg T_param); (MM_it 7,MM_eg T_param); (MM_it 22,MM_eg T_param);
     (MM_it 5,MM_eg T_type); (MM_it 8,MM_eg T_type); (MM_it 23,MM_eg T_type);
     (MM_it 9,MM_ena T_pname); (MM_it 11,MM_ena T_pname); (MM_it 25,MM_ena T_pname);
     (MM_it 10,MM_ena T_kind); (MM_it 12,MM_ena T_kind); (MM_it 26,MM_ena T_kind);
     (MM_it 13,MM_ena T_noOfPars); (MM_it 15,MM_ena T_noOfPars); (MM_it 24,MM_ena T_noOfPars);
     (MM_it 30,MM_ena T_noOfPars);
     (MM_it 14,MM_eea T_order); (MM_it 27,MM_eea T_order); (MM_it 28,MM_eea T_order); (MM_it 29,MM_eea T_order)]
End

(* aux for 10.20-c1: the values lie in the carriers, c is Class 2 or a second Class, and d is an algebra with disjoint data carriers *)
Definition c1020b_vals_def:
  c1020b_vals (d : (mm_el, dsig_op, mm_el) alg) c n N M p k p' k' <=>
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    (c = MM_it 2 \/ c = MM_it 16) /\
    n IN d.carrier (MM_sort DS_nat) /\ N IN d.carrier (MM_sort DS_nat) /\ M IN d.carrier (MM_sort DS_nat) /\
    p IN d.carrier (MM_sort DS_string) /\ p' IN d.carrier (MM_sort DS_string) /\
    k IN d.carrier (MM_sort DS_pDK) /\ k' IN d.carrier (MM_sort DS_pDK)
End

(* aux for 10.20-c1: the graph Q of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okQ:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 13} {MM_it 14}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph D1 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okD1:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c} {MM_it 4; MM_it 5; MM_it 7; MM_it 8} {MM_it 9; MM_it 10; MM_it 11; MM_it 12} {MM_it 14}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph P1 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okP1:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 14; MM_it 27}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph D2 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okD2:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10} {}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph P2 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okP2:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; c} {MM_it 4; MM_it 5} {MM_it 9; MM_it 10; MM_it 15} {}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph E3 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okE3:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph X1 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okX1:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; MM_it 6; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 7; MM_it 8; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 11; MM_it 12; MM_it 24; MM_it 25; MM_it 26} {MM_it 28; MM_it 29}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph E4 of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okE4:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26} {MM_it 29}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graph X of the join of case (2) is typed *)
Theorem fagt_10_20_c1_aux_c2_okX:
  !d c n N M p k p' k'. c1020b_vals d c n N M p k p' k' ==>
    mm_ok d (c1020b_F c n N M p k p' k') c1020b_ty
      {MM_it 1; MM_it 2; MM_it 3; c; MM_it 21} {MM_it 4; MM_it 5; MM_it 22; MM_it 23} {MM_it 9; MM_it 10; MM_it 25; MM_it 26; MM_it 30} {MM_it 29}
Proof
  rpt gen_tac >> strip_tac >> gvs[c1020b_vals_def] >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, c1020b_F_def, c1020b_ty_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: the graphs of exchangeParameter are typed *)
Theorem fagt_10_20_c1_aux_c2_okE:
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {} /\
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 6; MM_it 7} /\
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 8; MM_it 9}
Proof
  rpt conj_tac >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, mm_exchangeParameter_F_def,
       mm_exchangeParameter_typ_def, DISJ_IMP_THM, FORALL_AND_THM]
QED
