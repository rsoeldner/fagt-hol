Theory agraph10_20c1c1c

Ancestors agraph10_20c1c1b agraph10_20c1c2a agraph10_16c2j agraph10_16c2k agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph8_9c2 pred_set

(* aux for 10.20-c1: Method 1, Classes 2 and c2, Parameters 4 and 5 with orders b or e, numbers of parameters a, b, e *)
Definition c1020a_F_def:
  c1020a_F c2 a b e p1 q1 p2 q2 =
    ([(MM_it 6,MM_it 1); (MM_it 7,MM_it 1); (MM_it 8,MM_it 4); (MM_it 9,MM_it 5)],
     [(MM_it 6,MM_it 4); (MM_it 7,MM_it 5); (MM_it 8,MM_it 2); (MM_it 9,c2)],
     [(MM_it 10,MM_it 1); (MM_it 11,MM_it 1); (MM_it 12,MM_it 1); (MM_it 13,MM_it 4);
      (MM_it 14,MM_it 4); (MM_it 15,MM_it 5); (MM_it 16,MM_it 5)],
     [(MM_it 10,a); (MM_it 11,b); (MM_it 12,e); (MM_it 13,p1); (MM_it 14,q1); (MM_it 15,p2); (MM_it 16,q2)],
     [(MM_it 17,MM_it 6); (MM_it 18,MM_it 7); (MM_it 19,MM_it 6); (MM_it 20,MM_it 7)],
     [(MM_it 17,b); (MM_it 18,b); (MM_it 19,e); (MM_it 20,e)])
End

(* aux for 10.20-c1: the types of these items *)
Definition c1020a_ty_def:
  c1020a_ty =
    [(MM_it 1,MM_vg T_Method); (MM_it 2,MM_vg T_Class); (MM_it 3,MM_vg T_Class);
     (MM_it 4,MM_vg T_Parameter); (MM_it 5,MM_vg T_Parameter);
     (MM_it 6,MM_eg T_param); (MM_it 7,MM_eg T_param); (MM_it 8,MM_eg T_type); (MM_it 9,MM_eg T_type);
     (MM_it 10,MM_ena T_noOfPars); (MM_it 11,MM_ena T_noOfPars); (MM_it 12,MM_ena T_noOfPars);
     (MM_it 13,MM_ena T_pname); (MM_it 14,MM_ena T_kind); (MM_it 15,MM_ena T_pname); (MM_it 16,MM_ena T_kind);
     (MM_it 17,MM_eea T_order); (MM_it 18,MM_eea T_order); (MM_it 19,MM_eea T_order); (MM_it 20,MM_eea T_order)]
End

(* aux for 10.20-c1: the values lie in the carriers, and c2 is one of the two Classes *)
Definition c1020a_vals_def:
  c1020a_vals (d : (mm_el, dsig_op, mm_el) alg) c2 a b e p1 q1 p2 q2 <=>
    (c2 = MM_it 2 \/ c2 = MM_it 3) /\
    a IN d.carrier (MM_sort DS_nat) /\ b IN d.carrier (MM_sort DS_nat) /\ e IN d.carrier (MM_sort DS_nat) /\
    p1 IN d.carrier (MM_sort DS_string) /\ p2 IN d.carrier (MM_sort DS_string) /\
    q1 IN d.carrier (MM_sort DS_pDK) /\ q2 IN d.carrier (MM_sort DS_pDK)
End

(* aux for 10.20-c1: the values of the maps of this graph *)
Theorem fagt_10_20_c1_aux_c1_tab:
  !c2 a b e p1 q1 p2 q2. ?sG tG sNA tNA sEA tEA.
    c1020a_F c2 a b e p1 q1 p2 q2 = (sG,tG,sNA,tNA,sEA,tEA) /\
    mm_fn sG (MM_it 6) = MM_it 1 /\ mm_fn sG (MM_it 7) = MM_it 1 /\
    mm_fn sG (MM_it 8) = MM_it 4 /\ mm_fn sG (MM_it 9) = MM_it 5 /\
    mm_fn tG (MM_it 6) = MM_it 4 /\ mm_fn tG (MM_it 7) = MM_it 5 /\
    mm_fn tG (MM_it 8) = MM_it 2 /\ mm_fn tG (MM_it 9) = c2 /\
    mm_fn sNA (MM_it 10) = MM_it 1 /\ mm_fn sNA (MM_it 11) = MM_it 1 /\ mm_fn sNA (MM_it 12) = MM_it 1 /\
    mm_fn sNA (MM_it 13) = MM_it 4 /\ mm_fn sNA (MM_it 14) = MM_it 4 /\
    mm_fn sNA (MM_it 15) = MM_it 5 /\ mm_fn sNA (MM_it 16) = MM_it 5 /\
    mm_fn tNA (MM_it 10) = a /\ mm_fn tNA (MM_it 11) = b /\ mm_fn tNA (MM_it 12) = e /\
    mm_fn tNA (MM_it 13) = p1 /\ mm_fn tNA (MM_it 14) = q1 /\
    mm_fn tNA (MM_it 15) = p2 /\ mm_fn tNA (MM_it 16) = q2 /\
    mm_fn sEA (MM_it 17) = MM_it 6 /\ mm_fn sEA (MM_it 18) = MM_it 7 /\
    mm_fn sEA (MM_it 19) = MM_it 6 /\ mm_fn sEA (MM_it 20) = MM_it 7 /\
    mm_fn tEA (MM_it 17) = b /\ mm_fn tEA (MM_it 18) = b /\
    mm_fn tEA (MM_it 19) = e /\ mm_fn tEA (MM_it 20) = e
Proof
  rpt gen_tac >> simp_tac bool_ss [c1020a_F_def, pairTheory.PAIR_EQ] >>
  EVAL_TAC
QED

(* aux for 10.20-c1: the types of its items *)
Theorem fagt_10_20_c1_aux_c1_tyt:
  mm_fn c1020a_ty (MM_it 1) = MM_vg T_Method /\ mm_fn c1020a_ty (MM_it 2) = MM_vg T_Class /\
  mm_fn c1020a_ty (MM_it 3) = MM_vg T_Class /\ mm_fn c1020a_ty (MM_it 4) = MM_vg T_Parameter /\
  mm_fn c1020a_ty (MM_it 5) = MM_vg T_Parameter /\ mm_fn c1020a_ty (MM_it 6) = MM_eg T_param /\
  mm_fn c1020a_ty (MM_it 7) = MM_eg T_param /\ mm_fn c1020a_ty (MM_it 8) = MM_eg T_type /\
  mm_fn c1020a_ty (MM_it 9) = MM_eg T_type /\ mm_fn c1020a_ty (MM_it 10) = MM_ena T_noOfPars /\
  mm_fn c1020a_ty (MM_it 11) = MM_ena T_noOfPars /\ mm_fn c1020a_ty (MM_it 12) = MM_ena T_noOfPars /\
  mm_fn c1020a_ty (MM_it 13) = MM_ena T_pname /\ mm_fn c1020a_ty (MM_it 14) = MM_ena T_kind /\
  mm_fn c1020a_ty (MM_it 15) = MM_ena T_pname /\ mm_fn c1020a_ty (MM_it 16) = MM_ena T_kind /\
  mm_fn c1020a_ty (MM_it 17) = MM_eea T_order /\ mm_fn c1020a_ty (MM_it 18) = MM_eea T_order /\
  mm_fn c1020a_ty (MM_it 19) = MM_eea T_order /\ mm_fn c1020a_ty (MM_it 20) = MM_eea T_order
Proof
  EVAL_TAC
QED

(* aux for 10.20-c1: the type graph at the types used *)
Theorem fagt_10_20_c1_aux_c1_tgt:
  MM_vg T_Method IN mm_TG.VG /\ MM_vg T_Class IN mm_TG.VG /\ MM_vg T_Parameter IN mm_TG.VG /\
  MM_eg T_param IN mm_TG.EG /\ MM_eg T_type IN mm_TG.EG /\
  MM_ena T_noOfPars IN mm_TG.ENA /\ MM_ena T_pname IN mm_TG.ENA /\ MM_ena T_kind IN mm_TG.ENA /\
  MM_eea T_order IN mm_TG.EEA /\
  mm_TG.sourceG (MM_eg T_param) = MM_vg T_Method /\ mm_TG.targetG (MM_eg T_param) = MM_vg T_Parameter /\
  mm_TG.sourceG (MM_eg T_type) = MM_vg T_Parameter /\ mm_TG.targetG (MM_eg T_type) = MM_vg T_Class /\
  mm_TG.sourceNA (MM_ena T_noOfPars) = MM_vg T_Method /\ mm_TG.targetNA (MM_ena T_noOfPars) = MM_sort DS_nat /\
  mm_TG.sourceNA (MM_ena T_pname) = MM_vg T_Parameter /\ mm_TG.targetNA (MM_ena T_pname) = MM_sort DS_string /\
  mm_TG.sourceNA (MM_ena T_kind) = MM_vg T_Parameter /\ mm_TG.targetNA (MM_ena T_kind) = MM_sort DS_pDK /\
  mm_TG.sourceEA (MM_eea T_order) = MM_eg T_param /\ mm_TG.targetEA (MM_eea T_order) = MM_sort DS_nat
Proof
  simp[mm_TG_def, ex89_TG_def]
QED

(* aux for 10.20-c1: the graph Q of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okQ:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {MM_it 10} {}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph D of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okD:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph P1 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okP1:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it 8}
      {MM_it 11; MM_it 13; MM_it 14} {MM_it 17}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph P2 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okP2:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it 9}
      {MM_it 11; MM_it 15; MM_it 16} {MM_it 18}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph E3 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okE3:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it 8}
      {MM_it 13; MM_it 14} {MM_it 17}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph X1 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okX1:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it
      7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 17; MM_it 20}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph E4 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okE4:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it
      7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph X of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okX:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it 6; MM_it
      7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 18; MM_it 19}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graph E5 of the join is typed *)
Theorem fagt_10_20_c1_aux_c1_okE5:
  !d c2 a b e p1 q1 p2 q2. c1020a_vals d c2 a b e p1 q1 p2 q2 ==>
    mm_ok d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it 9}
      {MM_it 15; MM_it 16} {MM_it 18}
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c2`,`a`,`b`,`e`,`p1`,`q1`,`p2`,`q2`] strip_assume_tac fagt_10_20_c1_aux_c1_tab >>
  `mm_fn c1020a_ty c2 = MM_vg T_Class` by fs[c1020a_vals_def, fagt_10_20_c1_aux_c1_tyt] >>
  fs[c1020a_vals_def] >>
  asm_simp_tac (bool_ss ++ boolSimps.DNF_ss)
    [mm_ok_def, IN_INSERT, NOT_IN_EMPTY, fagt_10_20_c1_aux_c1_tyt, fagt_10_20_c1_aux_c1_tgt]
QED

(* aux for 10.20-c1: the graphs of exchangeParameter are typed *)
Theorem fagt_10_20_c1_aux_c1_okX4:
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {} /\
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 6; MM_it 7} /\
  mm_ok mm_T mm_exchangeParameter_F mm_exchangeParameter_typ {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 8; MM_it 9}
Proof
  rpt conj_tac >>
  simp[mm_ok_def, mm_fn_def, mm_TG_def, ex89_TG_def, fagt_9_6_u1_aux_terms, mm_exchangeParameter_F_def,
       mm_exchangeParameter_typ_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* aux for 10.20-c1: step 1 of the join, Q => P1 by addParameter *)
Theorem fagt_10_20_c1_aux_c1_s1:
  !d c2 a b e p1 q1 p2 q2 dv.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = a /\ dv mm_n1 = b /\ dv mm_vp = p1 /\ dv mm_vk = q1 ==>
    attr_dpo_step mm_sig mm_SD I mm_TG
      mm_T
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}, mm_ty mm_T mm_addParameter_typ (mm_gr
        mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9}
        {MM_it 10}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {MM_it 10} {})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}) (mm_fn [(MM_it
        1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it 4,MM_it 10); (MM_it 5,MM_it 6); (MM_it
        6,MM_it 8); (MM_it 7,MM_it 11); (MM_it 8,MM_it 13); (MM_it 9,MM_it 14); (MM_it 10,MM_it 17)]) dv)
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {})
      (((mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_T), mm_ty mm_T mm_addParameter_typ
        (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})), (c1016k_mor mm_T (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it
        3,MM_it 4); (MM_it 4,MM_it 10); (MM_it 5,MM_it 6); (MM_it 6,MM_it 8); (MM_it 7,MM_it 11); (MM_it
        8,MM_it 13); (MM_it 9,MM_it 14); (MM_it 10,MM_it 17)]) dv, c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2)
        c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
        MM_it 2; c2},{},{MM_it 10},{}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it
        8} {MM_it 11; MM_it 13; MM_it 14} {MM_it 17})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7;
        MM_it 8; MM_it 9} {MM_it 10}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it
        4,MM_it 10); (MM_it 5,MM_it 6); (MM_it 6,MM_it 8); (MM_it 7,MM_it 11); (MM_it 8,MM_it 13); (MM_it
        9,MM_it 14); (MM_it 10,MM_it 17)]) dv)
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
        MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 11; MM_it 13; MM_it 14},{MM_it 17}))
Proof
  rpt strip_tac >>
  irule fagt_10_20_c1_aux_c1_cstep >>
  REWRITE_TAC[fagt_10_16_c2_aux_W_okP, fagt_10_20_c1_aux_c1_okX4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okD >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okQ >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okP1 >> first_assum ACCEPT_TAC) >>
  gvs[c1020a_vals_def] >>
  simp[c1016k_cm_def, c1016k_pc_def, mm_fn_def, mm_addParameter_F_def, mm_addParameter_typ_def, c1020a_F_def, c1020a_ty_def,
       DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[EXTENSION] >> eq_tac >> strip_tac >> simp[]
QED

(* aux for 10.20-c1: step 2 of the join, Q => P2 by addParameter *)
Theorem fagt_10_20_c1_aux_c1_s2:
  !d c2 a b e p1 q1 p2 q2 dv.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = a /\ dv mm_n1 = b /\ dv mm_vp = p2 /\ dv mm_vk = q2 ==>
    attr_dpo_step mm_sig mm_SD I mm_TG
      mm_T
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}, mm_ty mm_T mm_addParameter_typ (mm_gr
        mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9}
        {MM_it 10}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {MM_it 10} {})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}) (mm_fn [(MM_it
        1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it 5); (MM_it 4,MM_it 10); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9);
        (MM_it 7,MM_it 11); (MM_it 8,MM_it 15); (MM_it 9,MM_it 16); (MM_it 10,MM_it 18)]) dv)
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2} {} {} {})
      (((mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_T), mm_ty mm_T mm_addParameter_typ
        (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})), (c1016k_mor mm_T (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it
        5); (MM_it 4,MM_it 10); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9); (MM_it 7,MM_it 11); (MM_it 8,MM_it 15);
        (MM_it 9,MM_it 16); (MM_it 10,MM_it 18)]) dv, c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty
        {MM_it 1; MM_it 2; c2} {} {} {}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
        MM_it 2; c2},{},{MM_it 10},{}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it
        9} {MM_it 11; MM_it 15; MM_it 16} {MM_it 18})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7;
        MM_it 8; MM_it 9} {MM_it 10}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it 5); (MM_it
        4,MM_it 10); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9); (MM_it 7,MM_it 11); (MM_it 8,MM_it 15); (MM_it
        9,MM_it 16); (MM_it 10,MM_it 18)]) dv)
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2},{},{},{}) ({MM_it 1;
        MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 11; MM_it 15; MM_it 16},{MM_it 18}))
Proof
  rpt strip_tac >>
  irule fagt_10_20_c1_aux_c1_cstep >>
  REWRITE_TAC[fagt_10_16_c2_aux_W_okP, fagt_10_20_c1_aux_c1_okX4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okD >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okQ >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okP2 >> first_assum ACCEPT_TAC) >>
  gvs[c1020a_vals_def] >>
  simp[c1016k_cm_def, c1016k_pc_def, mm_fn_def, mm_addParameter_F_def, mm_addParameter_typ_def, c1020a_F_def, c1020a_ty_def,
       DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[EXTENSION] >> eq_tac >> strip_tac >> simp[]
QED

(* aux for 10.20-c1: step 3 of the join, P1 => X1 by addParameter *)
Theorem fagt_10_20_c1_aux_c1_s3:
  !d c2 a b e p1 q1 p2 q2 dv.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = b /\ dv mm_n1 = e /\ dv mm_vp = p2 /\ dv mm_vk = q2 ==>
    attr_dpo_step mm_sig mm_SD I mm_TG
      mm_T
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}, mm_ty mm_T mm_addParameter_typ (mm_gr
        mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9}
        {MM_it 10}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it
        8} {MM_it 11; MM_it 13; MM_it 14} {MM_it 17})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}) (mm_fn [(MM_it
        1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it 5); (MM_it 4,MM_it 11); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9);
        (MM_it 7,MM_it 12); (MM_it 8,MM_it 15); (MM_it 9,MM_it 16); (MM_it 10,MM_it 20)]) dv)
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it
        8} {MM_it 13; MM_it 14} {MM_it 17})
      (((mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_T), mm_ty mm_T mm_addParameter_typ
        (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})), (c1016k_mor mm_T (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it
        5); (MM_it 4,MM_it 11); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9); (MM_it 7,MM_it 12); (MM_it 8,MM_it 15);
        (MM_it 9,MM_it 16); (MM_it 10,MM_it 20)]) dv, c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty
        {MM_it 1; MM_it 2; c2; MM_it 4} {MM_it 6; MM_it 8} {MM_it 13; MM_it 14} {MM_it 17}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it
        8},{MM_it 13; MM_it 14},{MM_it 17}) ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it 8},{MM_it 11;
        MM_it 13; MM_it 14},{MM_it 17}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it
        6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 17; MM_it 20})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7;
        MM_it 8; MM_it 9} {MM_it 10}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,c2); (MM_it 3,MM_it 5); (MM_it
        4,MM_it 11); (MM_it 5,MM_it 7); (MM_it 6,MM_it 9); (MM_it 7,MM_it 12); (MM_it 8,MM_it 15); (MM_it
        9,MM_it 16); (MM_it 10,MM_it 20)]) dv)
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4},{MM_it 6; MM_it
        8},{MM_it 13; MM_it 14},{MM_it 17}) ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it
        8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{MM_it 17; MM_it 20}))
Proof
  rpt strip_tac >>
  irule fagt_10_20_c1_aux_c1_cstep >>
  REWRITE_TAC[fagt_10_16_c2_aux_W_okP, fagt_10_20_c1_aux_c1_okX4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okE3 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okP1 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okX1 >> first_assum ACCEPT_TAC) >>
  gvs[c1020a_vals_def] >>
  simp[c1016k_cm_def, c1016k_pc_def, mm_fn_def, mm_addParameter_F_def, mm_addParameter_typ_def, c1020a_F_def, c1020a_ty_def,
       DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[EXTENSION] >> eq_tac >> strip_tac >> simp[]
QED

(* aux for 10.20-c1: step 4 of the join, X1 => X by exchangeParameter *)
Theorem fagt_10_20_c1_aux_c1_s4:
  !d c2 a b e p1 q1 p2 q2 dv.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vx = b /\ dv mm_vy = e ==>
    attr_dpo_step mm_sig mm_SD I mm_TG
      mm_T
      (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 6; MM_it 7},
        mm_ty mm_T mm_exchangeParameter_typ (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 4; MM_it 5} {} {MM_it 6; MM_it 7}))
      (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {}, mm_ty mm_T
        mm_exchangeParameter_typ (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4;
        MM_it 5} {} {}))
      (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {MM_it 8; MM_it 9},
        mm_ty mm_T mm_exchangeParameter_typ (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 4; MM_it 5} {} {MM_it 8; MM_it 9}))
      (mm_inc mm_T (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {}))
      (mm_inc mm_T (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it
        6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 17; MM_it 20})
      (c1016k_mor mm_T (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {}
        {MM_it 6; MM_it 7}) (mm_fn [(MM_it 1,MM_it 4); (MM_it 2,MM_it 5); (MM_it 3,MM_it 1); (MM_it 4,MM_it
        6); (MM_it 5,MM_it 7); (MM_it 6,MM_it 17); (MM_it 7,MM_it 20); (MM_it 8,MM_it 19); (MM_it 9,MM_it
        18)]) dv)
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it
        6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {})
      (((mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {} {}, mm_T), mm_ty
        mm_T mm_exchangeParameter_typ (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4;
        MM_it 5} {} {})), (c1016k_mor mm_T (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 4; MM_it 5} {} {}) (mm_fn [(MM_it 1,MM_it 4); (MM_it 2,MM_it 5); (MM_it 3,MM_it 1); (MM_it
        4,MM_it 6); (MM_it 5,MM_it 7); (MM_it 6,MM_it 17); (MM_it 7,MM_it 20); (MM_it 8,MM_it 19); (MM_it
        9,MM_it 18)]) dv, c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it
        4; MM_it 5} {MM_it 6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16}
        {}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it
        6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{}) ({MM_it 1; MM_it
        2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15;
        MM_it 16},{MM_it 17; MM_it 20}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it
        6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 18; MM_it 19})
      (c1016k_mor mm_T (mm_gr mm_T mm_exchangeParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 4; MM_it 5} {}
        {MM_it 8; MM_it 9}) (mm_fn [(MM_it 1,MM_it 4); (MM_it 2,MM_it 5); (MM_it 3,MM_it 1); (MM_it 4,MM_it
        6); (MM_it 5,MM_it 7); (MM_it 6,MM_it 17); (MM_it 7,MM_it 20); (MM_it 8,MM_it 19); (MM_it 9,MM_it
        18)]) dv)
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it
        6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{}) ({MM_it 1; MM_it
        2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it 8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15;
        MM_it 16},{MM_it 18; MM_it 19}))
Proof
  rpt strip_tac >>
  irule fagt_10_20_c1_aux_c1_cstep >>
  REWRITE_TAC[fagt_10_16_c2_aux_W_okP, fagt_10_20_c1_aux_c1_okX4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okE4 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okX1 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okX >> first_assum ACCEPT_TAC) >>
  gvs[c1020a_vals_def] >>
  simp[c1016k_cm_def, c1016k_pc_def, mm_fn_def, mm_exchangeParameter_F_def, mm_exchangeParameter_typ_def, c1020a_F_def, c1020a_ty_def,
       DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[EXTENSION] >> eq_tac >> strip_tac >> simp[]
QED

(* aux for 10.20-c1: step 5 of the join, P2 => X by addParameter *)
Theorem fagt_10_20_c1_aux_c1_s5:
  !d c2 a b e p1 q1 p2 q2 dv.
    is_alg mm_sig d /\
    (!s1 s2. s1 IN mm_SD /\ s2 IN mm_SD /\ s1 <> s2 ==> DISJOINT (d.carrier s1) (d.carrier s2)) /\
    c1020a_vals d c2 a b e p1 q1 p2 q2 /\
    is_hom mm_sig mm_T d (\s x. if x IN mm_T.carrier s then dv x else ARB) /\
    dv mm_vn = b /\ dv mm_n1 = e /\ dv mm_vp = p1 /\ dv mm_vk = q1 ==>
    attr_dpo_step mm_sig mm_SD I mm_TG
      mm_T
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}, mm_ty mm_T mm_addParameter_typ (mm_gr
        mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9}
        {MM_it 10}, mm_ty mm_T mm_addParameter_typ (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3}
        {MM_it 5; MM_it 6} {MM_it 7; MM_it 8; MM_it 9} {MM_it 10}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (mm_inc mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it
        9} {MM_it 11; MM_it 15; MM_it 16} {MM_it 18})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {MM_it 4} {}) (mm_fn [(MM_it
        1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it 4,MM_it 11); (MM_it 5,MM_it 6); (MM_it
        6,MM_it 8); (MM_it 7,MM_it 12); (MM_it 8,MM_it 13); (MM_it 9,MM_it 14); (MM_it 10,MM_it 19)]) dv)
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it
        9} {MM_it 15; MM_it 16} {MM_it 18})
      (((mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}, mm_T), mm_ty mm_T mm_addParameter_typ
        (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2} {} {} {})), (c1016k_mor mm_T (mm_gr mm_T
        mm_addParameter_F {MM_it 1; MM_it 2} {} {} {}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it
        3,MM_it 4); (MM_it 4,MM_it 11); (MM_it 5,MM_it 6); (MM_it 6,MM_it 8); (MM_it 7,MM_it 12); (MM_it
        8,MM_it 13); (MM_it 9,MM_it 14); (MM_it 10,MM_it 19)]) dv, c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2)
        c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 5} {MM_it 7; MM_it 9} {MM_it 15; MM_it 16} {MM_it 18}))
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it
        9},{MM_it 15; MM_it 16},{MM_it 18}) ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it 9},{MM_it 11;
        MM_it 15; MM_it 16},{MM_it 18}))
      (c1020a_ob d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty {MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5} {MM_it
        6; MM_it 7; MM_it 8; MM_it 9} {MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16} {MM_it 18; MM_it 19})
      (c1016k_mor mm_T (mm_gr mm_T mm_addParameter_F {MM_it 1; MM_it 2; MM_it 3} {MM_it 5; MM_it 6} {MM_it 7;
        MM_it 8; MM_it 9} {MM_it 10}) (mm_fn [(MM_it 1,MM_it 1); (MM_it 2,MM_it 2); (MM_it 3,MM_it 4); (MM_it
        4,MM_it 11); (MM_it 5,MM_it 6); (MM_it 6,MM_it 8); (MM_it 7,MM_it 12); (MM_it 8,MM_it 13); (MM_it
        9,MM_it 14); (MM_it 10,MM_it 19)]) dv)
      (c1020a_in d (c1020a_F c2 a b e p1 q1 p2 q2) c1020a_ty ({MM_it 1; MM_it 2; c2; MM_it 5},{MM_it 7; MM_it
        9},{MM_it 15; MM_it 16},{MM_it 18}) ({MM_it 1; MM_it 2; c2; MM_it 4; MM_it 5},{MM_it 6; MM_it 7; MM_it
        8; MM_it 9},{MM_it 12; MM_it 13; MM_it 14; MM_it 15; MM_it 16},{MM_it 18; MM_it 19}))
Proof
  rpt strip_tac >>
  irule fagt_10_20_c1_aux_c1_cstep >>
  REWRITE_TAC[fagt_10_16_c2_aux_W_okP, fagt_10_20_c1_aux_c1_okX4] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okE5 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okP2 >> first_assum ACCEPT_TAC) >>
  TRY (irule fagt_10_20_c1_aux_c1_okX >> first_assum ACCEPT_TAC) >>
  gvs[c1020a_vals_def] >>
  simp[c1016k_cm_def, c1016k_pc_def, mm_fn_def, mm_addParameter_F_def, mm_addParameter_typ_def, c1020a_F_def, c1020a_ty_def,
       DISJ_IMP_THM, FORALL_AND_THM] >>
  rw[EXTENSION] >> eq_tac >> strip_tac >> simp[]
QED
