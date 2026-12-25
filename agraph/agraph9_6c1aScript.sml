Theory agraph9_6c1a

Ancestors agraph10_4c3 agraph10_4c3c agraph10_4c3b agraph10_4c3a agraph9_15c1 agraph9_14 agraph9_6u1 agraph9_6u1a agraph9_2 agraph9_1 agraph8_12 agraph8_10 agraph8_9c2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_1 catA_1 alist list pred_set

(* aux for 9.6-c1: the assignment of the i-th addParameter step: n to i-1, p to p_i, k to in, or return for i = 3 *)
Definition c96_asg_def:
  c96_asg (i:num) s v =
    case s of
      DS_nat => V_nat (i - 1)
    | DS_string => if v = MV_p then V_string [41; 52 + i] else c915_asg s v
    | DS_pDK => V_pdk (if i = 3 then PK_return else PK_in)
    | DS_char => V_char 0
End

(* aux for 9.6-c1: evaluation of the terms of mm_T in mm_D under c96_asg i *)
Definition c96_dv_def:
  c96_dv i x = MM_val (ext_asg fagt_8_5_c2 (c96_asg i) (mm_untm x))
End

(* aux for 9.6-c1: evaluation under c96_asg i is a homomorphism from mm_T to mm_D *)
Theorem fagt_9_6_c1_aux_dvhom:
  !i. i < 10 ==>
    is_hom mm_sig mm_T mm_D (\s x. if x IN mm_T.carrier s then c96_dv i x else ARB)
Proof
  rpt strip_tac >>
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  qspecl_then [`MM_tm`, `mm_untm`, `MM_val`, `mm_unval`, `term_alg dsig mm_X`, `fagt_8_5_c2`,
               `b16_bar dsig mm_X fagt_8_5_c2 (c96_asg i)`, `c96_dv i`] mp_tac
    fagt_9_15_c1_aux_lifthom >>
  REWRITE_TAC[GSYM mm_T_def, GSYM mm_D_def] >> disch_then irule >>
  simp[mm_untm_def, mm_unval_def] >> conj_tac
  >- (simp[c96_dv_def, mm_untm_def, b16_bar_def] >> rw[] >> fs[fagt_B_15_def])
  >> irule fagt_B_16_aux_hom >> simp[] >>
  Cases >> simp[mm_X_def, c96_asg_def, c915_asg_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  rw[] >> simp[c915_add_def, c915_nat_def]
QED

(* aux for 9.6-c1: the values of addParameter's terms under c96_dv i *)
Theorem fagt_9_6_c1_aux_dvval:
  !i. 0 < i ==>
    c96_dv i mm_vn = MM_val (V_nat (i - 1)) /\ c96_dv i mm_n1 = MM_val (V_nat i) /\
    c96_dv i mm_vp = MM_val (V_string [41; 52 + i]) /\
    c96_dv i mm_vk = MM_val (V_pdk (if i = 3 then PK_return else PK_in))
Proof
  simp[c96_dv_def, mm_vn_def, mm_n1_def, mm_vp_def, mm_vk_def, mm_untm_def, fagt_B_14_def,
       c96_asg_def, fagt_9_15_c1_aux_zero, fagt_10_4_c3_aux_ops]
QED
