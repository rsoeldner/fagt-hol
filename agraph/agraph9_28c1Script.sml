Theory agraph9_28c1

Ancestors agraph9_28c1a agraph9_24 agraph9_6c1b agraph9_6c1a agraph9_6u1 agraph9_6u1a agraph10_16c3a agraph12_2c3 agraph10_4c3a agraph9_17u1 algB_16 algB_15 algB_1 catA_1 pred_set

(* Claim 9.28-c1 p204 l11 | deps: Def 9.24, Def 9.23, Ex 9.22, Claim 9.6-c1, Def 5.20 | proof: book *)
Theorem fagt_9_28_c1:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG;
      L1 = ((mm_addClass_L,mm_T),mm_addClass_tL); K1 = ((mm_addClass_K,mm_T),mm_addClass_tK);
      R1 = ((mm_addClass_R,mm_T),mm_addClass_tR);
      l1 = (K1,(mm_addClass_k,L1)); r1 = (K1,(mm_addClass_k,R1));
      L2 = ((mm_addParameter_L,mm_T),mm_addParameter_tL);
      K2 = ((mm_addParameter_K,mm_T),mm_addParameter_tK);
      R2 = ((mm_addParameter_R,mm_T),mm_addParameter_tR);
      l2 = (K2,(mm_addParameter_k,L2)); r2 = (K2,(mm_addParameter_k,R2));
      n2 = (R1, (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv,
                 c96_AG2));
      m3 = (L2, (c1043_mor mm_T mm_addParameter_L
                   (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                   (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                   (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                        else if e = MM_it 8 then MM_it 10 else MM_it 11)
                   (\e. MM_it 12) (c96_dv 1), c96_AG2))
  in
  (* the data algebra of E is a sortwise bijective copy of T_DSIG(X+X) *)
  (!s. BIJ (MM_tm o c928_enc) ((term_alg dsig (varsum mm_X mm_X)).carrier s)
           (c928_T.carrier (MM_sort s))) /\
  (!x. (!s. x <> MM_sort s) ==> c928_T.carrier x = {}) /\
  (* E-M' pair factorization of (n_2, m_3) *)
  (c928_e1,c928_e2) IN agE2p mm_sig mm_SD I mm_TG /\
  c928_m IN C.hom c928_E c96_AG2 /\ c928_m IN agM2 mm_sig mm_SD I mm_TG /\
  C.comp R1 c928_E c96_AG2 c928_m c928_e1 = n2 /\
  C.comp L2 c928_E c96_AG2 c928_m c928_e2 = m3 /\
  (* the pushouts (1) and (2) with the complements C_1, C_2 *)
  c928_C1 IN C.obj /\ c928_C2 IN C.obj /\
  is_pushout C (K1,R1,c928_C1,c928_E) (r1,c928_k1) (c928_f1,c928_e1) /\
  is_pushout C (K2,L2,c928_C2,c928_E) (l2,c928_k2) (c928_f2,c928_e2) /\
  is_E_dependency_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
    (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) c928_E c928_e1 c928_e2
Proof
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_homs) >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_pos) >>
  mp_tac (SIMP_RULE bool_ss [LET_THM] fagt_9_28_c1_aux_comps) >>
  rpt strip_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (simp[fagt_9_28_c1_aux_objs, fagt_9_28_c1_aux_e2p, fagt_9_28_c1_aux_m2,
            fagt_9_28_c1_aux_dep, fagt_9_28_c1_aux_car] >> NO_TAC) >>
  simp[BIJ_DEF, INJ_DEF, SURJ_DEF, fagt_9_28_c1_aux_car] >>
  metis_tac[fagt_9_28_c1_aux_encinj]
QED
