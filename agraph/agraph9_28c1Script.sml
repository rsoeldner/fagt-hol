Theory agraph9_28c1

Ancestors agraph9_28c1d agraph9_28c1c agraph9_28c1b agraph9_28c1a agraph9_24 hlr5_20 agraph10_16c3a agraph12_2c3 agraph9_23 agraph9_19u1 agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_6u1 agraph9_6u1a agraph8_12 agraph8_8 agraph8_6 agraph8_1 agraph4_11c8 catA_1 alist list pred_set

(* aux for 9.28-c1: m is in M'_2, injective on graph nodes and all kinds of edges *)
Theorem fagt_9_28_c1_aux_mM:
  c928_m IN agM2 mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_9_28_c1_aux_homs >> fs[LET_THM] >>
  simp[agM2_def] >> conj_tac
  >- (PURE_REWRITE_TAC[c928_m_def] >> fs[c928_m_def])
  >> simp[c928_m_def, c928_E_def, c96_AG2_def, c1043_ob_def, c1043_mor_def, mm_gr_def,
          c928_F_def, c96_F_def, INJ_DEF]
QED

(* aux for 9.28-c1: (e_1, e_2) is in E'_2, jointly surjective on graph nodes and all kinds of edges *)
Theorem fagt_9_28_c1_aux_eE:
  (c928_e1, c928_e2) IN agE2p mm_sig mm_SD I mm_TG
Proof
  assume_tac fagt_9_28_c1_aux_homs >> fs[LET_THM] >>
  simp[agE2p_def] >> rpt conj_tac
  >- fs[c928_e1_def]
  >- fs[c928_e2_def]
  >- simp[c928_e1_def, c928_e2_def]
  >> simp[c928_e1_def, c928_e2_def, c928_E_def, c1043_ob_def, f923_jsurj_def, c1043_mor_def,
          mm_gr_def, mm_addClass_R_def, mm_addParameter_L_def, mm_addClass_F_def,
          mm_addParameter_F_def, c928_F_def, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

(* Claim 9.28-c1 p204 l11 | deps: Def 9.24, Def 9.20, Fact 5.29, Ex 9.6, Ex 8.9 | proof: book *)
Theorem fagt_9_28_c1:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG ;
      R1 = ((mm_addClass_R,mm_T),mm_addClass_tR) ;
      K1 = ((mm_addClass_K,mm_T),mm_addClass_tK) ;
      L1 = ((mm_addClass_L,mm_T),mm_addClass_tL) ;
      L2 = ((mm_addParameter_L,mm_T),mm_addParameter_tL) ;
      K2 = ((mm_addParameter_K,mm_T),mm_addParameter_tK) ;
      R2 = ((mm_addParameter_R,mm_T),mm_addParameter_tR) ;
      n2 = (R1, (c1043_mor mm_T mm_addClass_R (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv,
                 c96_AG2)) ;
      m3 = (L2, (c1043_mor mm_T mm_addParameter_L
                   (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                   (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                   (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                        else if e = MM_it 8 then MM_it 10 else MM_it 11)
                   (\e. MM_it 12) (c96_dv 1), c96_AG2))
  in
    (* (e_1, e_2) with m is the E'-M' pair factorization of n_2 and m_3 *)
    (c928_e1, c928_e2) IN agE2p mm_sig mm_SD I mm_TG /\
    c928_m IN agM2 mm_sig mm_SD I mm_TG /\
    C.comp R1 c928_E c96_AG2 c928_m c928_e1 = n2 /\
    C.comp L2 c928_E c96_AG2 c928_m c928_e2 = m3 /\
    (* the pushout complements C_1 and C_2 *)
    c928_C1 IN C.obj /\ c928_k1 IN C.hom K1 c928_C1 /\ c928_f1 IN C.hom c928_C1 c928_E /\
    is_pushout C (K1,R1,c928_C1,c928_E) ((K1,(mm_addClass_k,R1)), c928_k1) (c928_f1, c928_e1) /\
    c928_C2 IN C.obj /\ c928_k2 IN C.hom K2 c928_C2 /\ c928_f2 IN C.hom c928_C2 c928_E /\
    is_pushout C (K2,L2,c928_C2,c928_E) ((K2,(mm_addParameter_k,L2)), c928_k2) (c928_f2, c928_e2) /\
    (* hence E is an E-dependency relation *)
    is_E_dependency_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
      (L1, K1, R1, (K1,(mm_addClass_k,L1)), (K1,(mm_addClass_k,R1)))
      (L2, K2, R2, (K2,(mm_addParameter_k,L2)), (K2,(mm_addParameter_k,R2)))
      c928_E c928_e1 c928_e2
Proof
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  assume_tac fagt_9_28_c1_aux_homs >> assume_tac fagt_9_28_c1_aux_objs >>
  assume_tac fagt_9_28_c1_aux_tprods >> fs[LET_THM] >>
  simp[fagt_9_28_c1_aux_mM, fagt_9_28_c1_aux_eE, fagt_9_28_c1_aux_me1, fagt_9_28_c1_aux_me2,
       fagt_9_28_c1_aux_po1, fagt_9_28_c1_aux_po2, fagt_9_24_def, fagt_5_20_def] >>
  rpt conj_tac
  >- (irule fagt_9_28_c1_aux_prod >> first_assum ACCEPT_TAC)
  >- (irule fagt_9_28_c1_aux_prod >> first_assum ACCEPT_TAC)
  >- metis_tac[fagt_9_28_c1_aux_po1]
  >> metis_tac[fagt_9_28_c1_aux_po2]
QED
