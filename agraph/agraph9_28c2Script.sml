Theory agraph9_28c2

Ancestors agraph9_28c2b agraph9_28c2c agraph9_28c2a agraph9_28c1 agraph9_28c1d agraph9_28c1c agraph9_28c1b agraph9_28c1a agraph10_14 agraph8_16 agraph11_5 agraph10_16c3a agraph9_26 agraph9_25 agraph9_24 agraph9_6c1b agraph9_6c1a agraph10_4c3a agraph9_6u1 agraph9_6u1a agraph9_19u1 agraph9_2 agraph9_1 agraph8_8 agraph8_6 agraph4_11c8 hlr5_23a hlr5_21 agraph11_3 hlr5_1 catA_1 pred_set

(* aux for 9.28-c2: the M of Def 9.19 is the M of 4.11-c8 *)
Theorem fagt_9_28_c2_aux_M:
  ag919_M mm_sig mm_SD I mm_TG = atg_M mm_sig mm_SD I mm_TG
Proof
  metis_tac[fagt_8_16_aux_10, fagt_11_5_ag_def]
QED

(* aux for 9.28-c2: terms for the proof of the claim *)
local
  open pairSyntax
  val (_, a2) = strip_comb (concl fagt_9_6_c1_aux_s2)
  val (_, a3) = strip_comb (concl fagt_9_6_c1_aux_s3)
  fun obj p a = let val (g,t) = dest_pair p in mk_pair (mk_pair (g, el 5 a), t) end
  fun mt a = mk_pair (obj (el 6 a) a, mk_pair (el 12 a, el 11 a))
  fun nt a = mk_pair (obj (el 8 a) a, mk_pair (el 17 a, el 16 a))
in
  val c928_D1 = el 13 a2  val c928_D2 = el 13 a3
  val c928_t1 = list_mk_pair [mt a2, el 14 a2, nt a2, el 15 a2, el 18 a2]
  val c928_t2 = list_mk_pair [mt a3, el 14 a3, nt a3, el 15 a3, el 18 a3]
end

val c928_C = ``AGraphs_ATG mm_sig mm_SD I mm_TG``;
val c928_p1 = ``(((mm_addClass_L,mm_T),mm_addClass_tL), ((mm_addClass_K,mm_T),mm_addClass_tK),
   ((mm_addClass_R,mm_T),mm_addClass_tR),
   (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_L,mm_T),mm_addClass_tL))),
   (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_R,mm_T),mm_addClass_tR))))``;
val c928_p2 = ``(((mm_addParameter_L,mm_T),mm_addParameter_tL), ((mm_addParameter_K,mm_T),mm_addParameter_tK),
   ((mm_addParameter_R,mm_T),mm_addParameter_tR),
   (((mm_addParameter_K,mm_T),mm_addParameter_tK),
    (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
   (((mm_addParameter_K,mm_T),mm_addParameter_tK),
    (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR))))``;
val c928_constr = ``is_E_concurrent_constr ^c928_C (ag919_M mm_sig mm_SD I mm_TG)
   (agE2p mm_sig mm_SD I mm_TG) ^c928_p1 ^c928_p2 c928_E c928_e1 c928_e2
   (c928_C1,c928_C2,c928_k1,c928_k2,c928_f1,c928_f2)
   (c928_kk1,c928_kk2,(^c928_C).id c928_C1,c928_rC,c928_k1,c928_q2)
   (c928_C1,c928_Ks,c928_Rs,c928_kk1,c928_r)``;
val c928_rel = ``is_E_related_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
   ^c928_p1 ^c928_p2 c928_E c928_e1 c928_e2
   (c96_AG1,^c928_D1,c96_AG2) ^c928_t1 (^c928_D2,c96_AG3) ^c928_t2``;

(* aux for 9.28-c2: the synthesis applied to the construction and the E-related sequence *)
Theorem fagt_9_28_c2_aux_dt:
  ^c928_constr /\ ^c928_rel ==>
  ?D m k n f g.
    is_direct_trans (AGraphs_ATG mm_sig mm_SD I mm_TG) (ag919_M mm_sig mm_SD I mm_TG)
      (c928_C1, c928_Ks, c928_Rs, c928_kk1, c928_r) (c96_AG1,D,c96_AG3) (m,k,n,f,g)
Proof
  strip_tac >> irule fagt_9_28_c2_aux_synth >>
  first_assum (irule_at Any) >> first_assum (irule_at Any) >>
  simp[fagt_9_28_c2_aux_prods]
QED

(* aux for 9.28-c2: continue only when the conclusion mentions the constant c *)
fun c928_concl c (g as (_,w)) =
  if can (find_term (same_const c)) w then ALL_TAC g else NO_TAC g;

(* Claim 9.28-c2 p204 l58 | deps: Def 9.24, Def 9.25, Thm 9.26, Fact 5.29, Ex 9.6 | proof: book *)
Theorem fagt_9_28_c2:
  let C = AGraphs_ATG mm_sig mm_SD I mm_TG ;
      M = ag919_M mm_sig mm_SD I mm_TG ;
      L1 = ((mm_addClass_L,mm_T),mm_addClass_tL) ;
      K1 = ((mm_addClass_K,mm_T),mm_addClass_tK) ;
      R1 = ((mm_addClass_R,mm_T),mm_addClass_tR) ;
      L2 = ((mm_addParameter_L,mm_T),mm_addParameter_tL) ;
      K2 = ((mm_addParameter_K,mm_T),mm_addParameter_tK) ;
      R2 = ((mm_addParameter_R,mm_T),mm_addParameter_tR) ;
      p1 = (L1, K1, R1, (K1,(mm_addClass_k,L1)), (K1,(mm_addClass_k,R1))) ;
      p2 = (L2, K2, R2, (K2,(mm_addParameter_k,L2)), (K2,(mm_addParameter_k,R2))) ;
      m2 = (L1, (c1043_mor mm_T mm_addClass_L (\v. MM_it 4) (\e. e) (\e. MM_it 5) (\e. e) c915_dv,
                 c96_AG1)) ;
      m3 = (L2, (c1043_mor mm_T mm_addParameter_L
                   (\v. if v = MM_it 1 then MM_it 1 else if v = MM_it 2 then MM_it 4 else MM_it 6)
                   (\e. if e = MM_it 5 then MM_it 7 else MM_it 8)
                   (\e. if e = MM_it 4 then MM_it 3 else if e = MM_it 7 then MM_it 9
                        else if e = MM_it 8 then MM_it 10 else MM_it 11)
                   (\e. MM_it 12) (c96_dv 1), c96_AG2)) ;
      Ks = FST (FST c928_Ks) ;
      Rs = FST (FST c928_Rs)
  in
    (* L* = C_1: pushout (3) of C_1 <- K_1 -> L_1, with l_1 the identity *)
    is_pushout C (K1,L1,c928_C1,c928_C1) ((K1,(mm_addClass_k,L1)), c928_k1)
      (C.id c928_C1, c928_k1) /\
    (* R*: pushout (4) of C_2 <- K_2 -> R_2 *)
    is_pushout C (K2,R2,c928_C2,c928_Rs) ((K2,(mm_addParameter_k,R2)), c928_k2)
      (c928_rC, c928_q2) /\
    (* K*: pullback of C_1 -> E <- C_2 *)
    is_pullback C (c928_Ks,c928_C1,c928_C2,c928_E) (c928_f2,c928_f1) (c928_kk1,c928_kk2) /\
    (* K* = {1:Method}, no edges *)
    Ks.VG = {MM_it 1} /\ Ks.EG = {} /\ Ks.ENA = {} /\ Ks.EEA = {} /\
    (* R* = {1:Method, 6:Parameter, 4:Class; param 7: 1 -> 6, type 8: 6 -> 4} *)
    Rs.VG = {MM_it 1; MM_it 4; MM_it 6} /\ Rs.EG = {MM_it 7; MM_it 8} /\
    Rs.sourceG (MM_it 7) = MM_it 1 /\ Rs.targetG (MM_it 7) = MM_it 6 /\
    Rs.sourceG (MM_it 8) = MM_it 6 /\ Rs.targetG (MM_it 8) = MM_it 4 /\
    (* noOfPars 9, pname 10, kind 11, cname 5, order 12 with values in the (2) and (1) copies *)
    Rs.ENA = {MM_it 5; MM_it 9; MM_it 10; MM_it 11} /\ Rs.EEA = {MM_it 12} /\
    Rs.sourceNA (MM_it 9) = MM_it 1 /\ Rs.targetNA (MM_it 9) = c928_din INR mm_n1 /\
    Rs.sourceNA (MM_it 10) = MM_it 6 /\ Rs.targetNA (MM_it 10) = c928_din INR mm_vp /\
    Rs.sourceNA (MM_it 11) = MM_it 6 /\ Rs.targetNA (MM_it 11) = c928_din INR mm_vk /\
    Rs.sourceNA (MM_it 5) = MM_it 4 /\ Rs.targetNA (MM_it 5) = c928_din INL mm_vptype /\
    Rs.sourceEA (MM_it 12) = MM_it 7 /\ Rs.targetEA (MM_it 12) = c928_din INR mm_n1 /\
    (* addClass *_E addParameter is L* <- K* -> R* *)
    is_E_concurrent_production_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
      p1 p2 c928_E c928_e1 c928_e2 (c928_C1, c928_Ks, c928_Rs, c928_kk1, c928_r) /\
    (* AG_1 => AG_2 => AG_3 of Ex 9.6 with matches m_2, m_3 is E-related *)
    (?D1 k1 n1 f1 g1 D2 k2 n2 f2 g2.
       is_E_related_AGraphs_ATG mm_sig mm_SD I mm_TG (agE2p mm_sig mm_SD I mm_TG)
         p1 p2 c928_E c928_e1 c928_e2
         (c96_AG1,D1,c96_AG2) (m2,k1,n1,f1,g1) (D2,c96_AG3) (m3,k2,n2,f2,g2)) /\
    (* AG_1 => AG_3 via the E-concurrent production *)
    ?D m k n f g.
      is_direct_trans C M (c928_C1, c928_Ks, c928_Rs, c928_kk1, c928_r)
        (c96_AG1,D,c96_AG3) (m,k,n,f,g)
Proof
  `is_category ^c928_C` by
    (irule fagt_11_3_aux_cat >> strip_assume_tac fagt_9_6_u1_aux_norm >> simp[]) >>
  assume_tac fagt_9_28_c1 >> assume_tac fagt_9_28_c1_aux_homs >>
  assume_tac fagt_9_28_c2_aux_homs >> assume_tac fagt_9_28_c1_aux_objs >>
  assume_tac fagt_9_28_c2_aux_objs >> fs[LET_THM, fagt_9_24_def] >>
  `(^c928_C).id c928_C1 IN (^c928_C).hom c928_C1 c928_C1` by fs[fagt_2_10_def] >>
  `c928_k1 IN (^c928_C).hom ((mm_addClass_L,mm_T),mm_addClass_tL) c928_C1` by
    fs[fagt_9_28_c2_aux_LK] >>
  `^c928_constr` by
    (simp[fagt_5_23_aux_constr_def, fagt_9_28_c2_aux_lcomp, fagt_9_28_c2_aux_rcomp,
          fagt_9_28_c2_aux_sprod, fagt_9_28_c2_aux_po3, fagt_9_28_c2_aux_po4,
          fagt_9_28_c2_aux_kpb, fagt_9_28_c1_aux_po1, fagt_9_28_c1_aux_po2]) >>
  `^c928_rel` by
    (assume_tac (MATCH_MP fagt_10_14_aux_step fagt_9_6_c1_aux_s2) >>
     assume_tac (MATCH_MP fagt_10_14_aux_step fagt_9_6_c1_aux_s3) >>
     fs[GSYM fagt_9_28_c2_aux_M] >>
     simp[fagt_9_25_related_def, fagt_5_21_related_def, fagt_9_24_def] >>
     qexistsl_tac [`c928_C1`,`c928_C2`,`c928_k1`,`c928_k2`,`c928_f1`,`c928_f2`,
                   `c928_c1`,`c928_c2`,`c928_m`] >>
     simp[fagt_9_28_c1_aux_po1, fagt_9_28_c1_aux_po2, fagt_9_28_c2_aux_poc1,
          fagt_9_28_c2_aux_poc2, fagt_9_28_c2_aux_cs1, fagt_9_28_c2_aux_cs2,
          fagt_9_28_c1_aux_me1, fagt_9_28_c1_aux_me2]) >>
  `?D m k n f g.
     is_direct_trans (AGraphs_ATG mm_sig mm_SD I mm_TG) (ag919_M mm_sig mm_SD I mm_TG)
       (c928_C1, c928_Ks, c928_Rs, c928_kk1, c928_r) (c96_AG1,D,c96_AG3) (m,k,n,f,g)` by
    (irule fagt_9_28_c2_aux_dt >> conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >>
  rpt conj_tac >>
  TRY (c928_concl ``is_direct_trans`` >> metis_tac[]) >>
  TRY (ACCEPT_TAC fagt_9_28_c2_aux_po3 ORELSE ACCEPT_TAC fagt_9_28_c2_aux_po4 ORELSE
       ACCEPT_TAC fagt_9_28_c2_aux_kpb) >>
  TRY (c928_concl ``is_E_concurrent_production_AGraphs_ATG`` >>
       simp[fagt_9_25_def, fagt_5_21_def] >> fs[fagt_5_23_aux_constr_def] >> metis_tac[]) >>
  TRY (c928_concl ``is_E_related_AGraphs_ATG`` >> metis_tac[]) >>
  TRY (c928_concl ``is_direct_trans`` >> first_assum ACCEPT_TAC) >>
  simp[c928_Ks_def, c928_Rs_def, c1043_ob_def, mm_gr_def, c928_F_def, c928_F2_def,
       mm_fn_def, fagt_9_28_c1_aux_dval]
QED
