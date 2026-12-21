Theory hlr6_25

Ancestors hlr6_24 hlr6_25c2 hlr6_25c1 hlr5_4 hlr5_2 hlr5_1 algC_1 algC_1u1 catA_1 catA_1b

(* Lem 6.25 p144 l48 | deps: Def 6.24, Lem C.1, Def C.1-u1, Def 5.2, Def 5.4, Claim 6.25-c1 | proof: book *)
Theorem fagt_6_25:
  !(C : ('o,'m) cat) M P.
    is_category C /\ is_ahs C M P /\
    terminating (\G H. ?p D d. p IN P /\ is_direct_trans C M p (G,D,H) d) /\
    is_locally_confluent C M P ==>
    is_confluent C M P
Proof
  rpt strip_tac >>
  `!G H1 H2. is_transformation_P C M P G H1 /\ is_transformation_P C M P G H2 ==>
             ?X. is_transformation_P C M P H1 X /\ is_transformation_P C M P H2 X` suffices_by
    (simp[fagt_6_24_global_def, fagt_6_24_def] >> metis_tac[]) >>
  qspecl_then [`\G H. ?p D d. p IN P /\ is_direct_trans C M p (G,D,H) d`,
               `\G. !H1 H2. is_transformation_P C M P G H1 /\
                            is_transformation_P C M P G H2 ==>
                            ?X. is_transformation_P C M P H1 X /\
                                is_transformation_P C M P H2 X`]
    mp_tac fagt_C_1 >>
  BETA_TAC >> disch_then match_mp_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `H1 IN C.obj /\ H2 IN C.obj` by metis_tac[fagt_6_25_c2_aux_tgt_obj] >>
  `(n IN C.obj /\ H1 IN C.obj /\ objs_iso C n H1) \/
   ?K1 p D d. p IN P /\ is_direct_trans C M p (n,D,K1) d /\
             is_transformation_P C M P K1 H1` by
    metis_tac[is_transformation_P_cases]
  >- (`objs_iso C H1 n` by metis_tac[fagt_6_25_c1_aux_iso_sym] >>
      `is_transformation_P C M P H1 n` by metis_tac[is_transformation_P_rules] >>
      `is_transformation_P C M P H1 H2` by metis_tac[fagt_6_25_c1] >>
      `is_transformation_P C M P H2 H2` by
        metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl] >>
      metis_tac[]) >>
  `(n IN C.obj /\ H2 IN C.obj /\ objs_iso C n H2) \/
   ?K2 p' D' d'. p' IN P /\ is_direct_trans C M p' (n,D',K2) d' /\
                 is_transformation_P C M P K2 H2` by
    metis_tac[is_transformation_P_cases]
  >- (`objs_iso C H2 n` by metis_tac[fagt_6_25_c1_aux_iso_sym] >>
      `is_transformation_P C M P H2 n` by metis_tac[is_transformation_P_rules] >>
      `is_transformation_P C M P H2 H1` by metis_tac[fagt_6_25_c1] >>
      `is_transformation_P C M P H1 H1` by
        metis_tac[is_transformation_P_rules, fagt_6_25_c1_aux_iso_refl] >>
      metis_tac[]) >>
  `?X0. is_transformation_P C M P K1 X0 /\ is_transformation_P C M P K2 X0` by
    (qpat_x_assum `is_locally_confluent C M P`
       (strip_assume_tac o REWRITE_RULE [fagt_6_24_local_def]) >>
     first_x_assum match_mp_tac >> metis_tac[]) >>
  `?G1. is_transformation_P C M P H1 G1 /\ is_transformation_P C M P X0 G1` by
    (first_x_assum (qspec_then `K1` mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then match_mp_tac >> metis_tac[]) >>
  `is_transformation_P C M P K2 G1` by metis_tac[fagt_6_25_c1] >>
  `?G2. is_transformation_P C M P G1 G2 /\ is_transformation_P C M P H2 G2` by
    (first_x_assum (qspec_then `K2` mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then match_mp_tac >> metis_tac[]) >>
  metis_tac[fagt_6_25_c1]
QED
