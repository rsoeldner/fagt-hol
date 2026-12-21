Theory hlr6_25c2

Ancestors hlr6_25c1 hlr5_4 hlr5_2 hlr5_1 catA_1 catA_1b

(* aux for 6.25-c2: the result of a transformation is an object *)
Theorem fagt_6_25_c2_aux_tgt_obj:
  !C0 M0 P0 G0 H0. is_transformation_P C0 M0 P0 G0 H0 ==> H0 IN C0.obj
Proof
  ho_match_mp_tac is_transformation_P_ind >> rpt strip_tac
QED

(* Claim 6.25-c2 p144 l48 | deps: Def 5.2, Def 5.4, Claim 6.25-c1 | proof: own *)
Theorem fagt_6_25_c2:
  !(C : ('o,'m) cat) M P G G' H.
    is_category C /\ is_ahs C M P /\ G' IN C.obj /\ objs_iso C G G' ==>
    (* one step, same production *)
    (!p D d. p IN P /\ is_direct_trans C M p (G,D,H) d ==>
       ?H' D' d'. is_direct_trans C M p (G',D',H') d' /\
                  H' IN C.obj /\ objs_iso C H H') /\
    (* any number of steps *)
    (G IN C.obj /\ is_transformation_P C M P G H ==>
       ?H'. is_transformation_P C M P G' H' /\
            H' IN C.obj /\ objs_iso C H H')
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      `G IN C.obj /\ H IN C.obj` by metis_tac[fagt_6_25_c1_aux_dt_obj] >>
      `?d'. is_direct_trans C M p (G',D,H) d'` by
        metis_tac[fagt_6_25_c1_aux_direct_iso_objs] >>
      qexistsl_tac [`H`, `D`, `d'`] >>
      metis_tac[fagt_6_25_c1_aux_iso_refl]) >>
  strip_tac >>
  `H IN C.obj` by metis_tac[fagt_6_25_c2_aux_tgt_obj] >>
  `objs_iso C G' G` by metis_tac[fagt_6_25_c1_aux_iso_sym] >>
  `is_transformation_P C M P G' G` by metis_tac[is_transformation_P_rules] >>
  qexists_tac `H` >>
  metis_tac[fagt_6_25_c1, fagt_6_25_c1_aux_iso_refl]
QED
