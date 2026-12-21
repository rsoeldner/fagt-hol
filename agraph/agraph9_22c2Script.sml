Theory agraph9_22c2

Ancestors agraph9_22u5 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 pred_set list

(* aux for 9.22-c2: constructor behaviour of the term algebra *)
Theorem fagt_9_22_c2_aux_ops:
  nat_T.opfn NAT_zero [] = nat_t_zero /\
  nat_t_zero IN nat_T.carrier NAT_sort_nat /\
  (!t. t IN nat_T.carrier NAT_sort_nat ==>
       nat_T.opfn NAT_succ [t] = nat_t_succ t /\
       nat_t_succ t IN nat_T.carrier NAT_sort_nat) /\
  (!t u. t IN nat_T.carrier NAT_sort_nat /\ u IN nat_T.carrier NAT_sort_nat ==>
       nat_T.opfn NAT_add [t; u] = nat_t_add t u /\
       nat_t_add t u IN nat_T.carrier NAT_sort_nat)
Proof
  assume_tac fagt_9_22_u5_aux_wfsig >>
  `is_alg nat_sig nat_T` by simp[nat_T_def, fagt_B_16_aux_alg] >>
  `NAT_zero IN nat_sig.ops ([], NAT_sort_nat) /\
   NAT_succ IN nat_sig.ops ([NAT_sort_nat], NAT_sort_nat) /\
   NAT_add IN nat_sig.ops ([NAT_sort_nat; NAT_sort_nat], NAT_sort_nat)` by
    simp[nat_sig_def] >>
  `nat_T.opfn NAT_zero [] = nat_t_zero` by
    (simp[nat_T_def, nat_t_zero_def] >>
     qspecl_then [`nat_sig`,`nat_vars`,`NAT_zero`,`[]`,`NAT_sort_nat`,`[]`]
       mp_tac fagt_B_16_aux_opfn >> simp[]) >>
  `!t. t IN nat_T.carrier NAT_sort_nat ==>
       nat_T.opfn NAT_succ [t] = nat_t_succ t` by
    (rpt strip_tac >>
     qspecl_then [`nat_sig`,`nat_vars`,`NAT_succ`,`[NAT_sort_nat]`,`NAT_sort_nat`,`[t]`]
       mp_tac fagt_B_16_aux_opfn >>
     gvs[nat_T_def, nat_t_succ_def, fagt_B_16_aux_car]) >>
  `!t u. t IN nat_T.carrier NAT_sort_nat /\ u IN nat_T.carrier NAT_sort_nat ==>
       nat_T.opfn NAT_add [t; u] = nat_t_add t u` by
    (rpt strip_tac >>
     qspecl_then [`nat_sig`,`nat_vars`,`NAT_add`,`[NAT_sort_nat; NAT_sort_nat]`,
                  `NAT_sort_nat`,`[t; u]`] mp_tac fagt_B_16_aux_opfn >>
     simp[] >> impl_tac
     >- (rpt strip_tac >> `i = 0 \/ i = 1` by simp[] >>
         gvs[nat_T_def, fagt_B_16_aux_car]) >>
     simp[nat_T_def, nat_t_add_def]) >>
  `!w op args. op IN nat_sig.ops (w, NAT_sort_nat) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN nat_T.carrier (EL i w)) ==>
       nat_T.opfn op args IN nat_T.carrier NAT_sort_nat` by
    (rpt strip_tac >> qpat_x_assum `is_alg _ _` mp_tac >>
     simp[fagt_B_7_def] >> strip_tac >> first_x_assum irule >>
     qexists_tac `w` >> simp[]) >>
  `nat_t_zero IN nat_T.carrier NAT_sort_nat` by
    (first_x_assum (qspecl_then [`[]`,`NAT_zero`,`[]`] mp_tac) >> simp[]) >>
  simp[] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (first_x_assum (qspecl_then [`[NAT_sort_nat]`,`NAT_succ`,`[t]`] mp_tac) >>
      simp[])
  >- (first_x_assum (qspecl_then [`[NAT_sort_nat;NAT_sort_nat]`,`NAT_add`,`[t;u]`]
        mp_tac) >>
      simp[] >> disch_then match_mp_tac >> rpt strip_tac >>
      `i = 0 \/ i = 1` by simp[] >> gvs[])
QED

(* aux for 9.22-c2: a data homomorphism matching the two targets gives a morphism *)
Theorem fagt_9_22_c2_aux_mor:
  is_alg nat_sig D1 /\ is_alg nat_sig D2 /\
  is_hom nat_sig D1 D2 h /\
  D1.carrier NAT_sort_nat = C1 /\ D2.carrier NAT_sort_nat = C2 /\
  a IN C1 /\ h NAT_sort_nat a = b ==>
  ?fG. is_attr_gmor nat_sig nat_SD (nat_graph a C1) D1 (nat_graph b C2) D2 fG h
Proof
  strip_tac >>
  `!x. x IN C1 ==> h NAT_sort_nat x IN C2` by
    (rpt strip_tac >>
     qpat_assum `is_hom _ _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
     gvs[]) >>
  `b IN C2` by metis_tac[] >>
  qexists_tac `<| fVG := (\v. if v = 0n then 0n else ARB) ;
                  fVD := (\x. if x IN C1 then h NAT_sort_nat x else ARB) ;
                  fEG := (\e. ARB) ;
                  fENA := (\e. if e = 0n then 0n else ARB) ;
                  fEEA := (\e. ARB) |>` >>
  REWRITE_TAC[fagt_8_4_mor_def] >> rpt conj_tac
  >- (match_mp_tac fagt_9_22_u5_aux_graph >> simp[])
  >- (match_mp_tac fagt_9_22_u5_aux_graph >> simp[])
  >- (simp[fagt_8_1_egmor_def, nat_graph_def] >> rw[])
  >- first_assum ACCEPT_TAC
  >- simp[nat_SD_def]
QED

(* aux for 9.22-c2: the extension morphism evaluates as ext_asg on terms of sort nat *)
Theorem fagt_9_22_c2_aux_bar:
  !A g t. t IN nat_T.carrier NAT_sort_nat ==>
          b16_bar nat_sig nat_vars A g NAT_sort_nat t = ext_asg A g t
Proof
  simp[b16_bar_def, nat_T_def, fagt_B_16_aux_car]
QED

(* Claim 9.22-c2 p198 l1 | deps: Def 9.20, Def 8.4, Def B.13, Constr 9.22-u5 | proof: book *)
Theorem fagt_9_22_c2:
  !AG1 D1 AG2 D2 K DK AG3 D3.
    fagt_9_22_u5 = ((AG1,D1),(AG2,D2),(K,DK),(AG3,D3)) ==>
    (?fG fD. is_attr_gmor nat_sig nat_SD AG1 D1 AG3 D3 fG fD /\
             fD NAT_sort_nat (nat_t_var 0) = 2n) /\
    (?fG fD. is_attr_gmor nat_sig nat_SD AG2 D2 AG3 D3 fG fD /\
             fD NAT_sort_nat (nat_t_var 1) = 1n) /\
    (?fG fD. is_attr_gmor nat_sig nat_SD AG1 D1 K DK fG fD /\
             fD NAT_sort_nat (nat_t_var 0) = nat_t_succ nat_t_zero) /\
    (?fG fD. is_attr_gmor nat_sig nat_SD AG2 D2 K DK fG fD /\
             fD NAT_sort_nat (nat_t_var 1) = nat_t_zero) /\
    (!tau. tau NAT_sort_nat 0 IN DK.carrier NAT_sort_nat /\
           tau NAT_sort_nat 1 IN DK.carrier NAT_sort_nat ==>
           (ext_asg DK tau (nat_t_add nat_t_zero (nat_t_var 0)) =
            ext_asg DK tau (nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero)) <=>
            tau NAT_sort_nat 0 = nat_t_succ nat_t_zero /\
            tau NAT_sort_nat 1 = nat_t_zero)) /\
    (!fG fD. ~is_attr_gmor nat_sig nat_SD K DK AG3 D3 fG fD)
Proof
  rpt gen_tac >> strip_tac >>
  assume_tac fagt_9_22_u5 >> pop_assum mp_tac >> simp[] >> strip_tac >>
  gvs[fagt_9_22_u5_def] >>
  assume_tac fagt_9_22_u5_aux_wfsig >>
  assume_tac fagt_9_22_u5_aux_std >>
  `is_alg nat_sig nat_T` by simp[nat_T_def, fagt_B_16_aux_alg] >>
  strip_assume_tac fagt_9_22_c2_aux_ops >>
  `nat_t_succ nat_t_zero IN nat_T.carrier NAT_sort_nat` by metis_tac[] >>
  `!a C D. is_attr_graph nat_sig nat_SD (nat_graph a C) D ==>
           a IN D.carrier NAT_sort_nat /\ C = D.carrier NAT_sort_nat` by
    (rpt gen_tac >>
     simp[fagt_8_4_def, fagt_8_1_def, nat_graph_def, nat_SD_def] >>
     strip_tac >> gvs[]) >>
  `nat_t_var 0 IN nat_T.carrier NAT_sort_nat /\
   nat_t_var 1 IN nat_T.carrier NAT_sort_nat` by
    simp[nat_T_def, fagt_B_16_aux_car, fagt_B_13_def, nat_t_var_def, wf_term_def,
         term_sort_def, nat_vars_def, nat_sig_def] >>
  `nat_t_add nat_t_zero (nat_t_var 0) IN nat_T.carrier NAT_sort_nat /\
   nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero) IN nat_T.carrier NAT_sort_nat /\
   nat_t_add nat_t_zero (nat_t_succ nat_t_zero) IN nat_T.carrier NAT_sort_nat` by
    (rpt conj_tac
     >- (first_assum (qspecl_then [`nat_t_zero`,`nat_t_var 0`] mp_tac) >> simp[])
     >- (first_assum (qspecl_then [`nat_t_var 1`,`nat_t_succ nat_t_zero`] mp_tac) >> simp[])
     >- (first_assum (qspecl_then [`nat_t_zero`,`nat_t_succ nat_t_zero`] mp_tac) >> simp[])) >>
  qabbrev_tac `asg = \(s:nat_sort) (v:num). if v = 0 then 2n else 1n` >>
  `is_hom nat_sig nat_T nat_std (b16_bar nat_sig nat_vars nat_std asg)` by
    (simp[nat_T_def] >> irule fagt_B_16_aux_hom >> simp[nat_std_car]) >>
  qabbrev_tac `sg = \(s:nat_sort) (v:num).
                      if v = 0 then (nat_t_succ nat_t_zero : (nat_opn, nat_sort, num) sigma_term)
                      else nat_t_zero` >>
  `is_hom nat_sig nat_T nat_T (b16_bar nat_sig nat_vars nat_T sg)` by
    (`is_hom nat_sig (term_alg nat_sig nat_vars) nat_T
        (b16_bar nat_sig nat_vars nat_T sg)` suffices_by simp[GSYM nat_T_def] >>
     irule fagt_B_16_aux_hom >> simp[Abbr `sg`] >> rw[] >> Cases_on `s` >>
     first_assum ACCEPT_TAC) >>
  `ext_asg nat_std asg (nat_t_add nat_t_zero (nat_t_var 0)) = 2 /\
   ext_asg nat_std asg (nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero)) = 2 /\
   ext_asg nat_std asg (nat_t_var 0) = 2 /\
   ext_asg nat_std asg (nat_t_var 1) = 1` by
    simp[Abbr `asg`, nat_t_add_def, nat_t_zero_def, nat_t_succ_def, nat_t_var_def,
         fagt_B_14_def, nat_std_def] >>
  `ext_asg nat_T sg (nat_t_var 0) = nat_t_succ nat_t_zero /\
   ext_asg nat_T sg (nat_t_var 1) = nat_t_zero` by
    simp[Abbr `sg`, nat_t_var_def, fagt_B_14_def] >>
  `!g. g NAT_sort_nat 0 IN nat_T.carrier NAT_sort_nat /\
       g NAT_sort_nat 1 IN nat_T.carrier NAT_sort_nat ==>
       ext_asg nat_T g (nat_t_add nat_t_zero (nat_t_var 0)) =
         nat_t_add nat_t_zero (g NAT_sort_nat 0) /\
       ext_asg nat_T g (nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero)) =
         nat_t_add (g NAT_sort_nat 1) (nat_t_succ nat_t_zero)` by
    (gen_tac >> strip_tac >>
     `ext_asg nat_T g nat_t_zero = nat_t_zero` by
       (simp[Once nat_t_zero_def, fagt_B_14_def]) >>
     `ext_asg nat_T g (nat_t_succ nat_t_zero) = nat_t_succ nat_t_zero` by
       (simp[Once nat_t_succ_def, fagt_B_14_def]) >>
     `!v. ext_asg nat_T g (nat_t_var v) = g NAT_sort_nat v` by
       simp[nat_t_var_def, fagt_B_14_def] >>
     `!a b. ext_asg nat_T g (nat_t_add a b) =
            nat_T.opfn NAT_add [ext_asg nat_T g a; ext_asg nat_T g b]` by
       simp[nat_t_add_def, fagt_B_14_def] >>
     simp[]) >>
  `ext_asg nat_T sg (nat_t_add nat_t_zero (nat_t_var 0)) =
     nat_t_add nat_t_zero (nat_t_succ nat_t_zero) /\
   ext_asg nat_T sg (nat_t_add (nat_t_var 1) (nat_t_succ nat_t_zero)) =
     nat_t_add nat_t_zero (nat_t_succ nat_t_zero)` by
    (first_x_assum (qspec_then `sg` mp_tac) >> simp[Abbr `sg`]) >>
  rpt conj_tac
  >- (CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `b16_bar nat_sig nat_vars nat_std asg` >>
      `b16_bar nat_sig nat_vars nat_std asg NAT_sort_nat (nat_t_var 0) = 2` by
        simp[fagt_9_22_c2_aux_bar] >>
      simp[] >> match_mp_tac fagt_9_22_c2_aux_mor >>
      simp[fagt_9_22_c2_aux_bar, nat_std_car])
  >- (CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `b16_bar nat_sig nat_vars nat_std asg` >>
      `b16_bar nat_sig nat_vars nat_std asg NAT_sort_nat (nat_t_var 1) = 1` by
        simp[fagt_9_22_c2_aux_bar] >>
      simp[] >> match_mp_tac fagt_9_22_c2_aux_mor >>
      simp[fagt_9_22_c2_aux_bar, nat_std_car])
  >- (CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `b16_bar nat_sig nat_vars nat_T sg` >>
      `b16_bar nat_sig nat_vars nat_T sg NAT_sort_nat (nat_t_var 0) = nat_t_succ nat_t_zero` by
        simp[fagt_9_22_c2_aux_bar] >>
      simp[] >> match_mp_tac fagt_9_22_c2_aux_mor >>
      simp[fagt_9_22_c2_aux_bar, nat_std_car])
  >- (CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `b16_bar nat_sig nat_vars nat_T sg` >>
      `b16_bar nat_sig nat_vars nat_T sg NAT_sort_nat (nat_t_var 1) = nat_t_zero` by
        simp[fagt_9_22_c2_aux_bar] >>
      simp[] >> match_mp_tac fagt_9_22_c2_aux_mor >>
      simp[fagt_9_22_c2_aux_bar, nat_std_car])
  >- (gen_tac >> strip_tac >>
      first_x_assum (qspec_then `tau` mp_tac) >> simp[] >> strip_tac >>
      simp[nat_t_add_def] >> metis_tac[])
  >- (rpt strip_tac >>
      `fD NAT_sort_nat (nat_t_add nat_t_zero (nat_t_succ nat_t_zero)) = 2` by
        (fs[fagt_8_4_mor_def, fagt_8_1_egmor_def, nat_graph_def, nat_SD_def] >>
         gvs[]) >>
      `is_hom nat_sig nat_T nat_std fD` by fs[fagt_8_4_mor_def] >>
      pop_assum (strip_assume_tac o REWRITE_RULE [fagt_B_8_def]) >>
      `!w s op args.
         op IN nat_sig.ops (w, s) /\ LENGTH args = LENGTH w /\
         (!i. i < LENGTH w ==> EL i args IN nat_T.carrier (EL i w)) ==>
         fD s (nat_T.opfn op args) =
         nat_std.opfn op (GENLIST (\i. fD (EL i w) (EL i args)) (LENGTH w))` by
        first_assum ACCEPT_TAC >>
      `NAT_zero IN nat_sig.ops ([], NAT_sort_nat) /\
       NAT_succ IN nat_sig.ops ([NAT_sort_nat], NAT_sort_nat) /\
       NAT_add IN nat_sig.ops ([NAT_sort_nat; NAT_sort_nat], NAT_sort_nat)` by
        simp[nat_sig_def] >>
      `fD NAT_sort_nat nat_t_zero = 0` by
        (qpat_assum `!w s op args. _` (qspecl_then [`[]`,`NAT_sort_nat`,`NAT_zero`,`[]`] mp_tac) >>
         gvs[nat_std_def]) >>
      `fD NAT_sort_nat (nat_t_succ nat_t_zero) = 1` by
        (qpat_assum `!w s op args. _` (qspecl_then [`[NAT_sort_nat]`,`NAT_sort_nat`,`NAT_succ`,
                                   `[nat_t_zero]`] mp_tac) >>
         gvs[nat_std_def]) >>
      qpat_assum `!w s op args. _`
        (qspecl_then [`[NAT_sort_nat;NAT_sort_nat]`,`NAT_sort_nat`,`NAT_add`,
                      `[nat_t_zero; nat_t_succ nat_t_zero]`] mp_tac) >>
      impl_tac
      >- (rpt conj_tac
          >- first_assum ACCEPT_TAC
          >- simp[]
          >- (rpt strip_tac >> `i = 0 \/ i = 1` by fs[] >> gvs[])) >>
      gvs[nat_std_def])
QED
