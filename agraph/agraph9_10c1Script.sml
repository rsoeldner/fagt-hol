Theory agraph9_10c1

Ancestors agraph9_11 agraph11_11 agraph11_3 agraph9_9 agraph9_2 agraph9_1 agraph8_10 hlr6_4 hlr6_3 hlr6_1 hlr5_1 hlr4_13 hlr4_4 catA_1b catA_1 pred_set

(* aux for 9.10-c1: the boundary-context construction yields the context, in any weak adhesive category *)
Theorem fagt_9_10_c1_aux_gen:
  !(C : ('o,'m) cat) M L K0 R l r G m B Cc b u c bs.
    is_category C /\ is_weak_adhesive_hlr_category C M /\
    is_production C M L K0 R l r /\ G IN C.obj /\ m IN C.hom L G /\
    is_initial_pushout C M L G m B Cc b u c /\
    bs IN C.hom B K0 /\ C.comp B K0 L l bs = b ==>
    ?D cstar k f.
      is_pushout C (B,K0,Cc,D) (bs,u) (cstar,k) /\
      f IN C.hom D G /\ C.comp K0 D G f k = C.comp K0 L G m l /\
      C.comp Cc D G f cstar = c /\
      is_pushout C (K0,L,D,G) (l,k) (f,m)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `is_initial_pushout C M L G m B Cc b u c`
    (strip_assume_tac o REWRITE_RULE [fagt_6_1_def]) >>
  `bs IN M` by
    (metis_tac[fagt_6_4_aux_weak_decomp_left, fagt_5_1_def]) >>
  `?D cstar k. is_pushout C (B,K0,Cc,D) (bs,u) (cstar,k)` by
    (qspecl_then [`C`,`M`,`B`,`K0`,`Cc`,`bs`,`u`] mp_tac
       fagt_6_4_aux_weak_pushout >>
     impl_tac >- (rpt conj_tac >> fs[fagt_5_1_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `C.comp B Cc G c u = C.comp B L G m b` by
    metis_tac[fagt_6_4_aux_po_comm] >>
  `C.comp B K0 G (C.comp K0 L G m l) bs = C.comp B L G m b` by
    (qspecl_then [`C`,`B`,`K0`,`L`,`G`,`bs`,`l`,`m`] mp_tac
       fagt_6_4_aux_assoc >>
     impl_tac >- (rpt conj_tac >> fs[fagt_5_1_def]) >>
     simp[]) >>
  `C.comp B Cc G c u = C.comp B K0 G (C.comp K0 L G m l) bs` by
    metis_tac[] >>
  `C.comp K0 L G m l IN C.hom K0 G` by
    (qspecl_then [`C`,`K0`,`L`,`G`,`m`,`l`] mp_tac
       fagt_6_4_aux_hom_comp >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_5_1_def, fagt_6_1_def, fagt_A_17_def]) >>
     simp[]) >>
  `?f. f IN C.hom D G /\
        C.comp K0 D G f k = C.comp K0 L G m l /\
        C.comp Cc D G f cstar = c` by
    (qspecl_then [`C`,`B`,`K0`,`Cc`,`D`,`G`,`bs`,`u`,`cstar`,`k`,
                  `C.comp K0 L G m l`,`c`] mp_tac
       fagt_6_4_aux_pushout_med >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_A_17_def, fagt_6_1_def, fagt_5_1_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `is_pushout C (K0,L,D,G) (l,k) (f,m)` by
    (qspecl_then [`C`,`B`,`K0`,`Cc`,`D`,`L`,`G`,
                   `bs`,`u`,`cstar`,`k`,`l`,`f`,`m`] mp_tac
       fagt_6_4_aux_po_decomp >>
     impl_tac >- (rpt conj_tac >>
                  fs[fagt_5_1_def, fagt_A_17_def, fagt_6_1_def]) >>
     simp[]) >>
  qexistsl_tac [`D`,`cstar`,`k`,`f`] >> simp[]
QED

(* Claim 9.10-c1 p189 l42 | deps: Thm 6.4, Def 10.5, Fact 10.7, Fact 9.9, Def 9.8 | proof: book *)
Theorem fagt_9_10_c1:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph)
    Lt Kt Rt lt rt Gt mt Bt Ct bt gt ct bs.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    is_attr_type_graph SIG Sd zc TG /\
    is_production (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      Lt Kt Rt lt rt /\
    Gt IN (AGraphs_ATG SIG Sd zc TG).obj /\
    mt IN (AGraphs_ATG SIG Sd zc TG).hom Lt Gt /\
    is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      Lt Gt mt Bt Ct bt gt ct /\
    bs IN (AGraphs_ATG SIG Sd zc TG).hom Bt Kt /\
    (AGraphs_ATG SIG Sd zc TG).comp Bt Kt Lt lt bs = bt ==>
    ?D cstar k f.
      is_pushout (AGraphs_ATG SIG Sd zc TG) (Bt,Kt,Ct,D) (bs,gt) (cstar,k) /\
      f IN (AGraphs_ATG SIG Sd zc TG).hom D Gt /\
      (AGraphs_ATG SIG Sd zc TG).comp Kt D Gt f k =
        (AGraphs_ATG SIG Sd zc TG).comp Kt Lt Gt mt lt /\
      (AGraphs_ATG SIG Sd zc TG).comp Ct D Gt f cstar = ct /\
      is_pushout (AGraphs_ATG SIG Sd zc TG) (Kt,Lt,D,Gt) (lt,k) (f,mt)
Proof
  rpt strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by
    (irule fagt_9_11_aux_cat >> first_assum ACCEPT_TAC) >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG)
     (agraphs_atg_M SIG Sd zc TG)` by
    (REWRITE_TAC[fagt_11_11_aux_33] >>
     irule fagt_9_11_aux_weak >> asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`,`Lt`,`Kt`,
               `Rt`,`lt`,`rt`,`Gt`,`mt`,`Bt`,`Ct`,`bt`,`gt`,`ct`,`bs`]
    mp_tac fagt_9_10_c1_aux_gen >>
  impl_tac >- asm_rewrite_tac[] >>
  simp[]
QED
