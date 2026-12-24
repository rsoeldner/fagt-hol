Theory agraph8_9c2

Ancestors agraph8_5c1 agraph8_5c3 agraph8_5c2 agraph8_7 agraph8_4 agraph8_1 algB_11on algB_11c1 algB_11 algB_8 algB_7 algB_1 pred_set list

Datatype:
  ex89_vg = T_Method | T_Parameter | T_Class
End

Datatype:
  ex89_eg = T_param | T_type
End

Datatype:
  ex89_ena = T_mname | T_noOfPars | T_pname | T_kind | T_cname
End

Datatype:
  ex89_eea = T_order
End

(* E-graph TG of the attributed type graph ATG of Ex 8.9 *)
Definition ex89_TG_def:
  ex89_TG =
    <| VG := {T_Method; T_Parameter; T_Class} ;
       EG := {T_param; T_type} ;
       VD := {DS_string; DS_nat; DS_pDK} ;
       ENA := {T_mname; T_noOfPars; T_pname; T_kind; T_cname} ;
       EEA := {T_order} ;
       sourceG := (\e. case e of T_param => T_Method | T_type => T_Parameter) ;
       targetG := (\e. case e of T_param => T_Parameter | T_type => T_Class) ;
       sourceNA := (\e. case e of T_mname => T_Method | T_noOfPars => T_Method
                               | T_pname => T_Parameter | T_kind => T_Parameter
                               | T_cname => T_Class) ;
       targetNA := (\e. case e of T_mname => DS_string | T_noOfPars => DS_nat
                               | T_pname => DS_string | T_kind => DS_pDK
                               | T_cname => DS_string) ;
       sourceEA := (\e. T_param) ;
       targetEA := (\e. DS_nat) |>
End

(* graph part t_G, t_{V_D} of the typing morphism *)
Definition ex89_tG_def:
  ex89_tG =
    <| fVG := (\v. if v IN fagt_8_5_c3.VG
                   then (case v of X_m => T_Method | X_c => T_Class
                                 | X_par i => T_Parameter)
                   else ARB) ;
       fVD := (\x. if x IN fagt_8_5_c3.VD
                   then (@s. s IN dsig_SD /\ x IN fagt_8_5_c2.carrier s)
                   else ARB) ;
       fEG := (\e. if e IN fagt_8_5_c3.EG
                   then (case e of X_mpar i => T_param | X_parc i => T_type)
                   else ARB) ;
       fENA := (\e. if e IN fagt_8_5_c3.ENA
                    then (case e of X_mname => T_mname | X_noOfPars => T_noOfPars
                                  | X_cname => T_cname | X_pname i => T_pname
                                  | X_kind i => T_kind)
                    else ARB) ;
       fEEA := (\e. if e IN fagt_8_5_c3.EEA then T_order else ARB) |>
End

(* data part t_{D,s}(x) = s *)
Definition ex89_tD_def:
  ex89_tD = (\s x. if x IN fagt_8_5_c2.carrier s then s else ARB)
End

(* aux for 8.9-c2: the data sorts have disjoint carriers, so the sort of a value is unique *)
Theorem fagt_8_9_c2_aux_sort:
  !s x. s IN dsig_SD /\ x IN fagt_8_5_c2.carrier s ==>
        (@s'. s' IN dsig_SD /\ x IN fagt_8_5_c2.carrier s') = s
Proof
  rpt strip_tac >> match_mp_tac SELECT_UNIQUE >> rw[] >> eq_tac >> rw[] >>
  gvs[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 8.9-c2: ATG is an attributed type graph *)
Theorem fagt_8_9_c2_aux_atg:
  is_attr_type_graph dsig dsig_SD I ex89_TG
Proof
  `wf_sig dsig /\ dsig_SD SUBSET dsig.sorts` by simp[fagt_8_5_c2] >>
  `is_alg dsig (final_alg_on I dsig)` by simp[final_alg_on_is_alg] >>
  simp[fagt_8_7_atg_def, fagt_8_4_def] >> rpt conj_tac
  >- simp[INJ_DEF]
  >- (simp[fagt_8_1_def, ex89_TG_def] >> rpt conj_tac >> Cases >> simp[])
  >- (simp[ex89_TG_def, dsig_SD_def, final_alg_on_def, dsig_def, EXTENSION] >>
      gen_tac >> eq_tac >> rw[] >> simp[] >> metis_tac[IN_SING])
  >- (rpt strip_tac >> gvs[dsig_SD_def, final_alg_on_def, dsig_def])
QED

(* aux for 8.9-c2: t_{V_D} sends a value of sort s to s *)
Theorem fagt_8_9_c2_aux_vd:
  !s x. s IN dsig_SD /\ x IN fagt_8_5_c2.carrier s ==> ex89_tG.fVD x = s
Proof
  rpt strip_tac >>
  `x IN fagt_8_5_c3.VD` by
    (gvs[dsig_SD_def] >> simp[fagt_8_5_c3_def]) >>
  simp[ex89_tG_def] >> irule fagt_8_9_c2_aux_sort >> simp[]
QED

(* aux for 8.9-c2: t_G, t_{V_D} is an E-graph morphism *)
Theorem fagt_8_9_c2_aux_egmor:
  is_egmor fagt_8_5_c3 ex89_TG ex89_tG
Proof
  `!x. x IN fagt_8_5_c3.VD ==>
       ?s. s IN dsig_SD /\ x IN fagt_8_5_c2.carrier s` by
    (simp[fagt_8_5_c3_def, dsig_SD_def] >> rw[] >> metis_tac[]) >>
  `!w. EVERY (\n. n < 62n) w ==> ex89_tG.fVD (V_string w) = DS_string` by
    (rpt strip_tac >> irule fagt_8_9_c2_aux_vd >>
     fs[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def]) >>
  `!n. ex89_tG.fVD (V_nat n) = DS_nat` by
    (gen_tac >> irule fagt_8_9_c2_aux_vd >>
     simp[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def]) >>
  `!q. ex89_tG.fVD (V_pdk q) = DS_pDK` by
    (gen_tac >> irule fagt_8_9_c2_aux_vd >>
     simp[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def]) >>
  simp[fagt_8_1_egmor_def] >> rpt conj_tac
  >- (simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def] >> rw[] >> simp[])
  >- (rpt strip_tac >> res_tac >>
      `ex89_tG.fVD v = s` by metis_tac[fagt_8_9_c2_aux_vd] >>
      gvs[ex89_TG_def, dsig_SD_def])
  >- (simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def] >> rw[] >> simp[])
  >- (simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def] >> rw[] >> simp[])
  >- (simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def] >> rw[] >> simp[])
  >- (simp[ex89_tG_def] >> rw[])
  >- (rpt strip_tac >> simp[ex89_tG_def])
  >- (simp[ex89_tG_def] >> rw[])
  >- (simp[ex89_tG_def] >> rw[])
  >- (simp[ex89_tG_def] >> rw[])
  >- (rpt strip_tac >> gvs[fagt_8_5_c3_def] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
  >- (rpt strip_tac >> gvs[fagt_8_5_c3_def] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
  >- (rpt strip_tac >> gvs[fagt_8_5_c3_def] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
  >- (rpt strip_tac >>
      `ex89_tG.fENA e IN ex89_TG.ENA /\
       ex89_tG.fVD (fagt_8_5_c3.targetNA e) = ex89_TG.targetNA (ex89_tG.fENA e)`
        suffices_by simp[] >>
      gvs[fagt_8_5_c3_def] >>
      asm_simp_tac (srw_ss()) [] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
  >- (rpt strip_tac >> gvs[fagt_8_5_c3_def] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
  >- (rpt strip_tac >> gvs[fagt_8_5_c3_def] >>
      simp[ex89_tG_def, ex89_TG_def, fagt_8_5_c3_def])
QED

(* typed per Def 8.7, spelled with Def 8.4 morphisms: Z's elements are sorts, AG's are values *)
(* Claim 8.9-c2 p176 l5 | deps: Def 8.4, Def 8.7, Ex 8.5, Def B.11, Claim 8.5-c1 | proof: own *)
Theorem fagt_8_9_c2:
  is_attr_type_graph dsig dsig_SD I ex89_TG /\
  is_attr_gmor dsig dsig_SD fagt_8_5_c3 fagt_8_5_c2 ex89_TG (final_alg_on I dsig)
    ex89_tG ex89_tD
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  conj_tac >- simp[fagt_8_9_c2_aux_atg] >>
  simp[fagt_8_4_mor_def] >> rpt conj_tac
  >- simp[fagt_8_5_c1]
  >- (assume_tac fagt_8_9_c2_aux_atg >> fs[fagt_8_7_atg_def])
  >- simp[fagt_8_9_c2_aux_egmor]
  >- (simp[ex89_tD_def] >>
      qspecl_then [`I`,`dsig`,`fagt_8_5_c2`] mp_tac final_alg_on_hom >> simp[])
  >- (rpt strip_tac >> simp[ex89_tD_def] >>
      irule fagt_8_9_c2_aux_vd >> simp[])
QED
