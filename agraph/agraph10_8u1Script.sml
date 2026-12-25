Theory agraph10_8u1

Ancestors agraph8_9c2 agraph8_5c1 agraph8_6 agraph8_7 agraph8_5c3 agraph8_5c2 agraph8_4 agraph8_1 algB_11on algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 pred_set list

Datatype:
  ex108_vg = N_1 | N_2 | N_v | N_c
End

Datatype:
  ex108_ena = A_mname | A_noOfPars | A_cname
End

(* variables X of Ex 9.6, numbered: n = 0 of sort nat, p = 1 of sort string, k = 2 of sort pDK *)
Definition ex96_X_def:
  ex96_X = (\s. if s = DS_nat then {0n} else if s = DS_string then {1n}
                else if s = DS_pDK then {2n} else ({} : num set))
End

(* term algebra T_DSIG(X) of Ex 9.6 *)
Definition ex96_T_def:
  ex96_T = term_alg dsig ex96_X
End

(* L = {1:Method, 2:Class, noOfPars(1) = n}, data part T_DSIG(X) *)
Definition ex108_L_def:
  ex108_L =
    <| VG := {N_1; N_2} ; EG := ({} : num set) ;
       VD := BIGUNION (IMAGE ex96_T.carrier dsig_SD) ;
       ENA := {A_noOfPars} ; EEA := ({} : num set) ;
       sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
       sourceNA := (\e. N_1) ; targetNA := (\e. TVar DS_nat 0n) ;
       sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>
End

(* AG_2 = {v:Method, c:Class, mname(v) = add, noOfPars(v) = 0, cname(c) = Nat}, data part D *)
Definition ex108_AG2_def:
  ex108_AG2 =
    <| VG := {N_v; N_c} ; EG := ({} : num set) ;
       VD := fagt_8_5_c3.VD ;
       ENA := {A_mname; A_noOfPars; A_cname} ; EEA := ({} : num set) ;
       sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
       sourceNA := (\e. case e of A_cname => N_c | _ => N_v) ;
       targetNA := (\e. case e of A_mname => V_string [26; 29; 29]
                                | A_noOfPars => V_nat 0
                                | A_cname => V_string [13; 26; 45]) ;
       sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>
End

(* typing of L: graph part *)
Definition ex108_tL_def:
  ex108_tL =
    <| fVG := (\v. if v IN ex108_L.VG
                   then (case v of N_2 => T_Class | _ => T_Method) else ARB) ;
       fVD := (\x. if x IN ex108_L.VD then term_sort x else ARB) ;
       fEG := (\e. ARB) ;
       fENA := (\e. if e IN ex108_L.ENA then T_noOfPars else ARB) ;
       fEEA := (\e. ARB) |>
End

(* typing of L: data part T_DSIG(X) -> Z, t(x) = sort of x *)
Definition ex108_tLD_def:
  ex108_tLD = (\s x. if x IN ex96_T.carrier s then I s else ARB)
End

(* typing of AG_2: graph part *)
Definition ex108_tA_def:
  ex108_tA =
    <| fVG := (\v. if v IN ex108_AG2.VG
                   then (case v of N_c => T_Class | _ => T_Method) else ARB) ;
       fVD := ex89_tG.fVD ;
       fEG := (\e. ARB) ;
       fENA := (\e. if e IN ex108_AG2.ENA
                    then (case e of A_mname => T_mname | A_noOfPars => T_noOfPars
                                  | A_cname => T_cname) else ARB) ;
       fEEA := (\e. ARB) |>
End

(* assignment n -> 0, p -> p1, k -> in; characters numbered as in Ex B.10 *)
Definition ex108_asg_def:
  ex108_asg = (\s v. if s = DS_nat then V_nat 0
                     else if s = DS_string then V_string [41; 53]
                     else if s = DS_pDK then V_pdk PK_in else ARB)
End

(* data part of m_3: the extension of the assignment (Fact B.16) *)
Definition ex108_m3D_def:
  ex108_m3D = b16_bar dsig ex96_X fagt_8_5_c2 ex108_asg
End

(* graph part of m_3: 1 -> v, 2 -> c, data nodes by the data part *)
Definition ex108_m3G_def:
  ex108_m3G =
    <| fVG := (\v. if v IN ex108_L.VG then (case v of N_2 => N_c | _ => N_v) else ARB) ;
       fVD := (\x. if x IN ex108_L.VD then ext_asg fagt_8_5_c2 ex108_asg x else ARB) ;
       fEG := (\e. ARB) ;
       fENA := (\e. if e IN ex108_L.ENA then e else ARB) ;
       fEEA := (\e. ARB) |>
End

(* Constr 10.8-u1 p213 l4 | deps: Def 8.7, Def 8.8, Ex 8.9, Ex 9.6, Constr 8.5-c2, Def B.15, Fact B.16, Claim 8.9-c2 | proof: book *)
Definition fagt_10_8_u1_def:
  fagt_10_8_u1 =
    (((ex108_L, ex96_T), (ex108_tL, ex108_tLD)),
     ((ex108_AG2, fagt_8_5_c2), (ex108_tA, ex89_tD)),
     (ex108_m3G, ex108_m3D))
End

(* aux for 10.8-u1: facts about the data *)
Theorem fagt_10_8_u1_aux_base:
  wf_sig dsig /\ is_alg dsig ex96_T /\ is_alg dsig fagt_8_5_c2 /\
  is_alg dsig (final_alg_on I dsig) /\
  (!s. ex96_T.carrier s = fagt_B_13 dsig ex96_X s) /\
  fagt_8_5_c3.VD = BIGUNION (IMAGE fagt_8_5_c2.carrier dsig_SD) /\
  (!s x. x IN ex96_X s ==> ex108_asg s x IN fagt_8_5_c2.carrier s)
Proof
  `wf_sig dsig /\ is_alg dsig fagt_8_5_c2` by simp[fagt_8_5_c2] >>
  rpt conj_tac >> TRY (simp[] >> NO_TAC)
  >- simp[ex96_T_def, fagt_B_16_aux_alg]
  >- simp[final_alg_on_is_alg]
  >- simp[ex96_T_def, fagt_B_16_aux_car]
  >- (assume_tac fagt_8_5_c1 >> fs[fagt_8_4_def])
  >- (rw[ex96_X_def, ex108_asg_def] >> simp[fagt_8_5_c2_def, dsig_carrier_def])
QED

(* aux for 10.8-u1: terms of T_DSIG(X) have the sort of their carrier *)
Theorem fagt_10_8_u1_aux_sort:
  !s x. x IN ex96_T.carrier s ==> term_sort x = s /\ s IN dsig.sorts
Proof
  simp[fagt_10_8_u1_aux_base, fagt_B_13_def] >> metis_tac[fagt_B_16_aux_sort]
QED

(* aux for 10.8-u1: L is an attributed graph over T_DSIG(X) *)
Theorem fagt_10_8_u1_aux_L:
  is_attr_graph dsig dsig_SD ex108_L ex96_T
Proof
  `wf_sig dsig /\ dsig_SD SUBSET dsig.sorts` by simp[fagt_8_5_c2] >>
  simp[fagt_8_4_def, fagt_10_8_u1_aux_base] >> rpt conj_tac
  >- (simp[fagt_8_1_def, ex108_L_def, PULL_EXISTS] >> qexists_tac `DS_nat` >>
      simp[dsig_SD_def, fagt_10_8_u1_aux_base, fagt_B_13_def, wf_term_def,
           term_sort_def, ex96_X_def, dsig_def])
  >- simp[ex108_L_def]
  >- (rpt strip_tac >> simp[DISJOINT_DEF, EXTENSION] >>
      simp[fagt_B_13_def] >> metis_tac[])
QED

(* aux for 10.8-u1: AG_2 is an attributed graph over D *)
Theorem fagt_10_8_u1_aux_AG2:
  is_attr_graph dsig dsig_SD ex108_AG2 fagt_8_5_c2
Proof
  assume_tac fagt_8_5_c1 >> fs[fagt_8_4_def] >>
  simp[ex108_AG2_def, fagt_8_1_def] >> rpt conj_tac >> Cases >> simp[] >>
  simp[fagt_8_5_c3_def, fagt_8_5_c2_def, dsig_carrier_def] >>
  simp[PULL_EXISTS] >>
  FIRST (map (fn t => qexists_tac t >>
                      simp[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def] >> NO_TAC)
             [`DS_string`, `DS_nat`])
QED

(* aux for 10.8-u1: the typing of L *)
Theorem fagt_10_8_u1_aux_tL:
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex89_TG (final_alg_on I dsig)
    ex108_tL ex108_tLD
Proof
  simp[fagt_8_4_mor_def, fagt_10_8_u1_aux_L] >> rpt conj_tac
  >- (assume_tac fagt_8_9_c2_aux_atg >> fs[fagt_8_7_atg_def])
  >- (simp[fagt_8_1_egmor_def, ex108_tL_def] >> rpt conj_tac >>
      simp[ex108_L_def, ex89_TG_def, PULL_EXISTS] >> rw[] >> gvs[term_sort_def] >>
      TRY (drule fagt_10_8_u1_aux_sort >> gvs[ex89_TG_def, dsig_SD_def] >> NO_TAC) >>
      TRY (qexists_tac `DS_nat`) >>
      TRY (first_x_assum (qspec_then `DS_nat` mp_tac)) >>
      simp[dsig_SD_def, fagt_10_8_u1_aux_base, fagt_B_13_def, wf_term_def,
           term_sort_def, ex96_X_def, dsig_def])
  >- (simp[ex108_tLD_def] >>
      qspecl_then [`I`,`dsig`,`ex96_T`] mp_tac final_alg_on_hom >>
      simp[fagt_10_8_u1_aux_base])
  >- (rpt strip_tac >> simp[ex108_tL_def, ex108_tLD_def] >>
      `x IN ex108_L.VD` by (simp[ex108_L_def] >> metis_tac[]) >>
      simp[] >> metis_tac[fagt_10_8_u1_aux_sort])
QED


(* aux for 10.8-u1: the typing of AG_2 *)
Theorem fagt_10_8_u1_aux_tA:
  is_attr_gmor dsig dsig_SD ex108_AG2 fagt_8_5_c2 ex89_TG (final_alg_on I dsig)
    ex108_tA ex89_tD
Proof
  assume_tac fagt_8_9_c2 >> fs[fagt_8_4_mor_def, fagt_10_8_u1_aux_AG2] >>
  fs[fagt_8_1_egmor_def, ex108_tA_def] >> rpt conj_tac >>
  simp[ex108_AG2_def, ex89_TG_def] >> rw[] >> gvs[] >>
  TRY (first_x_assum irule >> simp[fagt_8_5_c3_def, fagt_8_5_c2_def, dsig_carrier_def] >> NO_TAC) >>
  TRY (`fagt_8_5_c3.VD = BIGUNION (IMAGE fagt_8_5_c2.carrier dsig_SD)` by
         simp[fagt_10_8_u1_aux_base] >> gvs[] >> NO_TAC) >>
  irule fagt_8_9_c2_aux_vd >>
  simp[dsig_SD_def, fagt_8_5_c2_def, dsig_carrier_def]
QED

(* aux for 10.8-u1: the data part of m_3 is the homomorphism extending the assignment *)
Theorem fagt_10_8_u1_aux_m3D:
  is_hom dsig ex96_T fagt_8_5_c2 ex108_m3D /\
  (!s x. x IN ex96_T.carrier s ==>
         ex108_m3D s x = ext_asg fagt_8_5_c2 ex108_asg x /\
         ext_asg fagt_8_5_c2 ex108_asg x IN fagt_8_5_c2.carrier s) /\
  (!s x. x IN ex96_X s ==> ex108_m3D s (TVar s x) = ex108_asg s x)
Proof
  rpt conj_tac
  >- (simp[ex96_T_def, ex108_m3D_def] >> irule fagt_B_16_aux_hom >>
      simp[fagt_10_8_u1_aux_base])
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- fs[fagt_10_8_u1_aux_base, ex108_m3D_def, b16_bar_def]
      >- (fs[fagt_10_8_u1_aux_base, fagt_B_13_def] >> gvs[] >>
          irule fagt_B_16_aux_ext_in >> qexistsl_tac [`dsig`, `ex96_X`] >>
          simp[fagt_10_8_u1_aux_base]))
  >- (rpt strip_tac >>
      simp[ex108_m3D_def, b16_bar_def, fagt_B_13_def, wf_term_def,
           fagt_B_14_def, term_sort_def] >>
      fs[ex96_X_def] >> rw[] >> gvs[dsig_def])
QED

(* aux for 10.8-u1: m_3 is an attributed graph morphism L -> AG_2 *)
Theorem fagt_10_8_u1_aux_m3:
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex108_AG2 fagt_8_5_c2
    ex108_m3G ex108_m3D
Proof
  simp[fagt_8_4_mor_def, fagt_10_8_u1_aux_L, fagt_10_8_u1_aux_AG2,
       fagt_10_8_u1_aux_m3D] >> conj_tac
  >- (simp[fagt_8_1_egmor_def, ex108_m3G_def] >> rpt conj_tac >>
      simp[ex108_L_def, ex108_AG2_def, PULL_EXISTS] >> rw[] >> gvs[] >>
      TRY (simp[fagt_B_14_def, ex108_asg_def] >> NO_TAC) >>
      TRY (first_x_assum (qspec_then `DS_nat` mp_tac) >>
           simp[dsig_SD_def, fagt_10_8_u1_aux_base, fagt_B_13_def, wf_term_def,
                term_sort_def, ex96_X_def, dsig_def] >> NO_TAC) >>
      `ext_asg fagt_8_5_c2 ex108_asg v IN fagt_8_5_c2.carrier x` by
        metis_tac[fagt_10_8_u1_aux_m3D] >>
      simp[fagt_10_8_u1_aux_base] >> metis_tac[])
  >- (rpt strip_tac >> simp[ex108_m3G_def] >>
      `x IN ex108_L.VD` by (simp[ex108_L_def] >> metis_tac[]) >>
      simp[] >> metis_tac[fagt_10_8_u1_aux_m3D])
QED

(* aux for 10.8-u1: typing equation t_{AG_2} o m_3 = t_L *)
Theorem fagt_10_8_u1_aux_eq:
  egmor_comp ex108_L ex108_tA ex108_m3G = ex108_tL /\
  (\s x. if x IN ex96_T.carrier s then ex89_tD s (ex108_m3D s x) else ARB) =
    ex108_tLD
Proof
  conj_tac
  >- (simp[egmor_comp_def, ex108_tL_def, egmor_component_equality, FUN_EQ_THM] >>
      rpt conj_tac >> gen_tac >> rw[] >>
      gvs[ex108_L_def, ex108_m3G_def, ex108_tA_def, ex108_AG2_def] >>
      `term_sort x = x' /\ ext_asg fagt_8_5_c2 ex108_asg x IN fagt_8_5_c2.carrier x'`
        by metis_tac[fagt_10_8_u1_aux_sort, fagt_10_8_u1_aux_m3D] >>
      rw[] >- (irule fagt_8_9_c2_aux_vd >> simp[]) >> metis_tac[])
  >- (simp[FUN_EQ_THM, ex108_tLD_def] >> rw[ex89_tD_def] >>
      metis_tac[fagt_10_8_u1_aux_m3D])
QED

(* L over T_DSIG(X), AG_2 over D: typings and m_3 are Def 8.4 morphisms with the typing equation, as in Claim 8.9-c2 *)
(* Constr 10.8-u1 p213 l4 | deps: Def 8.7, Def 8.8, Ex 8.9, Ex 9.6, Constr 8.5-c2, Def B.15, Fact B.16, Claim 8.9-c2 | proof: own *)
Theorem fagt_10_8_u1:
  (\(((L, DL), (tL, tLD)), ((A, DA), (tA, tAD)), (mG, mD)).
     is_attr_type_graph dsig dsig_SD I ex89_TG /\
     is_attr_gmor dsig dsig_SD L DL ex89_TG (final_alg_on I dsig) tL tLD /\
     is_attr_gmor dsig dsig_SD A DA ex89_TG (final_alg_on I dsig) tA tAD /\
     is_attr_gmor dsig dsig_SD L DL A DA mG mD /\
     egmor_comp L tA mG = tL /\
     (\s x. if x IN DL.carrier s then tAD s (mD s x) else ARB) = tLD /\
     (!s x. x IN ex96_X s ==> mD s (TVar s x) = ex108_asg s x)) fagt_10_8_u1
Proof
  simp[fagt_10_8_u1_def, fagt_8_9_c2_aux_atg, fagt_10_8_u1_aux_tL,
       fagt_10_8_u1_aux_tA, fagt_10_8_u1_aux_m3, fagt_10_8_u1_aux_eq,
       fagt_10_8_u1_aux_m3D]
QED
