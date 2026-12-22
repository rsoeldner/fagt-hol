Theory agraph10_8u1

Ancestors agraph8_9c2 agraph8_5c2 agraph8_7 agraph8_4 agraph8_1 algB_16 algB_15 algB_14 algB_11c1 algB_11 algB_8 algB_7 algB_1 pred_set list string

Datatype:
  ex108_vg = Ex108_1 | Ex108_2 | Ex108_v | Ex108_c
End

Datatype:
  ex108_ena = Ex108_nop1 | Ex108_mname | Ex108_nopv | Ex108_cname
End

(* variables X of Ex 9.6: X_int = {n,x,y} (sort nat), X_String, X_ParameterDirectionKind *)
Definition ex96_X_def:
  ex96_X = (\s. case s of
                  DS_nat => {"n"; "x"; "y"}
                | DS_string => {"m"; "p"; "ptype"; "P1"; "P2"}
                | DS_pDK => {"k"}
                | DS_char => {})
End

(* term algebra T_DSIG(X) of Ex 9.6 *)
Definition ex96_T_def:
  ex96_T = term_alg dsig ex96_X
End

(* character number c (Ex B.10) as the term next^k(a), a = 26 *)
Definition ex108_chr_def:
  ex108_chr c =
    FUNPOW (\t. TOp DS_char DS_next [t]) ((c + 36) MOD 62) (TConst DS_char DS_a)
End

(* string literal as the term ladd(c1, ladd(c2, ... empty)) *)
Definition ex108_str_def:
  ex108_str cs =
    FOLDR (\c t. TOp DS_string DS_ladd [ex108_chr c; t]) (TConst DS_string DS_empty) cs
End

Definition ex108_zero_def:
  ex108_zero = TConst DS_nat DS_zero
End

(* data nodes: all terms of the data sorts *)
Definition ex108_VD_def:
  ex108_VD = BIGUNION (IMAGE ex96_T.carrier dsig_SD)
End

(* L = {1:Method, 2:Class, noOfPars(1) = n} *)
Definition ex108_L_def:
  ex108_L =
    <| VG := {Ex108_1; Ex108_2} ; EG := ({} : num set) ; VD := ex108_VD ;
       ENA := {Ex108_nop1} ; EEA := ({} : num set) ;
       sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
       sourceNA := (\e. Ex108_1) ; targetNA := (\e. TVar DS_nat "n") ;
       sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>
End

(* AG_2 = {v:Method, c:Class, mname(v) = add, noOfPars(v) = 0, cname(c) = Nat} *)
Definition ex108_AG2_def:
  ex108_AG2 =
    <| VG := {Ex108_v; Ex108_c} ; EG := ({} : num set) ; VD := ex108_VD ;
       ENA := {Ex108_mname; Ex108_nopv; Ex108_cname} ; EEA := ({} : num set) ;
       sourceG := (\e. ARB) ; targetG := (\e. ARB) ;
       sourceNA := (\e. if e = Ex108_cname then Ex108_c else Ex108_v) ;
       targetNA := (\e. case e of
                          Ex108_mname => ex108_str [26; 29; 29]
                        | Ex108_nopv => ex108_zero
                        | Ex108_cname => ex108_str [13; 26; 45]
                        | Ex108_nop1 => ARB) ;
       sourceEA := (\e. ARB) ; targetEA := (\e. ARB) |>
End

(* graph part of the typing morphism into ATG *)
Definition ex108_tG_def:
  ex108_tG G =
    <| fVG := (\v. if v IN G.VG
                   then (case v of Ex108_1 => T_Method | Ex108_2 => T_Class
                                 | Ex108_v => T_Method | Ex108_c => T_Class)
                   else ARB) ;
       fVD := (\x. if x IN G.VD then term_sort x else ARB) ;
       fEG := (\e. ARB) ;
       fENA := (\e. if e IN G.ENA
                    then (case e of Ex108_nop1 => T_noOfPars | Ex108_mname => T_mname
                                  | Ex108_nopv => T_noOfPars | Ex108_cname => T_cname)
                    else ARB) ;
       fEEA := (\e. ARB) |>
End

(* data part of the typing morphism: a term goes to its sort *)
Definition ex108_tD_def:
  ex108_tD = (\s x. if x IN ex96_T.carrier s then s else ARB)
End

(* assignment of m_3: n |-> 0, the other variables stay *)
Definition ex108_asg_def:
  ex108_asg = (\s v. if s = DS_nat /\ v = "n" then ex108_zero else TVar s v)
End

(* graph part of m_3: 1 |-> v, 2 |-> c, noOfPars(1) |-> noOfPars(v) *)
Definition ex108_m3G_def:
  ex108_m3G =
    <| fVG := (\v. if v IN ex108_L.VG
                   then (if v = Ex108_1 then Ex108_v else Ex108_c) else ARB) ;
       fVD := (\x. if x IN ex108_VD then ext_asg ex96_T ex108_asg x else ARB) ;
       fEG := (\e. ARB) ;
       fENA := (\e. if e IN ex108_L.ENA then Ex108_nopv else ARB) ;
       fEEA := (\e. ARB) |>
End

(* data part of m_3: the extension of the assignment to terms *)
Definition ex108_m3D_def:
  ex108_m3D = b16_bar dsig ex96_X ex96_T ex108_asg
End

(* characters numbered as in Ex B.10: a = 26, d = 29, N = 13, t = 45 *)
(* Constr 10.8-u1 p213 l4 | deps: Def 8.7, Def 8.8, Ex 8.9, Ex 9.6, Constr 8.5-c2 | proof: book *)
Definition fagt_10_8_u1_def:
  fagt_10_8_u1 =
    ( ((ex108_L, ex96_T), (ex108_tG ex108_L, ex108_tD)),
      ((ex108_AG2, ex96_T), (ex108_tG ex108_AG2, ex108_tD)),
      (ex108_m3G, ex108_m3D) )
End

(* aux for 10.8-u1: membership in the term algebra *)
Theorem fagt_10_8_u1_aux_car:
  !s x. x IN ex96_T.carrier s <=> wf_term dsig ex96_X x /\ term_sort x = s
Proof
  simp[ex96_T_def, fagt_B_16_aux_car, fagt_B_13_def]
QED

(* aux for 10.8-u1: the DSIG facts used by the literal terms *)
Theorem fagt_10_8_u1_aux_sig:
  DS_char IN dsig.sorts /\ DS_string IN dsig.sorts /\ DS_nat IN dsig.sorts /\
  DS_a IN dsig.ops ([], DS_char) /\ DS_next IN dsig.ops ([DS_char], DS_char) /\
  DS_empty IN dsig.ops ([], DS_string) /\
  DS_ladd IN dsig.ops ([DS_char; DS_string], DS_string) /\
  DS_zero IN dsig.ops ([], DS_nat)
Proof
  simp[dsig_def]
QED

(* aux for 10.8-u1: character terms are well formed *)
Theorem fagt_10_8_u1_aux_chr:
  !k X t. t = FUNPOW (\t. TOp DS_char DS_next [t]) k (TConst DS_char DS_a) ==>
          wf_term dsig X t /\ term_sort t = DS_char
Proof
  Induct >>
  simp[arithmeticTheory.FUNPOW_SUC, wf_term_def, term_sort_def,
       fagt_10_8_u1_aux_sig] >>
  rpt strip_tac >> qexists_tac `[DS_char]` >>
  simp[fagt_10_8_u1_aux_sig, DECIDE ``!i:num. i < 1 <=> (i = 0)``]
QED

(* aux for 10.8-u1: string terms are well formed *)
Theorem fagt_10_8_u1_aux_str:
  !cs X t. t = ex108_str cs ==> wf_term dsig X t /\ term_sort t = DS_string
Proof
  Induct >>
  simp[ex108_str_def, wf_term_def, term_sort_def, fagt_10_8_u1_aux_sig] >>
  rpt strip_tac >> qexists_tac `[DS_char; DS_string]` >>
  fs[ex108_str_def, ex108_chr_def, fagt_10_8_u1_aux_chr, fagt_10_8_u1_aux_sig,
     DECIDE ``!i:num. i < 2 <=> (i = 0 \/ i = 1)``, DISJ_IMP_THM] >>
  metis_tac[fagt_10_8_u1_aux_chr]
QED

(* aux for 10.8-u1: string terms have sort string *)
Theorem fagt_10_8_u1_aux_str_sort:
  !cs. term_sort (ex108_str cs) = DS_string
Proof
  metis_tac[fagt_10_8_u1_aux_str]
QED

(* aux for 10.8-u1: data nodes are the well-formed terms of a data sort *)
Theorem fagt_10_8_u1_aux_vd:
  !x. x IN ex108_VD <=>
      wf_term dsig ex96_X x /\ term_sort x IN dsig_SD
Proof
  simp[ex108_VD_def, PULL_EXISTS, fagt_10_8_u1_aux_car] >> metis_tac[]
QED

(* aux for 10.8-u1: T_DSIG(X) is a DSIG-algebra, attributing over the data sorts *)
Theorem fagt_10_8_u1_aux_alg:
  is_alg dsig ex96_T /\
  (!s1 s2. s1 IN dsig_SD /\ s2 IN dsig_SD /\ s1 <> s2 ==>
           DISJOINT (ex96_T.carrier s1) (ex96_T.carrier s2))
Proof
  conj_tac
  >- (simp[ex96_T_def] >> irule fagt_B_16_aux_alg >> simp[fagt_8_5_c2])
  >- (rw[DISJOINT_DEF, EXTENSION, fagt_10_8_u1_aux_car] >> metis_tac[])
QED

(* aux for 10.8-u1: the assignment n |-> 0 lands in T_DSIG(X) *)
Theorem fagt_10_8_u1_aux_asg:
  !s x. x IN ex96_X s ==> ex108_asg s x IN ex96_T.carrier s
Proof
  Cases >>
  rw[ex96_X_def, ex108_asg_def, fagt_10_8_u1_aux_car, ex108_zero_def,
     wf_term_def, term_sort_def, fagt_10_8_u1_aux_sig, ex96_X_def] >>
  simp[dsig_def]
QED

(* aux for 10.8-u1: m_3 keeps a data node in its sort *)
Theorem fagt_10_8_u1_aux_ext:
  !x. x IN ex108_VD ==>
      ext_asg ex96_T ex108_asg x IN ex96_T.carrier (term_sort x) /\
      ext_asg ex96_T ex108_asg x IN ex108_VD /\
      term_sort (ext_asg ex96_T ex108_asg x) = term_sort x
Proof
  gen_tac >> strip_tac >>
  `ext_asg ex96_T ex108_asg x IN ex96_T.carrier (term_sort x)` by
    (qspecl_then [`dsig`,`ex96_X`,`ex96_T`,`ex108_asg`,`x`] mp_tac
       fagt_B_16_aux_ext_in >>
     fs[fagt_10_8_u1_aux_vd, fagt_10_8_u1_aux_alg, fagt_10_8_u1_aux_asg]) >>
  fs[fagt_10_8_u1_aux_vd] >> fs[fagt_10_8_u1_aux_car]
QED

(* aux for 10.8-u1: L and AG_2 are attributed graphs over T_DSIG(X) *)
Theorem fagt_10_8_u1_aux_ag:
  is_attr_graph dsig dsig_SD ex108_L ex96_T /\
  is_attr_graph dsig dsig_SD ex108_AG2 ex96_T
Proof
  `TVar DS_nat "n" IN ex108_VD /\ ex108_zero IN ex108_VD /\
   !cs. ex108_str cs IN ex108_VD` by
    (rw[fagt_10_8_u1_aux_vd] >>
     simp[wf_term_def, term_sort_def, fagt_10_8_u1_aux_sig, ex96_X_def,
          dsig_SD_def, ex108_zero_def] >>
     metis_tac[fagt_10_8_u1_aux_str]) >>
  `wf_egraph ex108_L /\ wf_egraph ex108_AG2` by
    (simp[fagt_8_1_def] >> simp[ex108_L_def, ex108_AG2_def] >>
     rw[] >> simp[]) >>
  `ex108_L.VD = BIGUNION (IMAGE ex96_T.carrier dsig_SD) /\
   ex108_AG2.VD = BIGUNION (IMAGE ex96_T.carrier dsig_SD)` by
    simp[ex108_L_def, ex108_AG2_def, ex108_VD_def] >>
  `dsig_SD SUBSET dsig.sorts` by simp[fagt_8_5_c2] >>
  simp[fagt_8_4_def, fagt_10_8_u1_aux_alg]
QED

(* aux for 10.8-u1: the typing morphisms of L and AG_2 *)
Theorem fagt_10_8_u1_aux_typed:
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex89_TG (final_alg dsig)
    (ex108_tG ex108_L) ex108_tD /\
  is_attr_gmor dsig dsig_SD ex108_AG2 ex96_T ex89_TG (final_alg dsig)
    (ex108_tG ex108_AG2) ex108_tD
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `!cs. wf_term dsig ex96_X (ex108_str cs) /\ term_sort (ex108_str cs) = DS_string`
    by metis_tac[fagt_10_8_u1_aux_str] >>
  `is_attr_graph dsig dsig_SD ex89_TG (final_alg dsig)` by
    metis_tac[fagt_8_9_c2, fagt_8_7_atg_def] >>
  `is_hom dsig ex96_T (final_alg dsig) ex108_tD` by
    (simp[ex108_tD_def] >> irule fagt_B_11_c1_aux_5 >>
     simp[fagt_10_8_u1_aux_alg]) >>
  simp[fagt_8_4_mor_def, fagt_10_8_u1_aux_ag] >>
  rpt conj_tac
  >- (simp[fagt_8_1_egmor_def, ex108_tG_def] >>
      simp[ex108_L_def, ex89_TG_def, GSYM dsig_SD_def,
           fagt_10_8_u1_aux_vd, term_sort_def, DISJ_IMP_THM] >>
      rw[] >> simp[] >> fs[dsig_SD_def] >>
      fs[wf_term_def, fagt_10_8_u1_aux_sig, ex96_X_def])
  >- (rpt strip_tac >>
      fs[ex108_tG_def, ex108_tD_def, ex108_L_def, ex108_VD_def] >>
      fs[fagt_10_8_u1_aux_car] >> IF_CASES_TAC >>
      fs[PULL_EXISTS, fagt_10_8_u1_aux_car] >> metis_tac[fagt_10_8_u1_aux_car])
  >- (simp[fagt_8_1_egmor_def, ex108_tG_def] >>
      simp[ex108_AG2_def, ex89_TG_def, GSYM dsig_SD_def,
           fagt_10_8_u1_aux_vd, term_sort_def, DISJ_IMP_THM] >>
      rw[] >> simp[] >> fs[dsig_SD_def] >>
      simp[ex108_zero_def, term_sort_def] >>
      fs[wf_term_def, fagt_10_8_u1_aux_sig, ex96_X_def, ex108_zero_def] >>
      fs[fagt_10_8_u1_aux_str_sort, term_sort_def])
  >- (rpt strip_tac >>
      fs[ex108_tG_def, ex108_tD_def, ex108_AG2_def, ex108_VD_def] >>
      fs[fagt_10_8_u1_aux_car] >> IF_CASES_TAC >>
      fs[PULL_EXISTS, fagt_10_8_u1_aux_car] >> metis_tac[fagt_10_8_u1_aux_car])
QED

(* aux for 10.8-u1: m_3 is an attributed graph morphism *)
Theorem fagt_10_8_u1_aux_m3:
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex108_AG2 ex96_T ex108_m3G ex108_m3D
Proof
  `wf_sig dsig` by simp[fagt_8_5_c2] >>
  `TVar DS_nat "n" IN ex108_VD /\ ex108_zero IN ex108_VD` by
    (rw[fagt_10_8_u1_aux_vd] >>
     simp[wf_term_def, term_sort_def, fagt_10_8_u1_aux_sig, ex96_X_def,
          dsig_SD_def, ex108_zero_def]) >>
  simp[fagt_8_4_mor_def, fagt_10_8_u1_aux_ag] >> rpt conj_tac
  >- (simp[fagt_8_1_egmor_def, ex108_m3G_def, fagt_10_8_u1_aux_ext] >>
      simp[ex108_L_def, ex108_AG2_def] >> rw[fagt_10_8_u1_aux_ext] >>
      simp[fagt_10_8_u1_aux_vd, wf_term_def, term_sort_def, ex96_X_def,
           fagt_10_8_u1_aux_sig, dsig_SD_def, fagt_B_14_def, ex108_asg_def])
  >- (simp[ex108_m3D_def, ex96_T_def] >> irule fagt_B_16_aux_hom >>
      simp[GSYM ex96_T_def, fagt_10_8_u1_aux_alg, fagt_10_8_u1_aux_asg])
  >- (rpt strip_tac >>
      `x IN ex108_VD` by (simp[ex108_VD_def] >> metis_tac[]) >>
      fs[ex108_m3G_def, ex108_m3D_def, b16_bar_def] >>
      fs[ex96_T_def, fagt_B_16_aux_car])
QED

(* Constr 10.8-u1 p213 l4 | deps: Def 8.7, Def 8.8, Ex 8.9, Ex 9.6, Constr 8.5-c2 | proof: book *)
Theorem fagt_10_8_u1:
  is_attr_type_graph dsig dsig_SD ex89_TG /\
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex89_TG (final_alg dsig)
    (ex108_tG ex108_L) ex108_tD /\
  is_attr_gmor dsig dsig_SD ex108_AG2 ex96_T ex89_TG (final_alg dsig)
    (ex108_tG ex108_AG2) ex108_tD /\
  is_attr_gmor dsig dsig_SD ex108_L ex96_T ex108_AG2 ex96_T ex108_m3G ex108_m3D /\
  egmor_comp ex108_L (ex108_tG ex108_AG2) ex108_m3G = ex108_tG ex108_L /\
  (\s x. if x IN ex96_T.carrier s then ex108_tD s (ex108_m3D s x) else ARB) =
    ex108_tD
Proof
  rpt conj_tac
  >- metis_tac[fagt_8_9_c2]
  >- simp[fagt_10_8_u1_aux_typed]
  >- simp[fagt_10_8_u1_aux_typed]
  >- simp[fagt_10_8_u1_aux_m3]
  >- (simp[egmor_comp_def, egmor_component_equality, FUN_EQ_THM] >>
      rw[ex108_tG_def, ex108_m3G_def] >>
      gvs[ex108_L_def, ex108_AG2_def, fagt_10_8_u1_aux_ext])
  >- (simp[FUN_EQ_THM] >> rw[ex108_tD_def] >>
      `ex108_m3D s x IN ex96_T.carrier s` by
        (fs[ex108_m3D_def, b16_bar_def, GSYM fagt_B_16_aux_car,
            GSYM ex96_T_def] >>
         qspecl_then [`dsig`,`ex96_X`,`ex96_T`,`ex108_asg`,`x`] mp_tac
           fagt_B_16_aux_ext_in >>
         fs[fagt_10_8_u1_aux_car, fagt_10_8_u1_aux_alg,
            fagt_10_8_u1_aux_asg]) >>
      simp[])
QED
