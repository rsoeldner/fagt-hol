Theory agraph8_13c2

Ancestors agraph8_12 agraph8_10 agraph8_5c1 agraph8_5c3 agraph8_5c2 agraph8_6 agraph8_4 agraph8_1 algB_7 algB_1 pred_set list

(* aux for 8.13-c2: AG^0 of Fig 8.1, one class node c with cname = Nat *)
Definition ex813_G0_def:
  ex813_G0 =
    <| VG := {X_c} ;
       EG := {} ;
       VD := fagt_8_5_c3.VD ;
       ENA := {X_cname} ;
       EEA := {} ;
       sourceG := fagt_8_5_c3.sourceG ; targetG := fagt_8_5_c3.targetG ;
       sourceNA := fagt_8_5_c3.sourceNA ; targetNA := fagt_8_5_c3.targetNA ;
       sourceEA := fagt_8_5_c3.sourceEA ; targetEA := fagt_8_5_c3.targetEA |>
End

(* aux for 8.13-c2: AG^2 of Fig 8.1; its method m2 is the node X_m of this graph *)
(* fac = [31;26;28], p4 = [41;56], p5 = [41;57], Nat = [13;26;45] as in Ex B.10 *)
Definition ex813_G2_def:
  ex813_G2 =
    <| VG := {X_m; X_c; X_par 4; X_par 5} ;
       EG := {X_mpar 4; X_mpar 5; X_parc 4; X_parc 5} ;
       VD := fagt_8_5_c3.VD ;
       ENA := {X_mname; X_noOfPars; X_cname; X_pname 4; X_pname 5;
               X_kind 4; X_kind 5} ;
       EEA := {X_order 4; X_order 5} ;
       sourceG := (\e. case e of X_mpar i => X_m | X_parc i => X_par i) ;
       targetG := (\e. case e of X_mpar i => X_par i | X_parc i => X_c) ;
       sourceNA := (\e. case e of X_mname => X_m | X_noOfPars => X_m
                                | X_cname => X_c | X_pname i => X_par i
                                | X_kind i => X_par i) ;
       targetNA := (\e. case e of
                          X_mname => V_string [31; 26; 28]
                        | X_noOfPars => V_nat 2
                        | X_cname => V_string [13; 26; 45]
                        | X_pname i => V_string [41; 52 + i]
                        | X_kind i => V_pdk (if i = 5 then PK_return else PK_in)) ;
       sourceEA := (\e. case e of X_order i => X_mpar i) ;
       targetEA := (\e. case e of X_order i => V_nat (i - 3)) |>
End

(* aux for 8.13-c2: the inclusion of AG^0, identity on the data *)
Definition ex813_incl_def:
  ex813_incl =
    (egmor_id ex813_G0, (\s x. if x IN fagt_8_5_c2.carrier s then x else ARB))
End

(* aux for 8.13-c2: an inclusion of attributed graphs over one algebra is in M *)
Theorem fagt_8_13_c2_aux_incl:
  !SIG Sd G0 G1 D.
    is_attr_graph SIG Sd G0 D /\ is_attr_graph SIG Sd G1 D /\
    G0.VG SUBSET G1.VG /\ G0.EG SUBSET G1.EG /\ G0.ENA SUBSET G1.ENA /\
    G0.EEA SUBSET G1.EEA /\ G0.VD = G1.VD /\
    (!e. e IN G0.EG ==> G1.sourceG e = G0.sourceG e /\ G1.targetG e = G0.targetG e) /\
    (!e. e IN G0.ENA ==> G1.sourceNA e = G0.sourceNA e /\ G1.targetNA e = G0.targetNA e) /\
    (!e. e IN G0.EEA ==> G1.sourceEA e = G0.sourceEA e /\ G1.targetEA e = G0.targetEA e) ==>
    is_M_attr_mor SIG Sd (G0,D) (G1,D)
      (egmor_id G0, (\s x. if x IN D.carrier s then x else ARB))
Proof
  rpt strip_tac >>
  `is_alg SIG D /\ wf_egraph G0` by fs[fagt_8_4_def] >>
  simp[fagt_8_10_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_12_aux_idhom] >>
  rpt conj_tac
  >- (fs[fagt_8_1_egmor_def, egmor_id_def, SUBSET_DEF, fagt_8_1_def] >>
      rw[] >> fs[] >> metis_tac[])
  >- (rpt strip_tac >> fs[fagt_8_4_def, egmor_id_def] >> metis_tac[])
  >> rw[INJ_DEF, BIJ_DEF, SURJ_DEF, egmor_id_def] >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 8.13-c2: the data part of AG^0 and AG^2 is the one of Ex 8.5 *)
Theorem fagt_8_13_c2_aux_vd:
  fagt_8_5_c3.VD = BIGUNION (IMAGE fagt_8_5_c2.carrier dsig_SD)
Proof
  simp[fagt_8_5_c3_def, dsig_SD_def, EXTENSION] >> metis_tac[]
QED

(* aux for 8.13-c2 *)
Theorem fagt_8_13_c2_aux_G0:
  is_attr_graph dsig dsig_SD ex813_G0 fagt_8_5_c2
Proof
  mp_tac fagt_8_5_c1 >> simp[fagt_8_4_def] >> strip_tac >>
  simp[ex813_G0_def] >>
  fs[fagt_8_1_def, fagt_8_5_c3_def] >>
  qexists_tac `fagt_8_5_c2.carrier DS_string` >>
  simp[fagt_8_5_c2_def, dsig_carrier_def] >>
  qexists_tac `DS_string` >> simp[dsig_SD_def]
QED

(* aux for 8.13-c2 *)
Theorem fagt_8_13_c2_aux_G2:
  is_attr_graph dsig dsig_SD ex813_G2 fagt_8_5_c2
Proof
  `wf_egraph ex813_G2` by (
     simp[fagt_8_1_def, ex813_G2_def, fagt_8_5_c3_def] >> rw[] >>
     simp[fagt_8_5_c2_def, dsig_carrier_def]) >>
  mp_tac fagt_8_5_c1 >> simp[fagt_8_4_def] >> strip_tac >>
  fs[ex813_G2_def, fagt_8_5_c3_def]
QED

(* aux for 8.13-c2: f : AG^0 -> AG^1 is in M *)
Theorem fagt_8_13_c2_aux_f:
  is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
    ex813_incl
Proof
  simp[ex813_incl_def] >> irule fagt_8_13_c2_aux_incl >>
  simp[fagt_8_13_c2_aux_G0, fagt_8_5_c1] >>
  simp[ex813_G0_def, fagt_8_5_c3_def]
QED

(* aux for 8.13-c2: g : AG^0 -> AG^2 is in M *)
Theorem fagt_8_13_c2_aux_g:
  is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (ex813_G2, fagt_8_5_c2)
    ex813_incl
Proof
  simp[ex813_incl_def] >> irule fagt_8_13_c2_aux_incl >>
  simp[fagt_8_13_c2_aux_G0, fagt_8_13_c2_aux_G2] >>
  simp[ex813_G0_def, ex813_G2_def, fagt_8_5_c3_def]
QED

(* aux for 8.13-c2: the element types of Ex 8.5 are infinite *)
Theorem fagt_8_13_c2_aux_inf:
  INFINITE univ(:ex85_vg) /\ INFINITE univ(:ex85_eg) /\
  INFINITE univ(:ex85_ena) /\ INFINITE univ(:ex85_eea)
Proof
  rpt conj_tac >> simp[infinite_num_inj]
  >- (qexists_tac `X_par` >> simp[INJ_DEF])
  >- (qexists_tac `X_mpar` >> simp[INJ_DEF])
  >- (qexists_tac `X_pname` >> simp[INJ_DEF])
  >> qexists_tac `X_order` >> simp[INJ_DEF]
QED

(* Claim 8.13-c2 p178 l27 | deps: Def 8.10, Fact 8.12 | proof: book *)
Theorem fagt_8_13_c2:
  SND ex813_incl = (\s x. if x IN fagt_8_5_c2.carrier s then x else ARB) /\
  is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
    ex813_incl /\
  is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (ex813_G2, fagt_8_5_c2)
    ex813_incl /\
  (?AG3 f' g'. apo (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
                   (ex813_G2, fagt_8_5_c2) ex813_incl ex813_incl AG3 f' g') /\
  (!AG3 f' g'. apo (ex813_G0, fagt_8_5_c2) (fagt_8_5_c3, fagt_8_5_c2)
                   (ex813_G2, fagt_8_5_c2) ex813_incl ex813_incl AG3 f' g' ==>
               is_pushout (AGraphs dsig dsig_SD)
                 ((ex813_G0, fagt_8_5_c2), (fagt_8_5_c3, fagt_8_5_c2),
                  (ex813_G2, fagt_8_5_c2), AG3)
                 (ex813_incl, ex813_incl) (f', g'))
Proof
  `is_M_attr_mor dsig dsig_SD (ex813_G0, fagt_8_5_c2) (ex813_G2, fagt_8_5_c2)
     ex813_incl` by simp[fagt_8_13_c2_aux_g] >>
  `ex813_incl IN (AGraphs dsig dsig_SD).hom (ex813_G0, fagt_8_5_c2)
                                            (ex813_G2, fagt_8_5_c2)` by
    fs[fagt_8_10_def] >>
  rpt conj_tac
  >- simp[ex813_incl_def]
  >- simp[fagt_8_13_c2_aux_f]
  >- simp[]
  >- (irule (CONJUNCT1 fagt_8_12) >>
      simp[fagt_8_13_c2_aux_inf] >>
      qexistsl_tac [`dsig`, `dsig_SD`] >> simp[fagt_8_13_c2_aux_f])
  >> rpt strip_tac >>
  qspecl_then [`dsig`, `dsig_SD`, `(ex813_G0, fagt_8_5_c2)`,
               `(fagt_8_5_c3, fagt_8_5_c2)`, `(ex813_G2, fagt_8_5_c2)`,
               `ex813_incl`, `ex813_incl`, `AG3`, `f'`, `g'`]
    mp_tac (CONJUNCT1 (CONJUNCT2 fagt_8_12)) >>
  simp[fagt_8_13_c2_aux_f]
QED
