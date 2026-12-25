Theory agraph11_4u1

Ancestors agraph11_3 agraph11_3c2 agraph11_3c1 agraph11_3c0 agraph8_9c2 agraph8_5c3 agraph8_5c2 agraph8_1 algB_11_2 algB_11on algB_7 algB_1 pred_set list

(* aux for 11.4-u1: one type for sorts, graph elements and values, as Thm 11.3 needs *)
Datatype:
  ex114_u = U_sort dsig_sort | U_vg ex89_vg | U_eg ex89_eg | U_ena ex89_ena
          | U_eea ex89_eea | U_val dsig_val | U_xvg ex85_vg | U_xeg ex85_eg
          | U_xena ex85_ena | U_xeea ex85_eea
End

(* aux for 11.4-u1: a value of D from its tagged form *)
Definition ex114_unval_def:
  ex114_unval x = case x of U_val v => v | _ => ARB
End

(* aux for 11.4-u1: DSIG of Ex 8.5 with its sorts tagged *)
Definition ex114_dsig_def:
  ex114_dsig =
    <| sorts := IMAGE U_sort dsig.sorts ;
       ops := (\(w,s). {op | ?w0 s0. w = MAP U_sort w0 /\ s = U_sort s0 /\
                                     op IN dsig.ops (w0,s0)}) |>
End

(* aux for 11.4-u1: the algebra D of Ex 8.5 with its values tagged *)
Definition ex114_D_def:
  ex114_D =
    <| carrier := (\s. case s of U_sort s0 => IMAGE U_val (fagt_8_5_c2.carrier s0)
                               | _ => {}) ;
       opfn := (\op args. U_val (fagt_8_5_c2.opfn op (MAP ex114_unval args))) |>
End

(* aux for 11.4-u1: ATG of Ex 8.9 with its elements tagged *)
Definition ex114_TG_def:
  ex114_TG =
    <| VG := IMAGE U_vg ex89_TG.VG ; EG := IMAGE U_eg ex89_TG.EG ;
       VD := IMAGE U_sort ex89_TG.VD ; ENA := IMAGE U_ena ex89_TG.ENA ;
       EEA := IMAGE U_eea ex89_TG.EEA ;
       sourceG := (\e. case e of U_eg x => U_vg (ex89_TG.sourceG x) | _ => ARB) ;
       targetG := (\e. case e of U_eg x => U_vg (ex89_TG.targetG x) | _ => ARB) ;
       sourceNA := (\e. case e of U_ena x => U_vg (ex89_TG.sourceNA x) | _ => ARB) ;
       targetNA := (\e. case e of U_ena x => U_sort (ex89_TG.targetNA x) | _ => ARB) ;
       sourceEA := (\e. case e of U_eea x => U_eg (ex89_TG.sourceEA x) | _ => ARB) ;
       targetEA := (\e. case e of U_eea x => U_sort (ex89_TG.targetEA x) | _ => ARB) |>
End

(* aux for 11.4-u1: AG of Ex 8.5/8.9 with its elements tagged *)
Definition ex114_AG_def:
  ex114_AG =
    <| VG := IMAGE U_xvg fagt_8_5_c3.VG ; EG := IMAGE U_xeg fagt_8_5_c3.EG ;
       VD := IMAGE U_val fagt_8_5_c3.VD ; ENA := IMAGE U_xena fagt_8_5_c3.ENA ;
       EEA := IMAGE U_xeea fagt_8_5_c3.EEA ;
       sourceG := (\e. case e of U_xeg x => U_xvg (fagt_8_5_c3.sourceG x) | _ => ARB) ;
       targetG := (\e. case e of U_xeg x => U_xvg (fagt_8_5_c3.targetG x) | _ => ARB) ;
       sourceNA := (\e. case e of U_xena x => U_xvg (fagt_8_5_c3.sourceNA x) | _ => ARB) ;
       targetNA := (\e. case e of U_xena x => U_val (fagt_8_5_c3.targetNA x) | _ => ARB) ;
       sourceEA := (\e. case e of U_xeea x => U_xeg (fagt_8_5_c3.sourceEA x) | _ => ARB) ;
       targetEA := (\e. case e of U_xeea x => U_val (fagt_8_5_c3.targetEA x) | _ => ARB) |>
End

(* aux for 11.4-u1: the typing t_G of Ex 8.9 with its elements tagged *)
Definition ex114_tG_def:
  ex114_tG =
    <| fVG := (\v. case v of U_xvg x => U_vg (ex89_tG.fVG x) | _ => ARB) ;
       fVD := (\v. case v of U_val x => U_sort (ex89_tG.fVD x) | _ => ARB) ;
       fEG := (\e. case e of U_xeg x => U_eg (ex89_tG.fEG x) | _ => ARB) ;
       fENA := (\e. case e of U_xena x => U_ena (ex89_tG.fENA x) | _ => ARB) ;
       fEEA := (\e. case e of U_xeea x => U_eea (ex89_tG.fEEA x) | _ => ARB) |>
End

(* aux for 11.4-u1: the data part t_D, t_{D,s}(x) = s *)
Definition ex114_tD_def:
  ex114_tD = (\s x. if x IN ex114_D.carrier s then s else ARB)
End

(* Constr 11.4-u1 p224 l28 | deps: Thm 11.3, Claim 8.9-c2, Def 11.2 | proof: book *)
Definition fagt_11_4_u1_def:
  fagt_11_4_u1 =
    ((agsig_G ex114_TG, dsig_lift ex114_dsig),
     fobj ex114_dsig ex114_TG ((ex114_AG, ex114_D), (ex114_tG, ex114_tD)))
End

(* aux for 11.4-u1: the parts of the tagged ATG *)
Theorem fagt_11_4_u1_aux_tg:
  ex114_TG.VG = {U_vg T_Method; U_vg T_Parameter; U_vg T_Class} /\
  ex114_TG.EG = {U_eg T_param; U_eg T_type} /\
  ex114_TG.ENA = {U_ena T_mname; U_ena T_noOfPars; U_ena T_pname; U_ena T_kind;
                  U_ena T_cname} /\
  ex114_TG.EEA = {U_eea T_order} /\
  (!x. ex114_TG.sourceG (U_eg x) = U_vg (ex89_TG.sourceG x)) /\
  (!x. ex114_TG.targetG (U_eg x) = U_vg (ex89_TG.targetG x)) /\
  (!x. ex114_TG.sourceNA (U_ena x) = U_vg (ex89_TG.sourceNA x)) /\
  (!x. ex114_TG.targetNA (U_ena x) = U_sort (ex89_TG.targetNA x)) /\
  (!x. ex114_TG.sourceEA (U_eea x) = U_eg (ex89_TG.sourceEA x)) /\
  (!x. ex114_TG.targetEA (U_eea x) = U_sort (ex89_TG.targetEA x))
Proof
  simp[ex114_TG_def] >> simp[ex89_TG_def]
QED

(* aux for 11.4-u1: the sorts of GSIG; DSIG is the data signature of Ex 8.5 *)
Theorem fagt_11_4_u1_aux_sorts:
  (FST (FST fagt_11_4_u1)).sorts =
    {U_vg T_Method; U_vg T_Parameter; U_vg T_Class;
     U_sort DS_string; U_sort DS_nat; U_sort DS_pDK;
     U_eg T_param; U_eg T_type;
     U_ena T_mname; U_ena T_noOfPars; U_ena T_pname; U_ena T_kind; U_ena T_cname;
     U_eea T_order} /\
  SND (FST fagt_11_4_u1) = dsig_lift ex114_dsig
Proof
  simp[fagt_11_4_u1_def, agsig_G_def, ex114_TG_def, ex89_TG_def, EXTENSION] >>
  gen_tac >> eq_tac >> rw[] >> simp[]
QED

(* aux for 11.4-u1: the src_e, tar_e operations, e.g. src_param : param -> Method *)
Theorem fagt_11_4_u1_aux_ops:
  INR (SrcG (U_eg T_param)) IN (FST (FST fagt_11_4_u1)).ops ([U_eg T_param], U_vg T_Method) /\
  INR (TarG (U_eg T_param)) IN (FST (FST fagt_11_4_u1)).ops ([U_eg T_param], U_vg T_Parameter) /\
  INR (SrcG (U_eg T_type)) IN (FST (FST fagt_11_4_u1)).ops ([U_eg T_type], U_vg T_Parameter) /\
  INR (TarG (U_eg T_type)) IN (FST (FST fagt_11_4_u1)).ops ([U_eg T_type], U_vg T_Class) /\
  INR (SrcNA (U_ena T_mname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_mname], U_vg T_Method) /\
  INR (TarNA (U_ena T_mname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_mname], U_sort DS_string) /\
  INR (SrcNA (U_ena T_noOfPars)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_noOfPars], U_vg T_Method) /\
  INR (TarNA (U_ena T_noOfPars)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_noOfPars], U_sort DS_nat) /\
  INR (SrcNA (U_ena T_pname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_pname], U_vg T_Parameter) /\
  INR (TarNA (U_ena T_pname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_pname], U_sort DS_string) /\
  INR (SrcNA (U_ena T_kind)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_kind], U_vg T_Parameter) /\
  INR (TarNA (U_ena T_kind)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_kind], U_sort DS_pDK) /\
  INR (SrcNA (U_ena T_cname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_cname], U_vg T_Class) /\
  INR (TarNA (U_ena T_cname)) IN (FST (FST fagt_11_4_u1)).ops ([U_ena T_cname], U_sort DS_string) /\
  INR (SrcEA (U_eea T_order)) IN (FST (FST fagt_11_4_u1)).ops ([U_eea T_order], U_eg T_param) /\
  INR (TarEA (U_eea T_order)) IN (FST (FST fagt_11_4_u1)).ops ([U_eea T_order], U_sort DS_nat)
Proof
  rewrite_tac[fagt_11_4_u1_def, pairTheory.FST] >>
  simp_tac (srw_ss()) [fagt_11_3_c0_aux_ops, fagt_11_4_u1_aux_tg] >>
  simp_tac (srw_ss()) [ex89_TG_def]
QED

(* aux for 11.4-u1: the graph carriers of A *)
Theorem fagt_11_4_u1_aux_car:
  (SND fagt_11_4_u1).carrier (U_vg T_Method) = {U_xvg X_m} /\
  (SND fagt_11_4_u1).carrier (U_vg T_Parameter) =
    {U_xvg (X_par 1); U_xvg (X_par 2); U_xvg (X_par 3)} /\
  (SND fagt_11_4_u1).carrier (U_vg T_Class) = {U_xvg X_c} /\
  (SND fagt_11_4_u1).carrier (U_eg T_param) =
    {U_xeg (X_mpar 1); U_xeg (X_mpar 2); U_xeg (X_mpar 3)} /\
  (SND fagt_11_4_u1).carrier (U_eg T_type) =
    {U_xeg (X_parc 1); U_xeg (X_parc 2); U_xeg (X_parc 3)} /\
  (SND fagt_11_4_u1).carrier (U_eea T_order) =
    {U_xeea (X_order 1); U_xeea (X_order 2); U_xeea (X_order 3)} /\
  (SND fagt_11_4_u1).carrier (U_ena T_mname) = {U_xena X_mname} /\
  (SND fagt_11_4_u1).carrier (U_ena T_noOfPars) = {U_xena X_noOfPars} /\
  (SND fagt_11_4_u1).carrier (U_ena T_cname) = {U_xena X_cname} /\
  (SND fagt_11_4_u1).carrier (U_ena T_pname) = {U_xena (X_pname 1); U_xena (X_pname 2)} /\
  (SND fagt_11_4_u1).carrier (U_ena T_kind) =
    {U_xena (X_kind 1); U_xena (X_kind 2); U_xena (X_kind 3)} /\
  (!s. s IN dsig.sorts ==>
       (SND fagt_11_4_u1).carrier (U_sort s) = IMAGE U_val (fagt_8_5_c2.carrier s))
Proof
  rewrite_tac[fagt_11_4_u1_def, pairTheory.SND, fobj_def, pairTheory.FST] >>
  simp_tac (srw_ss()) [falg_def] >> rpt conj_tac >> rpt strip_tac >>
  simp_tac (srw_ss()) [fcar_def, fagt_11_4_u1_aux_tg] >>
  simp_tac (srw_ss()) [EXTENSION, ex114_AG_def, ex114_tG_def, ex114_D_def, PULL_EXISTS] >>
  TRY (gen_tac >> eq_tac >> rw[] >>
       gvs[fagt_8_5_c3_def, ex89_tG_def] >> NO_TAC) >>
  gvs[dsig_def]
QED

(* aux for 11.4-u1: on arguments of the right sorts, A computes as src, tar and D *)
Theorem fagt_11_4_u1_aux_app:
  !op e x y.
    (?s. op IN (FST (FST fagt_11_4_u1)).ops ([e],s)) /\ x IN (SND fagt_11_4_u1).carrier e /\
    fraw ex114_AG ex114_D op [x] = y ==>
    (SND fagt_11_4_u1).opfn op [x] = y
Proof
  rewrite_tac[fagt_11_4_u1_def, pairTheory.FST, pairTheory.SND, fobj_def] >>
  rpt strip_tac >> simp_tac (srw_ss()) [falg_def] >>
  IF_CASES_TAC >- fs[] >>
  fs[falg_def] >> first_x_assum (qspecl_then [`[e]`,`s`] mp_tac) >> simp[fagt_11_2_def] >>
  rpt strip_tac >> `i = 0` by decide_tac >> fs[]
QED

(* aux for 11.4-u1: src and tar of A on the elements of the graph sorts *)
Theorem fagt_11_4_u1_aux_srctar:
  !i. i IN {1n; 2; 3} ==>
    (SND fagt_11_4_u1).opfn (INR (SrcG (U_eg T_param))) [U_xeg (X_mpar i)] = U_xvg X_m /\
    (SND fagt_11_4_u1).opfn (INR (TarG (U_eg T_param))) [U_xeg (X_mpar i)] = U_xvg (X_par i) /\
    (SND fagt_11_4_u1).opfn (INR (SrcG (U_eg T_type))) [U_xeg (X_parc i)] = U_xvg (X_par i) /\
    (SND fagt_11_4_u1).opfn (INR (TarG (U_eg T_type))) [U_xeg (X_parc i)] = U_xvg X_c /\
    (SND fagt_11_4_u1).opfn (INR (SrcEA (U_eea T_order))) [U_xeea (X_order i)] =
      U_xeg (X_mpar i) /\
    (SND fagt_11_4_u1).opfn (INR (TarEA (U_eea T_order))) [U_xeea (X_order i)] =
      U_val (V_nat i)
Proof
  rpt strip_tac >> gvs[] >> rpt conj_tac >>
  irule fagt_11_4_u1_aux_app >>
  simp_tac (srw_ss()) [fraw_def, ex114_AG_def] >>
  simp_tac (srw_ss()) [fagt_8_5_c3_def] >>
  FIRST (map (fn t => qexists_tac t >> simp[fagt_11_4_u1_aux_car] >>
                       metis_tac[fagt_11_4_u1_aux_ops] >> NO_TAC)
              [`U_eg T_param`, `U_eg T_type`, `U_eea T_order`])
QED

(* aux for 11.4-u1: the data operations of A are those of D *)
Theorem fagt_11_4_u1_aux_data:
  !op w s args.
    op IN dsig.ops (w,s) /\ LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fagt_8_5_c2.carrier (EL i w)) ==>
    (SND fagt_11_4_u1).opfn (INL op) (MAP U_val args) =
      U_val (fagt_8_5_c2.opfn op args)
Proof
  rpt strip_tac >>
  `MAP ex114_unval (MAP U_val args) = args` by
    simp[MAP_MAP_o, combinTheory.o_DEF, ex114_unval_def] >>
  `?w0 s0. INL op IN (agsig_union (agsig_G ex114_TG) (dsig_lift ex114_dsig)).ops (w0, s0) /\
           LENGTH (MAP U_val args) = LENGTH w0 /\
           !i. i < LENGTH w0 ==>
               EL i (MAP U_val args) IN fcar ex114_TG ex114_AG ex114_D ex114_tG (EL i w0)` by
    (qexistsl_tac [`MAP U_sort w`, `U_sort s`] >>
     simp[fagt_11_2_def, dsig_lift_def, ex114_dsig_def, EL_MAP] >>
     rpt strip_tac >>
     TRY (disj2_tac >> qexists_tac `w` >> simp[] >> NO_TAC) >>
     `~(U_sort (EL i w) IN ex114_TG.VG) /\ ~(U_sort (EL i w) IN ex114_TG.EG) /\
      ~(U_sort (EL i w) IN ex114_TG.ENA) /\ ~(U_sort (EL i w) IN ex114_TG.EEA)` by
       simp[ex114_TG_def] >>
     simp[fcar_def, ex114_D_def]) >>
  simp[fagt_11_4_u1_def, fobj_def, falg_def] >>
  IF_CASES_TAC >- simp[fraw_def, ex114_D_def] >>
  fs[] >> metis_tac[LENGTH_MAP]
QED
