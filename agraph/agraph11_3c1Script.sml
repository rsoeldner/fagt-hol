Theory agraph11_3c1

Ancestors algB_11on agraph11_3c0 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_9 algB_8 algB_7 algB_1 pred_set list

(* aux for 11.3-c1: data sorts and the node and edge types of TG are pairwise disjoint *)
Definition tgdisj_def:
  tgdisj (DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph) <=>
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA
End

(* aux for 11.3-c1: the carrier of a sort is the fibre of the typing over it *)
Definition fcar_def:
  fcar (TG : ('s, 's, 's, 's, 's) egraph)
       (G : ('s, 's, 's, 's, 's) egraph) (D : ('s, 'o, 's) alg) fG s =
    if s IN TG.VG then {v | v IN G.VG /\ fG.fVG v = s}
    else if s IN TG.EG then {e | e IN G.EG /\ fG.fEG e = s}
    else if s IN TG.ENA then {e | e IN G.ENA /\ fG.fENA e = s}
    else if s IN TG.EEA then {e | e IN G.EEA /\ fG.fEEA e = s}
    else D.carrier s
End

(* aux for 11.3-c1: data operations of D; src_e, tar_e are source and target of G *)
Definition fraw_def:
  fraw (G : ('s, 's, 's, 's, 's) egraph) (D : ('s, 'o, 's) alg)
       (op : 'o + 's agsig_op) (args : 's list) =
    case op of
      INL d => D.opfn d args
    | INR (SrcG e) => G.sourceG (HD args)
    | INR (TarG e) => G.targetG (HD args)
    | INR (SrcNA e) => G.sourceNA (HD args)
    | INR (TarNA e) => G.targetNA (HD args)
    | INR (SrcEA e) => G.sourceEA (HD args)
    | INR (TarEA e) => G.targetEA (HD args)
End

(* aux for 11.3-c1: the AGSIG(ATG)-algebra F(AG) *)
Definition falg_def:
  falg (DSIG : ('o, 's) alg_sig) TG G D fG =
    <| carrier := fcar TG G D fG ;
       opfn := \op args.
         if ?w s. op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
                  LENGTH args = LENGTH w /\
                  !i. i < LENGTH w ==> EL i args IN fcar TG G D fG (EL i w)
         then fraw G D op args else ARB |>
End

(* aux for 11.3-c1 *)
Theorem fagt_11_3_c1_aux_car:
  !DSIG TG G D fG s.
    tgdisj DSIG TG ==>
    (s IN TG.VG ==> fcar TG G D fG s = {v | v IN G.VG /\ fG.fVG v = s}) /\
    (s IN TG.EG ==> fcar TG G D fG s = {e | e IN G.EG /\ fG.fEG e = s}) /\
    (s IN TG.ENA ==> fcar TG G D fG s = {e | e IN G.ENA /\ fG.fENA e = s}) /\
    (s IN TG.EEA ==> fcar TG G D fG s = {e | e IN G.EEA /\ fG.fEEA e = s}) /\
    (s IN DSIG.sorts ==> fcar TG G D fG s = D.carrier s)
Proof
  rw[fcar_def, tgdisj_def] >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

(* aux for 11.3-c1 *)
Theorem fagt_11_3_c1_aux_mem:
  !DSIG.
  (!TG G D fG s x. tgdisj DSIG TG /\ s IN TG.VG ==>
     (x IN fcar TG G D fG s <=> x IN G.VG /\ fG.fVG x = s)) /\
  (!TG G D fG s x. tgdisj DSIG TG /\ s IN TG.EG ==>
     (x IN fcar TG G D fG s <=> x IN G.EG /\ fG.fEG x = s)) /\
  (!TG G D fG s x. tgdisj DSIG TG /\ s IN TG.ENA ==>
     (x IN fcar TG G D fG s <=> x IN G.ENA /\ fG.fENA x = s)) /\
  (!TG G D fG s x. tgdisj DSIG TG /\ s IN TG.EEA ==>
     (x IN fcar TG G D fG s <=> x IN G.EEA /\ fG.fEEA x = s)) /\
  (!TG G D fG s x. tgdisj DSIG TG /\ s IN DSIG.sorts ==>
     (x IN fcar TG G D fG s <=> x IN D.carrier s))
Proof
  gen_tac >> rpt conj_tac >> rpt strip_tac >> fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >>
  simp[fcar_def] >> rw[] >> metis_tac[]
QED

(* aux for 11.3-c1: what the typing gives *)
Theorem fagt_11_3_c1_aux_typ:
  !DSIG Sd zc TG G D t.
    is_typed_attr_graph DSIG Sd zc TG (G, D) t /\ (!s. s IN DSIG.sorts ==> zc s = s) ==>
    wf_egraph G /\ wf_egraph TG /\ is_egmor G TG (FST t) /\ is_alg DSIG D /\
    (!x. x IN TG.VD ==> x IN DSIG.sorts) /\
    (!x s. x IN G.VD /\ (FST t).fVD x = s ==> x IN D.carrier s)
Proof
  rpt gen_tac >>
  simp[fagt_8_7_def, fagt_8_7_atg_def, fagt_8_6_def, fagt_8_4_mor_def,
       fagt_8_4_def] >>
  strip_tac >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> qpat_x_assum `TG.VD = _` SUBST_ALL_TAC >>
      fs[IN_BIGUNION, SUBSET_DEF] >>
      rename1 `x IN (final_alg_on zc DSIG).carrier sx` >>
      `sx IN DSIG.sorts` by metis_tac[] >>
      gvs[final_alg_on_carrier])
  >> rpt strip_tac >>
  `?s'. s' IN Sd /\ x IN D.carrier s'` by
    (gvs[IN_BIGUNION] >> metis_tac[]) >>
  `SND t s' x IN (final_alg_on zc DSIG).carrier s'` by
    (fs[fagt_B_8_def] >> metis_tac[]) >>
  `s' IN DSIG.sorts` by fs[SUBSET_DEF] >>
  fs[final_alg_on_carrier] >> metis_tac[]
QED

(* aux for 11.3-c1: the operations land in the right carriers *)
Theorem fagt_11_3_c1_aux_raw:
  !DSIG Sd zc TG G D t op w s args.
    wf_sig DSIG /\ is_typed_attr_graph DSIG Sd zc TG (G, D) t /\ tgdisj DSIG TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fcar TG G D (FST t) (EL i w)) ==>
    fraw G D op args IN fcar TG G D (FST t) s
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_11_3_c1_aux_typ >> strip_tac >>
  qabbrev_tac `fG = FST t` >>
  fs[fagt_11_2_def]
  >- (qpat_x_assum `op IN _`
        (strip_assume_tac o SIMP_RULE std_ss [fagt_11_3_c0_aux_ops]) >>
      gvs[LENGTH_EQ_NUM_compute] >>
      fs[fagt_8_1_def, fagt_8_1_egmor_def] >>
      qpat_x_assum `h IN _` mp_tac >> qpat_x_assum `tgdisj _ _` mp_tac >>
      simp[tgdisj_def, DISJOINT_DEF, EXTENSION] >> rpt strip_tac >>
      pop_assum mp_tac >> simp[fcar_def] >> rw[] >>
      simp[fraw_def] >> metis_tac[])
  >> fs[dsig_lift_def] >> gvs[] >>
  `s IN DSIG.sorts /\ set w SUBSET DSIG.sorts` by
    (fs[fagt_B_1_def] >> CCONTR_TAC >> fs[] >> metis_tac[NOT_IN_EMPTY]) >>
  `!i. i < LENGTH w ==> EL i w IN DSIG.sorts` by
    (fs[SUBSET_DEF] >> metis_tac[MEM_EL]) >>
  `!i. i < LENGTH w ==> EL i args IN D.carrier (EL i w)` by
    (rpt strip_tac >>
     `EL i w IN DSIG.sorts /\ EL i args IN fcar TG G D fG (EL i w)` by simp[] >>
     `EL i w NOTIN TG.VG /\ EL i w NOTIN TG.EG /\ EL i w NOTIN TG.ENA /\
      EL i w NOTIN TG.EEA` by
       (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
     qpat_x_assum `EL i args IN fcar _ _ _ _ _` mp_tac >>
     qpat_x_assum `!i. i < LENGTH w ==> EL i args IN _` kall_tac >>
     simp[fcar_def]) >>
  `D.opfn x args IN D.carrier s` by
    (fs[fagt_B_7_def] >> metis_tac[]) >>
  `s NOTIN TG.VG /\ s NOTIN TG.EG /\ s NOTIN TG.ENA /\ s NOTIN TG.EEA` by
    (fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  simp[fraw_def, fcar_def]
QED

(* aux for 11.3-c1: the operations of F(AG) on fitting arguments *)
Theorem fagt_11_3_c1_aux_fop:
  !DSIG TG G D fG op w s args.
    op IN (agsig_union (agsig_G TG) (dsig_lift DSIG)).ops (w, s) /\
    LENGTH args = LENGTH w /\
    (!i. i < LENGTH w ==> EL i args IN fcar TG G D fG (EL i w)) ==>
    (falg DSIG TG G D fG).opfn op args = fraw G D op args
Proof
  rpt strip_tac >> simp[falg_def] >> IF_CASES_TAC >> simp[] >>
  `F` suffices_by simp[] >>
  qpat_x_assum `~_` mp_tac >> simp[] >>
  qexistsl_tac [`w`, `s`] >> simp[]
QED

(* Claim 11.3-c1 p223 l3 | deps: Claim 11.3-c0, Def 8.1, Def 8.4, Def 8.7, Def 11.1, Def 11.2, Def B.9, Def B.11 | proof: book *)
Theorem fagt_11_3_c1:
    !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) G D t.
      wf_sig DSIG /\
      is_typed_attr_graph DSIG Sd zc TG (G, D) t /\
      (!s. s IN DSIG.sorts ==> zc s = s) /\
      DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
      DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
      DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
      falg DSIG TG G D (FST t) IN
        (AGSIG_Alg (agsig_G TG) (dsig_lift DSIG)).obj /\
      (!s. s IN TG.VG ==>
         (falg DSIG TG G D (FST t)).carrier s = {v | v IN G.VG /\ (FST t).fVG v = s}) /\
      (!s. s IN TG.EG ==>
         (falg DSIG TG G D (FST t)).carrier s = {e | e IN G.EG /\ (FST t).fEG e = s}) /\
      (!s. s IN TG.ENA ==>
         (falg DSIG TG G D (FST t)).carrier s = {e | e IN G.ENA /\ (FST t).fENA e = s}) /\
      (!s. s IN TG.EEA ==>
         (falg DSIG TG G D (FST t)).carrier s = {e | e IN G.EEA /\ (FST t).fEEA e = s}) /\
      (!s. s IN DSIG.sorts ==> (falg DSIG TG G D (FST t)).carrier s = D.carrier s) /\
      (!op w s args.
         op IN DSIG.ops (w, s) /\ LENGTH args = LENGTH w /\
         (!i. i < LENGTH w ==> EL i args IN D.carrier (EL i w)) ==>
         (falg DSIG TG G D (FST t)).opfn (INL op) args = D.opfn op args) /\
      (!e x. e IN TG.EG /\ x IN G.EG /\ (FST t).fEG x = e ==>
         (falg DSIG TG G D (FST t)).opfn (INR (SrcG e)) [x] = G.sourceG x /\
         (falg DSIG TG G D (FST t)).opfn (INR (TarG e)) [x] = G.targetG x) /\
      (!e x. e IN TG.ENA /\ x IN G.ENA /\ (FST t).fENA x = e ==>
         (falg DSIG TG G D (FST t)).opfn (INR (SrcNA e)) [x] = G.sourceNA x /\
         (falg DSIG TG G D (FST t)).opfn (INR (TarNA e)) [x] = G.targetNA x) /\
      (!e x. e IN TG.EEA /\ x IN G.EEA /\ (FST t).fEEA x = e ==>
         (falg DSIG TG G D (FST t)).opfn (INR (SrcEA e)) [x] = G.sourceEA x /\
         (falg DSIG TG G D (FST t)).opfn (INR (TarEA e)) [x] = G.targetEA x)
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  drule fagt_11_3_c1_aux_typ >> strip_tac >>
  `!s x. s IN TG.EG UNION TG.ENA UNION TG.EEA \/ s IN DSIG.sorts \/ s IN TG.VG ==>
         (x IN fcar TG G D (FST t) s <=>
          (s IN TG.VG /\ x IN G.VG /\ (FST t).fVG x = s) \/
          (s IN TG.EG /\ x IN G.EG /\ (FST t).fEG x = s) \/
          (s IN TG.ENA /\ x IN G.ENA /\ (FST t).fENA x = s) \/
          (s IN TG.EEA /\ x IN G.EEA /\ (FST t).fEEA x = s) \/
          (s IN DSIG.sorts /\ x IN D.carrier s))` by
    (rpt gen_tac >> strip_tac >> fs[tgdisj_def, DISJOINT_DEF, EXTENSION] >>
     simp[fcar_def] >> rw[] >> metis_tac[]) >>
  rpt conj_tac
  >- (simp[fagt_11_2_cat_def, fagt_B_9_def, fagt_B_7_def] >> rpt conj_tac
      >- (rpt strip_tac >>
          fs[falg_def, fagt_11_2_def, agsig_G_def, dsig_lift_def, fcar_def] >>
          fs[fagt_B_7_def])
      >- (rpt strip_tac >> simp[falg_def] >>
          IF_CASES_TAC >- (irule fagt_11_3_c1_aux_raw >> fs[falg_def] >> metis_tac[]) >>
          fs[falg_def] >> metis_tac[])
      >> rpt strip_tac >> fs[falg_def] >> rw[] >> metis_tac[])
  >- (rpt strip_tac >> simp[falg_def] >> metis_tac[fagt_11_3_c1_aux_car])
  >- (rpt strip_tac >> simp[falg_def] >> metis_tac[fagt_11_3_c1_aux_car])
  >- (rpt strip_tac >> simp[falg_def] >> metis_tac[fagt_11_3_c1_aux_car])
  >- (rpt strip_tac >> simp[falg_def] >> metis_tac[fagt_11_3_c1_aux_car])
  >- (rpt strip_tac >> simp[falg_def] >> metis_tac[fagt_11_3_c1_aux_car])
  >- (rpt strip_tac >>
      `!i. i < LENGTH w ==> EL i w IN DSIG.sorts` by
        (`set w SUBSET DSIG.sorts` by
           (fs[fagt_B_1_def] >> CCONTR_TAC >> fs[] >> metis_tac[NOT_IN_EMPTY]) >>
         fs[SUBSET_DEF] >> metis_tac[MEM_EL]) >>
      `(falg DSIG TG G D (FST t)).opfn (INL op) args = fraw G D (INL op) args`
        suffices_by simp[fraw_def] >>
      irule fagt_11_3_c1_aux_fop >>
      qexistsl_tac [`s`, `w`] >>
      simp[fagt_11_2_def, dsig_lift_def] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> conj_tac >>
  (qmatch_goalsub_abbrev_tac `opfn opp [x]` >>
   `(falg DSIG TG G D (FST t)).opfn opp [x] = fraw G D opp [x]`
     suffices_by simp[Abbr `opp`, fraw_def] >>
   irule fagt_11_3_c1_aux_fop >>
   simp[Abbr `opp`, fagt_11_2_def, fagt_11_3_c0_aux_ops, PULL_EXISTS] >>
   CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `[e]` >> simp[] >>
   fs[tgdisj_def, DISJOINT_DEF, EXTENSION, fcar_def] >> metis_tac[])
QED
