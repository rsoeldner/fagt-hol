Theory agraph11_3c1

Ancestors agraph11_3c0 agraph8_7 agraph8_6 agraph8_4 agraph8_1 algB_11_2 algB_11_1 algB_11 algB_9 algB_8 algB_7 algB_1 pred_set list

(* aux for 11.3-c1: data sorts and the node and edge sorts of TG are pairwise disjoint *)
Definition tgdisj_def:
  tgdisj (DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph) <=>
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA
End

(* aux for 11.3-c1: the carrier of a sort is the fibre of the typing over it *)
Definition fcar_def:
  fcar (TG : ('s, 's, 's, 's, 's) egraph)
       (G : ('s, 's, 's, 's, 's) egraph)
       (D : ('s, 'o, 's) alg)
       (fG : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor) s =
    if s IN TG.VG then {v | v IN G.VG /\ fG.fVG v = s}
    else if s IN TG.EG then {e | e IN G.EG /\ fG.fEG e = s}
    else if s IN TG.ENA then {e | e IN G.ENA /\ fG.fENA e = s}
    else if s IN TG.EEA then {e | e IN G.EEA /\ fG.fEEA e = s}
    else D.carrier s
End

(* aux for 11.3-c1: data operations of D; src_e, tar_e are source and target of G *)
Definition fraw_def:
  fraw (G : ('s, 's, 's, 's, 's) egraph)
       (D : ('s, 'o, 's) alg)
       (op : 'o + 's agsig_op) args =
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
  falg (DSIG : ('o, 's) alg_sig) (TG : ('s, 's, 's, 's, 's) egraph)
       (G : ('s, 's, 's, 's, 's) egraph)
       (D : ('s, 'o, 's) alg)
       (fG : ('s,'s,'s,'s,'s,'s,'s,'s,'s,'s) egmor) =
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
  !DSIG Sd TG G D t.
    is_typed_attr_graph DSIG Sd TG (G, D) t ==>
    wf_egraph G /\ wf_egraph TG /\ is_egmor G TG (FST t) /\ is_alg DSIG D /\
    (!x. x IN TG.VD ==> x IN DSIG.sorts) /\
    (!x s. x IN G.VD /\ (FST t).fVD x = s ==> x IN D.carrier s)
Proof
  rpt gen_tac >>
  simp[fagt_8_7_def, fagt_8_7_atg_def, fagt_8_6_def, fagt_8_4_mor_def,
       fagt_8_4_def] >>
  strip_tac >> simp[] >> rpt conj_tac
  >- (rpt strip_tac >> qpat_x_assum `TG.VD = _` SUBST_ALL_TAC >>
      fs[IN_BIGUNION, fagt_B_11_def, SUBSET_DEF] >>
      qpat_x_assum `x IN (if _ then _ else _)` mp_tac >> rw[])
  >> rpt strip_tac >>
  `?s'. s' IN Sd /\ x IN D.carrier s'` by
    (gvs[IN_BIGUNION] >> metis_tac[]) >>
  `SND t s' x IN (final_alg DSIG).carrier s'` by
    (fs[fagt_B_8_def] >> metis_tac[]) >>
  `s' IN DSIG.sorts` by fs[SUBSET_DEF] >>
  fs[fagt_B_11_def] >> metis_tac[]
QED

(* aux for 11.3-c1: the operations land in the right carriers *)
Theorem fagt_11_3_c1_aux_raw:
  !DSIG Sd TG G D t op w s args.
    wf_sig DSIG /\ is_typed_attr_graph DSIG Sd TG (G, D) t /\ tgdisj DSIG TG /\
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

(* Claim 11.3-c1 p223 l3 | deps: Def 8.1, Def 8.4, Def 8.7, Def 11.1, Def 11.2, Def B.9, Def B.11, Claim 11.3-c0 | proof: book *) 
Theorem fagt_11_3_c1 :
  !(DSIG : ('o, 's) alg_sig) Sd (TG : ('s, 's, 's, 's, 's) egraph)
   (G : ('s, 's, 's, 's, 's) egraph) (D : ('s, 'o, 's) alg) t.
    wf_sig DSIG /\ is_typed_attr_graph DSIG Sd TG (G, D) t /\
    DISJOINT Sd (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA ==>
    is_alg (agsig_union (agsig_G TG) (dsig_lift DSIG))
      (falg DSIG TG G D (FST t))
Proof
  rpt gen_tac >> strip_tac >>
  `tgdisj DSIG TG` by simp[tgdisj_def] >>
  drule fagt_11_3_c1_aux_typ >> strip_tac >>
  simp[fagt_B_7_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      fs[falg_def, fagt_11_2_def, agsig_G_def, dsig_lift_def, fcar_def] >>
      fs[fagt_B_7_def])
  >- (rpt strip_tac >> simp[falg_def] >>
      IF_CASES_TAC >- (irule fagt_11_3_c1_aux_raw >> fs[falg_def] >> metis_tac[]) >>
      fs[falg_def] >> metis_tac[])
  >> rpt strip_tac >> fs[falg_def] >> rw[] >> metis_tac[]
QED
