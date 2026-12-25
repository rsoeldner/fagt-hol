Theory agraph12_13c1

Ancestors agraph12_10c1 agraph8_12 agraph8_11c3 agraph8_11c4 graph2_3 algB_11c1 algB_8 agraph8_4 agraph8_1 agraph9_6u1 agraph9_6u1a agraph4_11c9 agraph4_11c8 agraph9_1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 hlr4_27 catA_1 graph2_2 pred_set

(* aux for 12.13-c1: K and L of addParameter as objects of AGraphs_ATG *)
Definition c1213_K_def:
  c1213_K = ((mm_addParameter_K, mm_T), mm_addParameter_tK)
End

(* aux for 12.13-c1 *)
Definition c1213_L_def:
  c1213_L = ((mm_addParameter_L, mm_T), mm_addParameter_tL)
End

(* aux for 12.13-c1: r : K -> R and l : K -> L of addParameter as morphisms of AGraphs_ATG *)
Definition c1213_r_def:
  c1213_r = (c1213_K, (mm_addParameter_k, c1210_R))
End

(* aux for 12.13-c1 *)
Definition c1213_l_def:
  c1213_l = (c1213_K, (mm_addParameter_k, c1213_L))
End

(* aux for 12.13-c1: K, L, R are objects and l, r are morphisms *)
Theorem fagt_12_13_c1_aux_homs:
  c1213_K IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1213_L IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1210_R IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj /\
  c1213_r IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1213_K c1210_R /\
  c1213_l IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1213_K c1213_L
Proof
  assume_tac fagt_9_6_u1_aux_addParameter >>
  fs[fagt_9_1_def, fagt_8_10_typed_def, fagt_8_7_mor_def] >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  simp[c1213_K_def, c1213_L_def, c1210_R_def, c1213_r_def, c1213_l_def,
       fagt_4_11_c8_aux_hom, fagt_8_7_mor_def] >>
  fs[fagt_8_7_def, fagt_8_8_def, fagt_A_5_def]
QED

(* aux for 12.13-c1: a pushout of sets along an inclusion A in B and the identity of A, with B bijective onto D *)
Theorem fagt_12_13_c1_aux_spo:
  !A B D (k : 'a -> 'a) h.
    A SUBSET B /\ BIJ k B D /\ (!x. x NOTIN B ==> k x = ARB) /\
    (!x. x IN A ==> h x = k x) /\ (!x. x NOTIN A ==> h x = ARB) ==>
    spo A B A (\x. if x IN A then x else ARB) (\x. if x IN A then x else ARB) D h k
Proof
  rpt strip_tac >> irule fagt_2_25_c2_aux_spo >>
  fs[SUBSET_DEF, BIJ_DEF, INJ_DEF, SURJ_DEF] >> rw[] >> metis_tac[]
QED

(* aux for 12.13-c1: what s : R -> S in AGraphs_ATG gives *)
Theorem fagt_12_13_c1_aux_sfacts:
  !S0 A tS m.
    (c1210_R, (m, ((S0,A),tS))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R ((S0,A),tS) ==>
    m IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (S0,A) /\
    (S0,A) IN (AGraphs mm_sig mm_SD).obj /\
    is_attr_graph mm_sig mm_SD S0 A /\ is_egmor mm_addParameter_R S0 (FST m) /\
    is_hom mm_sig mm_T A (SND m) /\
    (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST m).fVD x = SND m s x) /\
    tS IN (AGraphs mm_sig mm_SD).hom (S0,A) (mm_TG, final_alg_on I mm_sig) /\
    (AGraphs mm_sig mm_SD).comp (mm_addParameter_R,mm_T) (S0,A) (mm_TG, final_alg_on I mm_sig)
      tS m = mm_addParameter_tR
Proof
  rpt gen_tac >> `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  simp[c1210_R_def, fagt_4_11_c8_aux_hom, fagt_8_7_mor_def, fagt_8_7_def] >>
  strip_tac >> fs[fagt_8_6_def, fagt_8_4_mor_def]
QED

(* aux for 12.13-c1: the graph part of Z, that of K with the data nodes of S *)
Definition c1213_ZG_def:
  c1213_ZG (S0 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) = mm_addParameter_K with VD := S0.VD
End

(* aux for 12.13-c1: z : K -> Z, identity on graph items, s on data *)
Definition c1213_z_def:
  c1213_z (m : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
               (mm_el -> mm_el -> mm_el)) =
    (egmor_id mm_addParameter_K with fVD := (FST m).fVD, SND m)
End

(* aux for 12.13-c1: Z -> S, s on graph items, identity on data *)
Definition c1213_zs_def:
  c1213_zs (S0 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) (A : (mm_el,dsig_op,mm_el) alg)
           (m : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
                (mm_el -> mm_el -> mm_el)) =
    (<| fVG := (\v. if v IN mm_addParameter_K.VG then (FST m).fVG v else ARB) ;
        fVD := (\v. if v IN S0.VD then v else ARB) ;
        fEG := (\e. if e IN mm_addParameter_K.EG then (FST m).fEG e else ARB) ;
        fENA := (\e. if e IN mm_addParameter_K.ENA then (FST m).fENA e else ARB) ;
        fEEA := (\e. if e IN mm_addParameter_K.EEA then (FST m).fEEA e else ARB) |>,
     (\s x. if x IN A.carrier s then x else ARB))
End

(* aux for 12.13-c1: the graph part of Y, that of L with the data nodes of S *)
Definition c1213_YG_def:
  c1213_YG (S0 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph)
           (m : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
                (mm_el -> mm_el -> mm_el)) =
    mm_addParameter_L with
      <| VD := S0.VD ; targetNA := (\e. (FST m).fVD (mm_addParameter_L.targetNA e)) |>
End

(* aux for 12.13-c1: Z -> Y, the identity *)
Definition c1213_y1_def:
  c1213_y1 (S0 : (mm_el,mm_el,mm_el,mm_el,mm_el) egraph) (A : (mm_el,dsig_op,mm_el) alg) =
    (egmor_id (c1213_ZG S0), (\s x. if x IN A.carrier s then x else ARB))
End

(* aux for 12.13-c1: L -> Y, identity on graph items, s on data *)
Definition c1213_y2_def:
  c1213_y2 (m : (mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
                (mm_el -> mm_el -> mm_el)) =
    (egmor_id mm_addParameter_L with fVD := (FST m).fVD, SND m)
End

(* aux for 12.13-c1: the items of K, L, R *)
Theorem fagt_12_13_c1_aux_items:
  mm_addParameter_K.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_K.EG = {} /\
  mm_addParameter_K.ENA = {} /\ mm_addParameter_K.EEA = {} /\
  mm_addParameter_L.VG = {MM_it 1; MM_it 2} /\ mm_addParameter_L.EG = {} /\
  mm_addParameter_L.ENA = {MM_it 4} /\ mm_addParameter_L.EEA = {} /\
  mm_addParameter_L.sourceNA (MM_it 4) = MM_it 1 /\
  mm_addParameter_K.VD = mm_addParameter_R.VD /\ mm_addParameter_L.VD = mm_addParameter_R.VD /\
  mm_addParameter_K.VG SUBSET mm_addParameter_R.VG
Proof
  simp[mm_addParameter_K_def, mm_addParameter_L_def, mm_addParameter_R_def, mm_gr_def,
       mm_addParameter_F_def, mm_fn_def, SUBSET_DEF] >> rw[] >> simp[]
QED

(* aux for 12.13-c1: the first square is the componentwise pushout of Fact 8.12 *)
Theorem fagt_12_13_c1_aux_apo1:
  !S0 A m.
    m IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (S0,A) /\
    (S0,A) IN (AGraphs mm_sig mm_SD).obj /\
    is_attr_graph mm_sig mm_SD S0 A /\ is_egmor mm_addParameter_R S0 (FST m) /\
    is_hom mm_sig mm_T A (SND m) /\
    BIJ (FST m).fVG mm_addParameter_R.VG S0.VG /\ BIJ (FST m).fEG mm_addParameter_R.EG S0.EG /\
    BIJ (FST m).fENA mm_addParameter_R.ENA S0.ENA /\
    BIJ (FST m).fEEA mm_addParameter_R.EEA S0.EEA ==>
    apo (mm_addParameter_K, mm_T) (mm_addParameter_R, mm_T) (c1213_ZG S0, A)
        mm_addParameter_k (c1213_z m) (S0, A) (c1213_zs S0 A m) m
Proof
  rpt gen_tac >> strip_tac >>
  assume_tac fagt_12_13_c1_aux_items >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >>
  `!s x. x NOTIN mm_T.carrier s ==> SND m s x = ARB` by fs[] >>
  `!v. set_inv mm_addParameter_K.VD mm_addParameter_R.VD
         (\v. if v IN mm_addParameter_K.VD then v else ARB) v =
       if v IN mm_addParameter_R.VD then v else ARB` by
    (rw[set_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  `!s y. alg_inv mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB) s y =
         if y IN mm_T.carrier s then y else ARB` by
    (rw[alg_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  simp[apo_def, mm_addParameter_k_def, mm_inc_def, egmor_id_def, c1213_z_def,
       c1213_ZG_def, c1213_zs_def] >>
  rpt conj_tac >>
  TRY (qspecl_then [`{MM_it 1; MM_it 2}`, `mm_addParameter_R.VG`, `S0.VG`, `(FST m).fVG`,
         `\v. if v IN {MM_it 1; MM_it 2} then (FST m).fVG v else ARB`]
         mp_tac fagt_12_13_c1_aux_spo >>
       impl_tac >- (simp[] >> simp[fagt_12_10_c1_aux_R]) >> simp[] >> NO_TAC) >>
  TRY (qspecl_then [`{}`, `mm_addParameter_R.EG`, `S0.EG`, `(FST m).fEG`, `\v. ARB`]
         mp_tac fagt_12_13_c1_aux_spo >> simp[] >> NO_TAC) >>
  TRY (qspecl_then [`{}`, `mm_addParameter_R.ENA`, `S0.ENA`, `(FST m).fENA`, `\v. ARB`]
         mp_tac fagt_12_13_c1_aux_spo >> simp[] >> NO_TAC) >>
  TRY (qspecl_then [`{}`, `mm_addParameter_R.EEA`, `S0.EEA`, `(FST m).fEEA`, `\v. ARB`]
         mp_tac fagt_12_13_c1_aux_spo >> simp[] >> NO_TAC) >>
  TRY (simp[FUN_EQ_THM] >> rw[] >> metis_tac[] >> NO_TAC) >>
  rpt strip_tac >> gvs[]
QED

(* aux for 12.13-c1: K is an attributed graph; l, r are M-morphisms with their typings *)
Theorem fagt_12_13_c1_aux_prod:
  is_attr_graph mm_sig mm_SD mm_addParameter_K mm_T /\
  is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
    (mm_addParameter_L,mm_T) mm_addParameter_tL mm_addParameter_k /\
  is_M_typed_mor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
    (mm_addParameter_R,mm_T) mm_addParameter_tR mm_addParameter_k /\
  is_attr_type_graph mm_sig mm_SD I mm_TG /\
  (mm_TG, final_alg_on I mm_sig) IN (AGraphs mm_sig mm_SD).obj
Proof
  assume_tac fagt_9_6_u1_aux_addParameter >> fs[fagt_9_1_def] >>
  `is_attr_type_graph mm_sig mm_SD I mm_TG` by simp[fagt_9_6_u1_aux_atg] >>
  fs[fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def] >>
  fs[fagt_8_6_def, fagt_8_7_atg_def]
QED

(* aux for 12.13-c1: Z is an attributed graph and z : K -> Z a morphism *)
Theorem fagt_12_13_c1_aux_zhom:
  !S0 A m.
    m IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_R,mm_T) (S0,A) /\
    (S0,A) IN (AGraphs mm_sig mm_SD).obj /\
    is_attr_graph mm_sig mm_SD S0 A /\ is_egmor mm_addParameter_R S0 (FST m) /\
    is_hom mm_sig mm_T A (SND m) /\
    (!s x. s IN mm_SD /\ x IN mm_T.carrier s ==> (FST m).fVD x = SND m s x) ==>
    (c1213_ZG S0, A) IN (AGraphs mm_sig mm_SD).obj /\
    c1213_z m IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T) (c1213_ZG S0, A)
Proof
  rpt gen_tac >> strip_tac >>
  assume_tac fagt_12_13_c1_aux_prod >> assume_tac fagt_12_13_c1_aux_items >>
  fs[fagt_8_4_def, fagt_8_1_def, fagt_8_6_def, fagt_8_4_mor_def, fagt_8_1_egmor_def,
     c1213_ZG_def, c1213_z_def, egmor_id_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

(* aux for 12.13-c1: the second square is the componentwise pushout of Fact 8.12 *)
Theorem fagt_12_13_c1_aux_apo2:
  !S0 A m.
    is_attr_graph mm_sig mm_SD S0 A /\ is_egmor mm_addParameter_R S0 (FST m) /\
    is_hom mm_sig mm_T A (SND m) ==>
    apo (mm_addParameter_K, mm_T) (mm_addParameter_L, mm_T) (c1213_ZG S0, A)
        mm_addParameter_k (c1213_z m) (c1213_YG S0 m, A) (c1213_y1 S0 A) (c1213_y2 m)
Proof
  rpt gen_tac >> strip_tac >>
  assume_tac fagt_12_13_c1_aux_items >>
  fs[fagt_8_1_egmor_def, fagt_B_8_def] >>
  `!(X : mm_el set) v. set_inv X X (\v. if v IN X then v else ARB) v =
                       if v IN X then v else ARB` by
    (rw[set_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  `!s y. alg_inv mm_T mm_T (\s x. if x IN mm_T.carrier s then x else ARB) s y =
         if y IN mm_T.carrier s then y else ARB` by
    (rw[alg_inv_def] >> SELECT_ELIM_TAC >> rw[] >> metis_tac[]) >>
  simp[apo_def, mm_addParameter_k_def, mm_inc_def, egmor_id_def, c1213_z_def,
       c1213_ZG_def, c1213_YG_def, c1213_y1_def, c1213_y2_def] >>
  rpt conj_tac >>
  TRY (qspecl_then [`{MM_it 1; MM_it 2}`, `{MM_it 1; MM_it 2}`, `{MM_it 1; MM_it 2}`,
         `\v. if v IN {MM_it 1; MM_it 2} then v else ARB`,
         `\v. if v IN {MM_it 1; MM_it 2} then v else ARB`]
         mp_tac fagt_12_13_c1_aux_spo >>
       impl_tac >- (simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> rw[] >> metis_tac[]) >>
       simp[] >> NO_TAC) >>
  TRY (qspecl_then [`{}`, `{}`, `{}`, `\v. ARB`, `\v. ARB`]
         mp_tac fagt_12_13_c1_aux_spo >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> NO_TAC) >>
  TRY (qspecl_then [`{}`, `{MM_it 4}`, `{MM_it 4}`,
         `\v. if v = MM_it 4 then v else ARB`, `\v. ARB`]
         mp_tac fagt_12_13_c1_aux_spo >> simp[BIJ_DEF, INJ_DEF, SURJ_DEF] >> NO_TAC) >>
  TRY (simp[spo_def] >> rpt Cases >> simp[po_ok_def] >> NO_TAC) >>
  TRY (simp[FUN_EQ_THM] >> rw[] >> metis_tac[] >> NO_TAC) >>
  rpt strip_tac >> gvs[]
QED

(* aux for 12.13-c1: the typing of Z, through Z -> S *)
Definition c1213_tZ_def:
  c1213_tZ S0 A tS m =
    (AGraphs mm_sig mm_SD).comp (c1213_ZG S0, A) (S0, A) (mm_TG, final_alg_on I mm_sig)
      tS (c1213_zs S0 A m)
End

(* aux for 12.13-c1: the first square is a pushout in AGraphs_ATG *)
Theorem fagt_12_13_c1_aux_po1:
  !S0 A tS m.
    (c1210_R, (m, ((S0,A),tS))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R ((S0,A),tS) /\
    BIJ (FST m).fVG mm_addParameter_R.VG S0.VG /\ BIJ (FST m).fEG mm_addParameter_R.EG S0.EG /\
    BIJ (FST m).fENA mm_addParameter_R.ENA S0.ENA /\
    BIJ (FST m).fEEA mm_addParameter_R.EEA S0.EEA ==>
    is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
      (c1213_ZG S0, A) (c1213_tZ S0 A tS m) (c1213_z m) /\
    is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (c1213_K, c1210_R, ((c1213_ZG S0, A), c1213_tZ S0 A tS m), ((S0,A),tS))
      (c1213_r, (c1213_K, (c1213_z m, ((c1213_ZG S0, A), c1213_tZ S0 A tS m))))
      ((((c1213_ZG S0, A), c1213_tZ S0 A tS m), (c1213_zs S0 A m, ((S0,A),tS))),
       (c1210_R, (m, ((S0,A),tS))))
Proof
  rpt gen_tac >> strip_tac >>
  drule fagt_12_13_c1_aux_sfacts >> strip_tac >>
  assume_tac fagt_12_13_c1_aux_prod >>
  `apo (mm_addParameter_K, mm_T) (mm_addParameter_R, mm_T) (c1213_ZG S0, A)
       mm_addParameter_k (c1213_z m) (S0, A) (c1213_zs S0 A m) m` by
    (irule fagt_12_13_c1_aux_apo1 >> simp[]) >>
  `(c1213_ZG S0, A) IN (AGraphs mm_sig mm_SD).obj /\
   c1213_z m IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T) (c1213_ZG S0, A)` by
    (irule fagt_12_13_c1_aux_zhom >> simp[]) >>
  `is_M_attr_mor mm_sig mm_SD (mm_addParameter_K,mm_T) (mm_addParameter_R,mm_T)
     mm_addParameter_k /\
   is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
     (mm_addParameter_R,mm_T) mm_addParameter_tR mm_addParameter_k` by
    fs[fagt_8_10_typed_def] >>
  `c1213_zs S0 A m IN (AGraphs mm_sig mm_SD).hom (c1213_ZG S0, A) (S0,A)` by
    metis_tac[fagt_8_12_aux_fhom] >>
  `(AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (c1213_ZG S0, A) (S0,A)
     (c1213_zs S0 A m) (c1213_z m) =
   (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_addParameter_R,mm_T) (S0,A)
     m mm_addParameter_k` by metis_tac[fagt_8_12_aux_comm] >>
  `(mm_addParameter_K,mm_T) IN (AGraphs mm_sig mm_SD).obj /\
   (mm_addParameter_R,mm_T) IN (AGraphs mm_sig mm_SD).obj /\
   mm_addParameter_k IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T)
     (mm_addParameter_R,mm_T) /\
   mm_addParameter_tK IN (AGraphs mm_sig mm_SD).hom (mm_addParameter_K,mm_T)
     (mm_TG, final_alg_on I mm_sig) /\
   (AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (mm_addParameter_R,mm_T)
     (mm_TG, final_alg_on I mm_sig) mm_addParameter_tR mm_addParameter_k = mm_addParameter_tK`
    by fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  `is_category (AGraphs mm_sig mm_SD :
      ((mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el,mm_el) egmor #
       (mm_el -> mm_el -> mm_el), (mm_el,mm_el,mm_el,mm_el,mm_el) egraph #
       (mm_el,dsig_op,mm_el) alg) cat)` by simp[fagt_8_12_aux_cat] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  `c1213_tZ S0 A tS m IN (AGraphs mm_sig mm_SD).hom (c1213_ZG S0, A)
     (mm_TG, final_alg_on I mm_sig)` by (simp[c1213_tZ_def] >> metis_tac[]) >>
  `(AGraphs mm_sig mm_SD).comp (mm_addParameter_K,mm_T) (c1213_ZG S0, A)
     (mm_TG, final_alg_on I mm_sig) (c1213_tZ S0 A tS m) (c1213_z m) = mm_addParameter_tK` by
    (simp[c1213_tZ_def] >> metis_tac[]) >>
  `is_typed_attr_gmor mm_sig mm_SD I mm_TG (mm_addParameter_K,mm_T) mm_addParameter_tK
     (c1213_ZG S0, A) (c1213_tZ S0 A tS m) (c1213_z m)` by
    fs[fagt_8_7_mor_def, fagt_8_7_def] >>
  simp[] >>
  qspecl_then [`mm_sig`, `mm_SD`, `I`, `mm_TG`, `(mm_addParameter_K,mm_T)`, `mm_addParameter_tK`,
     `(mm_addParameter_R,mm_T)`, `mm_addParameter_tR`, `(c1213_ZG S0, A)`,
     `c1213_tZ S0 A tS m`, `mm_addParameter_k`, `c1213_z m`, `(S0,A)`, `c1213_zs S0 A m`, `m`]
    mp_tac fagt_8_12_aux_typed >>
  impl_tac >- simp[] >> strip_tac >>
  first_x_assum (qspec_then `tS` mp_tac) >>
  impl_tac >- simp[c1213_tZ_def] >>
  simp[c1213_K_def, c1210_R_def, c1213_r_def]
QED

(* aux for 12.13-c1: the second square is a pushout in AGraphs_ATG *)
Theorem fagt_12_13_c1_aux_po2:
  !S0 A tS m.
    (c1210_R, (m, ((S0,A),tS))) IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R ((S0,A),tS) /\
    BIJ (FST m).fVG mm_addParameter_R.VG S0.VG /\ BIJ (FST m).fEG mm_addParameter_R.EG S0.EG /\
    BIJ (FST m).fENA mm_addParameter_R.ENA S0.ENA /\
    BIJ (FST m).fEEA mm_addParameter_R.EEA S0.EEA ==>
    ?tY. is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG)
      (c1213_K, c1213_L, ((c1213_ZG S0, A), c1213_tZ S0 A tS m), ((c1213_YG S0 m, A), tY))
      (c1213_l, (c1213_K, (c1213_z m, ((c1213_ZG S0, A), c1213_tZ S0 A tS m))))
      ((((c1213_ZG S0, A), c1213_tZ S0 A tS m), (c1213_y1 S0 A, ((c1213_YG S0 m, A), tY))),
       (c1213_L, (c1213_y2 m, ((c1213_YG S0 m, A), tY))))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_12_13_c1_aux_po1 >> strip_tac >>
  drule fagt_12_13_c1_aux_sfacts >> strip_tac >>
  assume_tac fagt_12_13_c1_aux_prod >>
  `apo (mm_addParameter_K, mm_T) (mm_addParameter_L, mm_T) (c1213_ZG S0, A)
       mm_addParameter_k (c1213_z m) (c1213_YG S0 m, A) (c1213_y1 S0 A) (c1213_y2 m)` by
    (irule fagt_12_13_c1_aux_apo2 >> simp[]) >>
  qspecl_then [`mm_sig`, `mm_SD`, `I`, `mm_TG`, `(mm_addParameter_K,mm_T)`, `mm_addParameter_tK`,
     `(mm_addParameter_L,mm_T)`, `mm_addParameter_tL`, `(c1213_ZG S0, A)`,
     `c1213_tZ S0 A tS m`, `mm_addParameter_k`, `c1213_z m`, `(c1213_YG S0 m, A)`,
     `c1213_y1 S0 A`, `c1213_y2 m`] mp_tac fagt_8_12_aux_typed >>
  impl_tac >- simp[] >> strip_tac >>
  fs[EXISTS_UNIQUE_THM] >> qexists_tac `t3` >>
  simp[c1213_K_def, c1213_L_def, c1213_l_def]
QED

(* Claim 12.13-c1 p247 l32 | deps: Def 12.11, Ex 12.10, Ex 9.6, Thm 4.26 | proof: own *)
Theorem fagt_12_13_c1:
  !G s.
    s IN (AGraphs_ATG mm_sig mm_SD I mm_TG).hom c1210_R G /\
    BIJ (FST (FST (SND s))).fVG mm_addParameter_R.VG (FST (FST G)).VG /\
    BIJ (FST (FST (SND s))).fEG mm_addParameter_R.EG (FST (FST G)).EG /\
    BIJ (FST (FST (SND s))).fENA mm_addParameter_R.ENA (FST (FST G)).ENA /\
    BIJ (FST (FST (SND s))).fEEA mm_addParameter_R.EEA (FST (FST G)).EEA ==>
    ?Z z zs.
      is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1213_K, c1210_R, Z, G)
        (c1213_r, z) (zs, s) /\
      (FST (FST Z)).VG = mm_addParameter_K.VG /\ (FST (FST Z)).EG = mm_addParameter_K.EG /\
      (FST (FST Z)).ENA = mm_addParameter_K.ENA /\ (FST (FST Z)).EEA = mm_addParameter_K.EEA /\
      (FST (FST Z)).VD = (FST (FST G)).VD /\ SND (FST Z) = SND (FST G) /\
      ?Y y1 y2.
        is_pushout (AGraphs_ATG mm_sig mm_SD I mm_TG) (c1213_K, c1213_L, Z, Y)
          (c1213_l, z) (y1, y2) /\
        (FST (FST Y)).VG = mm_addParameter_L.VG /\ (FST (FST Y)).EG = mm_addParameter_L.EG /\
        (FST (FST Y)).ENA = mm_addParameter_L.ENA /\
        (FST (FST Y)).EEA = mm_addParameter_L.EEA /\
        (FST (FST Y)).VD = (FST (FST G)).VD /\ SND (FST Y) = SND (FST G)
Proof
  rpt gen_tac >> PairCases_on `G` >> strip_tac >>
  `INJ I mm_sig.sorts UNIV` by simp[INJ_DEF] >>
  `?m. s = (c1210_R, (m, ((G0,G1),(G2,G3))))` by
    (qpat_x_assum `s IN _` mp_tac >> simp[c1210_R_def, fagt_4_11_c8_aux_hom] >> metis_tac[]) >>
  gvs[] >>
  drule_all fagt_12_13_c1_aux_po1 >> strip_tac >>
  drule_all fagt_12_13_c1_aux_po2 >> strip_tac >>
  qexistsl_tac [`((c1213_ZG G0, G1), c1213_tZ G0 G1 (G2,G3) m)`,
    `(c1213_K, (c1213_z m, ((c1213_ZG G0, G1), c1213_tZ G0 G1 (G2,G3) m)))`,
    `(((c1213_ZG G0, G1), c1213_tZ G0 G1 (G2,G3) m), (c1213_zs G0 G1 m, ((G0,G1),(G2,G3))))`] >>
  simp[c1213_ZG_def] >>
  qexistsl_tac [`((c1213_YG G0 m, G1), tY)`,
    `(((c1213_ZG G0, G1), c1213_tZ G0 G1 (G2,G3) m), (c1213_y1 G0 G1, ((c1213_YG G0 m, G1), tY)))`,
    `(c1213_L, (c1213_y2 m, ((c1213_YG G0 m, G1), tY)))`] >>
  fs[c1213_ZG_def, c1213_YG_def]
QED
