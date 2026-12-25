Theory agraph9_6c1

Ancestors hlr7_18c1 agraph9_14 agraph10_4c3 agraph9_6c1b agraph9_6c1a agraph8_9c2 agraph8_5c3 agraph10_4c3a agraph9_15c1 agraph9_6u1 agraph9_6u1a agraph9_2 agraph8_8 agraph8_7 agraph8_6 agraph8_5c2 agraph8_1 catA_1 alist list pred_set

(* aux for 9.6-c1: the E-graph AG' of the claim, AG of Ex 8.5 with the edge pname_3 : par_3 -> p3 *)
Definition c96_AGx_def:
  c96_AGx = fagt_8_5_c3 with ENA := X_pname 3 INSERT fagt_8_5_c3.ENA
End

(* aux for 9.6-c1: the typing t_G of Ex 8.9 extended by pname_3 to pname *)
Definition c96_tGx_def:
  c96_tGx = ex89_tG with fENA := (\e. if e = X_pname 3 then T_pname else ex89_tG.fENA e)
End

(* aux for 9.6-c1: the graph nodes of Ex 8.5 as items of mm_el *)
Definition c96_tv_def:
  c96_tv v = case v of X_m => MM_it 1 | X_c => MM_it 4 | X_par i => MM_it (7 * i - 1)
End

(* aux for 9.6-c1: the graph edges of Ex 8.5 as items of mm_el *)
Definition c96_te_def:
  c96_te e = case e of X_mpar i => MM_it (7 * i) | X_parc i => MM_it (7 * i + 1)
End

(* aux for 9.6-c1: the node attribute edges of Ex 8.5 as items of mm_el *)
Definition c96_tna_def:
  c96_tna e = case e of X_mname => MM_it 2 | X_noOfPars => MM_it 23 | X_cname => MM_it 5
                      | X_pname i => MM_it (7 * i + 3) | X_kind i => MM_it (7 * i + 4)
End

(* aux for 9.6-c1: the edge attribute edges of Ex 8.5 as items of mm_el *)
Definition c96_tea_def:
  c96_tea e = case e of X_order i => MM_it (7 * i + 5)
End

(* aux for 9.6-c1: an E-graph of Ex 8.5's element types moved into mm_el along the tags, values under MM_val *)
Definition c96_tr_def:
  c96_tr (G : (ex85_eea, ex85_eg, ex85_ena, dsig_val, ex85_vg) egraph) =
    <| VG := IMAGE c96_tv G.VG ; EG := IMAGE c96_te G.EG ; VD := IMAGE MM_val G.VD ;
       ENA := IMAGE c96_tna G.ENA ; EEA := IMAGE c96_tea G.EEA ;
       sourceG := (\e. if e IN IMAGE c96_te G.EG
                       then c96_tv (G.sourceG (@x. x IN G.EG /\ c96_te x = e)) else ARB) ;
       targetG := (\e. if e IN IMAGE c96_te G.EG
                       then c96_tv (G.targetG (@x. x IN G.EG /\ c96_te x = e)) else ARB) ;
       sourceNA := (\e. if e IN IMAGE c96_tna G.ENA
                        then c96_tv (G.sourceNA (@x. x IN G.ENA /\ c96_tna x = e)) else ARB) ;
       targetNA := (\e. if e IN IMAGE c96_tna G.ENA
                        then MM_val (G.targetNA (@x. x IN G.ENA /\ c96_tna x = e)) else ARB) ;
       sourceEA := (\e. if e IN IMAGE c96_tea G.EEA
                        then c96_te (G.sourceEA (@x. x IN G.EEA /\ c96_tea x = e)) else ARB) ;
       targetEA := (\e. if e IN IMAGE c96_tea G.EEA
                        then MM_val (G.targetEA (@x. x IN G.EEA /\ c96_tea x = e)) else ARB) |>
End

(* aux for 9.6-c1: a typing of G moved along the tags; data nodes to their sort under MM_sort *)
Definition c96_trt_def:
  c96_trt (G : (ex85_eea, ex85_eg, ex85_ena, dsig_val, ex85_vg) egraph) t =
    (<| fVG := (\v. if v IN IMAGE c96_tv G.VG
                    then MM_vg (t.fVG (@x. x IN G.VG /\ c96_tv x = v)) else ARB) ;
        fVD := (\x. if x IN IMAGE MM_val G.VD then MM_sort (t.fVD (mm_unval x)) else ARB) ;
        fEG := (\e. if e IN IMAGE c96_te G.EG
                    then MM_eg (t.fEG (@x. x IN G.EG /\ c96_te x = e)) else ARB) ;
        fENA := (\e. if e IN IMAGE c96_tna G.ENA
                     then MM_ena (t.fENA (@x. x IN G.ENA /\ c96_tna x = e)) else ARB) ;
        fEEA := (\e. if e IN IMAGE c96_tea G.EEA
                     then MM_eea (t.fEEA (@x. x IN G.EEA /\ c96_tea x = e)) else ARB) |>,
     (\s x. if x IN mm_D.carrier s then s else ARB))
End

(* aux for 9.6-c1: AG' as an object over mm_D, typed by the extended t_G *)
Definition c96_AGp_def:
  c96_AGp = ((c96_tr c96_AGx, mm_D), c96_trt c96_AGx c96_tGx)
End

(* aux for 9.6-c1: the tags are injective *)
Theorem fagt_9_6_c1_aux_inj:
  (!x y. (c96_tv x = c96_tv y) <=> (x = y)) /\ (!x y. (c96_te x = c96_te y) <=> (x = y)) /\
  (!x y. (c96_tna x = c96_tna y) <=> (x = y)) /\ (!x y. (c96_tea x = c96_tea y) <=> (x = y))
Proof
  rpt conj_tac >> Cases >> Cases >> simp[c96_tv_def, c96_te_def, c96_tna_def, c96_tea_def] >>
  intLib.ARITH_TAC
QED

(* aux for 9.6-c1: the chosen preimage under an injective tag *)
Theorem fagt_9_6_c1_aux_sel:
  !f S x. (!a b. (f a = f b) <=> (a = b)) /\ x IN S ==> (@y. y IN S /\ f y = f x) = x
Proof
  rpt strip_tac >> irule SELECT_UNIQUE >> metis_tac[]
QED

val c96_sel = [fagt_9_6_c1_aux_inj,
  SIMP_RULE std_ss [fagt_9_6_c1_aux_inj] (Q.ISPEC `c96_tv` fagt_9_6_c1_aux_sel),
  SIMP_RULE std_ss [fagt_9_6_c1_aux_inj] (Q.ISPEC `c96_te` fagt_9_6_c1_aux_sel),
  SIMP_RULE std_ss [fagt_9_6_c1_aux_inj] (Q.ISPEC `c96_tna` fagt_9_6_c1_aux_sel),
  SIMP_RULE std_ss [fagt_9_6_c1_aux_inj] (Q.ISPEC `c96_tea` fagt_9_6_c1_aux_sel)];

val c96_g = [c96_AGx_def, fagt_8_5_c3_def, c96_tv_def, c96_te_def, c96_tna_def, c96_tea_def,
             c96_F5_def, mm_fn_def, c915_add_def, c915_nat_def];

(* aux for 9.6-c1: the items of AG' under the tags *)
Theorem fagt_9_6_c1_aux_img:
  IMAGE c96_tv c96_AGx.VG = {MM_it 1; MM_it 4; MM_it 6; MM_it 13; MM_it 20} /\
  IMAGE c96_te c96_AGx.EG = {MM_it 7; MM_it 8; MM_it 14; MM_it 15; MM_it 21; MM_it 22} /\
  IMAGE c96_tna c96_AGx.ENA =
    {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18; MM_it 23; MM_it 24; MM_it 25} /\
  IMAGE c96_tea c96_AGx.EEA = {MM_it 12; MM_it 19; MM_it 26}
Proof
  simp[c96_AGx_def, fagt_8_5_c3_def, c96_tv_def, c96_te_def, c96_tna_def, c96_tea_def,
       IMAGE_INSERT, IMAGE_EMPTY] >> rw[EXTENSION] >> eq_tac >> rw[] >> simp[]
QED

(* aux for 9.6-c1: the data nodes of AG' are those of every graph over mm_D *)
Theorem fagt_9_6_c1_aux_vd:
  IMAGE MM_val c96_AGx.VD = BIGUNION (IMAGE mm_D.carrier mm_SD)
Proof
  simp[mm_SD_def, dsig_SD_def, IMAGE_INSERT, IMAGE_EMPTY, BIGUNION_INSERT, BIGUNION_EMPTY,
       fagt_9_6_u1_aux_car, c96_AGx_def, fagt_8_5_c3_def] >>
  simp[Once EXTENSION, IN_UNION, IN_IMAGE] >> metis_tac[]
QED

(* aux for 9.6-c1: one map of AG' computed through the tags *)
fun c96_fn_tac img =
  simp[FUN_EQ_THM] >> gen_tac >> IF_CASES_TAC
  >- (gvs[] >> gvs c96_sel >> gvs[c96_AGx_def, fagt_8_5_c3_def] >> simp c96_g)
  >> qpat_x_assum `~_` (assume_tac o REWRITE_RULE [GSYM IN_IMAGE, img]) >>
  fs[] >> simp[mm_fn_def];

(* aux for 9.6-c1: the E-graph of AG' is that of AG_5 *)
Theorem fagt_9_6_c1_aux_gr:
  c96_tr c96_AGx =
    mm_gr mm_D c96_F5 {MM_it 1; MM_it 4; MM_it 6; MM_it 13; MM_it 20}
      {MM_it 7; MM_it 8; MM_it 14; MM_it 15; MM_it 21; MM_it 22}
      {MM_it 2; MM_it 5; MM_it 10; MM_it 11; MM_it 17; MM_it 18; MM_it 23; MM_it 24; MM_it 25}
      {MM_it 12; MM_it 19; MM_it 26}
Proof
  PURE_REWRITE_TAC[c96_F5_def] >>
  simp[c96_tr_def, mm_gr_def, egraph_component_equality, fagt_9_6_c1_aux_img] >>
  rpt conj_tac
  >- simp[fagt_9_6_c1_aux_vd]
  >> c96_fn_tac fagt_9_6_c1_aux_img
QED

(* aux for 9.6-c1: AG' is AG_5 *)
Theorem fagt_9_6_c1_aux_AGp:
  c96_AGp = c96_AG5
Proof
  simp[c96_AGp_def, c96_AG5_def, c1043_ob_def, GSYM fagt_9_6_c1_aux_gr] >>
  simp[c96_trt_def, mm_ty_def, egmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac >> gen_tac
  >- (simp[c96_tr_def] >> rw[] >> gvs c96_sel >> gvs[c96_AGx_def, fagt_8_5_c3_def] >>
      simp[c96_tGx_def, ex89_tG_def, fagt_8_5_c3_def, c96_ty_def, mm_fn_def, c96_tv_def])
  >- (simp[c96_tr_def] >> rw[] >>
      `?s. s IN dsig_SD /\ x' IN fagt_8_5_c2.carrier s` by
        (gvs[c96_AGx_def, fagt_8_5_c3_def, dsig_SD_def] >> metis_tac[]) >>
      `MM_sort s IN mm_SD /\ MM_val x' IN mm_D.carrier (MM_sort s)` by
        simp[mm_SD_def, fagt_9_6_u1_aux_car] >>
      `ex89_tG.fVD x' = s` by metis_tac[fagt_8_9_c2_aux_vd] >>
      `(@s'. s' IN mm_SD /\ MM_val x' IN mm_D.carrier s') = MM_sort s` by
        (irule fagt_9_6_u1_aux_sel >> simp[fagt_9_6_u1_aux_disj]) >>
      simp[mm_unval_def, c96_tGx_def])
  >> simp[c96_tr_def] >> rw[] >> gvs c96_sel >> gvs[c96_AGx_def, fagt_8_5_c3_def] >>
  simp[c96_tGx_def, ex89_tG_def, fagt_8_5_c3_def, c96_ty_def, mm_fn_def,
       c96_te_def, c96_tna_def, c96_tea_def]
QED

(* aux for 9.6-c1: AG_5 is an object of AGraphs_ATG *)
Theorem fagt_9_6_c1_aux_obj5:
  c96_AG5 IN (AGraphs_ATG mm_sig mm_SD I mm_TG).obj
Proof
  REWRITE_TAC[c96_AG5_def, c1043_ob_def] >> irule fagt_9_6_u1_aux_obj >>
  PURE_REWRITE_TAC[c96_F5_def] >>
  simp[fagt_9_6_u1_aux_alg, fagt_9_6_u1_aux_disj, mm_ok_def, mm_fn_def, mm_TG_def,
       ex89_TG_def, c96_ty_def, fagt_9_6_u1_aux_car, fagt_8_5_c2_def, dsig_carrier_def,
       c915_add_def, c915_nat_def, DISJ_IMP_THM, FORALL_AND_THM]
QED

(* Claim 9.6-c1 p185 l(last 4) | deps: Ex 8.5, Ex 8.9, Def 9.1, Def 9.2, Def 9.4, Fact 8.12, Claim 8.5-c1 | proof: book *)
Theorem fagt_9_6_c1:
  ?m1 D1 k1 f1 AG1 n1 g1 m2 D2 k2 f2 AG2 n2 g2 m3 D3 k3 f3 AG3 n3 g3
   m4 D4 k4 f4 AG4 n4 g4 m5 D5 k5 f5 AG5 n5 g5 i.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addMethod_L,mm_addMethod_tL) (mm_addMethod_K,mm_addMethod_tK)
      (mm_addMethod_R,mm_addMethod_tR) mm_addMethod_k mm_addMethod_k
      mm_S m1 D1 k1 f1 AG1 n1 g1 /\
    SND m1 (MM_sort DS_string) mm_vm = MM_val (V_string [26; 29; 29]) /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
      (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
      AG1 m2 D2 k2 f2 AG2 n2 g2 /\
    SND m2 (MM_sort DS_string) mm_vptype = MM_val (V_string [13; 26; 45]) /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
      (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      AG2 m3 D3 k3 f3 AG3 n3 g3 /\
    SND m3 (MM_sort DS_string) mm_vp = MM_val (V_string [41; 53]) /\
    SND m3 (MM_sort DS_pDK) mm_vk = MM_val (V_pdk PK_in) /\
    SND m3 (MM_sort DS_nat) mm_vn = MM_val (V_nat 0) /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
      (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      AG3 m4 D4 k4 f4 AG4 n4 g4 /\
    SND m4 (MM_sort DS_string) mm_vp = MM_val (V_string [41; 54]) /\
    SND m4 (MM_sort DS_pDK) mm_vk = MM_val (V_pdk PK_in) /\
    SND m4 (MM_sort DS_nat) mm_vn = MM_val (V_nat 1) /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
      (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      AG4 m5 D5 k5 f5 AG5 n5 g5 /\
    SND m5 (MM_sort DS_string) mm_vp = MM_val (V_string [41; 55]) /\
    SND m5 (MM_sort DS_pDK) mm_vk = MM_val (V_pdk PK_return) /\
    SND m5 (MM_sort DS_nat) mm_vn = MM_val (V_nat 2) /\
    iso (AGraphs_ATG mm_sig mm_SD I mm_TG) AG5 c96_AGp i
Proof
  assume_tac fagt_9_6_c1_aux_s1 >> assume_tac fagt_9_6_c1_aux_s2 >>
  assume_tac fagt_9_6_c1_aux_s3 >> assume_tac fagt_9_6_c1_aux_s4 >>
  assume_tac fagt_9_6_c1_aux_s5 >>
  rpt (first_x_assum (irule_at Any)) >>
  `is_category (AGraphs_ATG mm_sig mm_SD I mm_TG)` by
    (irule (cj 1 fagt_9_14_aux_adh) >> simp[fagt_9_6_u1_aux_norm]) >>
  simp[fagt_9_6_c1_aux_AGp] >>
  irule_at Any fagt_7_18_c1_aux_iso_id >> simp[fagt_9_6_c1_aux_obj5] >>
  simp[c1043_mor_def, fagt_9_6_u1_aux_terms, fagt_9_15_c1_aux_dvval, fagt_9_6_c1_aux_dvval,
       c915_add_def, c915_nat_def]
QED
