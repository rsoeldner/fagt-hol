Theory agraph12_12

Ancestors agraph12_11 agraph12_7u2 agraph12_4 agraph12_1u1 hlr7_17 hlr7_17c5 hlr7_16 agraph9_11 agraph9_4 agraph9_2 agraph9_1 agraph8_16 agraph8_10 agraph8_8 agraph8_7 agraph4_11c8 agraph11_5 hlr6_29u1 hlr5_2 hlr5_1 hlr4_13 catA_1b catA_1 pred_set

(* aux for 12.12: a production of a typed attributed GTS is a production of (AGraphs_ATG, M) *)
Theorem fagt_12_12_aux_prod:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Ad GL tL GK tK GR tR l r.
    is_attr_type_graph SIG Sd zc TG /\
    is_typed_attr_production SIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r ==>
    is_production (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      ((GL,Ad),tL) ((GK,Ad),tK) ((GR,Ad),tR)
      (((GK,Ad),tK),(l,((GL,Ad),tL))) (((GK,Ad),tK),(r,((GR,Ad),tR)))
Proof
  rpt strip_tac >>
  `INJ zc SIG.sorts UNIV` by fs[fagt_8_7_atg_def] >>
  fs[fagt_9_1_def] >>
  `is_typed_attr_gmor SIG Sd zc TG (GK,Ad) tK (GL,Ad) tL l /\
   is_typed_attr_gmor SIG Sd zc TG (GK,Ad) tK (GR,Ad) tR r` by fs[fagt_8_10_typed_def] >>
  `(((GK,Ad),tK),(l,((GL,Ad),tL))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) ((GL,Ad),tL) /\
   (((GK,Ad),tK),(r,((GR,Ad),tR))) IN
     (AGraphs_ATG SIG Sd zc TG).hom ((GK,Ad),tK) ((GR,Ad),tR)` by
    asm_simp_tac std_ss [fagt_4_11_c8_aux_hom] >>
  `((GK,Ad),tK) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GL,Ad),tL) IN (AGraphs_ATG SIG Sd zc TG).obj /\
   ((GR,Ad),tR) IN (AGraphs_ATG SIG Sd zc TG).obj` by
    (ntac 2 (qpat_x_assum `_ IN (AGraphs_ATG SIG Sd zc TG).hom _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_8_8_def, fagt_A_5_def])) >>
     simp[fagt_8_8_def, fagt_A_5_def] >> gvs[]) >>
  asm_rewrite_tac[fagt_5_1_def, fagt_8_16_aux_10, fagt_4_11_c8_aux_memM]
QED

(* Thm 12.12 p247 l15 | deps: Assum 12.7-u2, Assum 6.29-u1, Thm 11.11, Lem 11.16, Def 9.1, Def 9.2, Def 12.4, Def 12.11, Thm 7.17 | proof: book *)
Theorem fagt_12_12:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Mp P
    Ad GL tL GK tK GR tR l r acc.
    agraph_sec122_assum DSIG Sd zc TG Mp P (Ad,(GL,tL),(GK,tK),(GR,tR),l,r) /\
    acon_over (AGraphs_ATG DSIG Sd zc TG) ((GR,Ad),tR) acc ==>
    acon_over (AGraphs_ATG DSIG Sd zc TG) ((GL,Ad),tL)
      (agraph_lp_acon DSIG Sd zc TG Mp
         (((GL,Ad),tL),((GK,Ad),tK),((GR,Ad),tR),
          (((GK,Ad),tK),(l,((GL,Ad),tL))),(((GK,Ad),tK),(r,((GR,Ad),tR)))) acc) /\
    !G m D k f H n g.
      attr_dpo_step DSIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
      (agraph_acon_sat DSIG Sd zc TG Mp ((GL,Ad),tL) G (((GL,Ad),tL),(m,G))
         (agraph_lp_acon DSIG Sd zc TG Mp
            (((GL,Ad),tL),((GK,Ad),tK),((GR,Ad),tR),
             (((GK,Ad),tK),(l,((GL,Ad),tL))),(((GK,Ad),tK),(r,((GR,Ad),tR)))) acc) <=>
       agraph_acon_sat DSIG Sd zc TG Mp ((GR,Ad),tR) H (((GR,Ad),tR),(n,H)) acc)
Proof
  rpt gen_tac >> strip_tac >>
  `is_typed_attr_gts DSIG Sd zc TG P /\
   (Ad,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
   is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) /\
   mprime_pushpull_closed_along_M (AGraphs_ATG DSIG Sd zc TG)
     (agraphs_atg_M DSIG Sd zc TG) Mp /\
   mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp` by
    fs[fagt_12_7_u2_def, fagt_12_1_u1_def] >>
  `is_attr_type_graph DSIG Sd zc TG /\
   is_typed_attr_production DSIG Sd zc TG Ad (GL,tL) (GK,tK) (GR,tR) l r` by
    (fs[fagt_9_4_def] >> metis_tac[]) >>
  `is_category (AGraphs_ATG DSIG Sd zc TG)` by metis_tac[fagt_9_11_aux_cat] >>
  drule_all fagt_12_12_aux_prod >> strip_tac >>
  qspecl_then [`AGraphs_ATG DSIG Sd zc TG`,`agraphs_atg_M DSIG Sd zc TG`,`Mp`,
    `((GL,Ad),tL)`,`((GK,Ad),tK)`,`((GR,Ad),tR)`,
    `(((GK,Ad),tK),(l,((GL,Ad),tL)))`,`(((GK,Ad),tK),(r,((GR,Ad),tR)))`,`acc`]
    mp_tac fagt_7_17 >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> rewrite_tac[fagt_12_11_def, fagt_12_4_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  qexistsl_tac [`D`,`f`,`g`,`k`] >>
  fs[fagt_9_2_def, fagt_5_2_def] >>
  fs[fagt_A_17_def]
QED
