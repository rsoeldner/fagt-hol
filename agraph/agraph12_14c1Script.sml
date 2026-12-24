Theory agraph12_14c1

Ancestors agraph12_12 agraph12_7u2 agraph12_1u1 hlr7_23 hlr7_22 agraph9_11 agraph9_4 hlr6_29u1 hlr5_1 catA_1 pred_set

(* Claim 12.14-c1 p249 l39 | deps: Def 7.22, Thm 7.23, Thm 12.9, Thm 12.12 | proof: book *)
Theorem fagt_12_14_c1:
  !(DSIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph) Mp P
    Ad GL tL GK tK GR tR l r (c : (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)), (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's))), 'i) constraint).
    agraph_sec122_assum DSIG Sd zc TG Mp P (Ad,(GL,tL),(GK,tK),(GR,tR),l,r) /\
    con_in_M (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) c ==>
    ?A A'.
      A = guar_acon (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
            ((GL,Ad),tL) ((GK,Ad),tK) ((GR,Ad),tR)
            (((GK,Ad),tK),(l,((GL,Ad),tL))) (((GK,Ad),tK),(r,((GR,Ad),tR))) c /\
      A' = pres_acon (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
            ((GL,Ad),tL) ((GK,Ad),tK) ((GR,Ad),tR)
            (((GK,Ad),tK),(l,((GL,Ad),tL))) (((GK,Ad),tK),(r,((GR,Ad),tR))) c /\
      acon_over (AGraphs_ATG DSIG Sd zc TG) ((GL,Ad),tL) A /\
      acon_over (AGraphs_ATG DSIG Sd zc TG) ((GL,Ad),tL) A' /\
      c_guaranteeing (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
        (((GL,Ad),tL),((GK,Ad),tK),((GR,Ad),tR),
         (((GK,Ad),tK),(l,((GL,Ad),tL))),(((GK,Ad),tK),(r,((GR,Ad),tR))))
        (A, (acon_true : (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)), (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's))), 'i + ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's))) # (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)))) acon)) c /\
      c_preserving (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) Mp
        (((GL,Ad),tL),((GK,Ad),tK),((GR,Ad),tR),
         (((GK,Ad),tK),(l,((GL,Ad),tL))),(((GK,Ad),tK),(r,((GR,Ad),tR))))
        (A', (acon_true : (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)), (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's))), 'i + ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's))) # (((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # (('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) # ((('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) # ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)))) acon)) c
Proof
  rpt gen_tac >> strip_tac >>
  `is_typed_attr_gts DSIG Sd zc TG P /\
   (Ad,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
   is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (agraphs_atg_M DSIG Sd zc TG) /\
   has_binary_coproducts (AGraphs_ATG DSIG Sd zc TG) /\
   has_weak_epi_mprime_factorization (AGraphs_ATG DSIG Sd zc TG) Mp /\
   mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp /\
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
    `(((GK,Ad),tK),(l,((GL,Ad),tL)))`,`(((GK,Ad),tK),(r,((GR,Ad),tR)))`,`c`]
    mp_tac fagt_7_23 >>
  impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> simp[] >> metis_tac[]
QED
