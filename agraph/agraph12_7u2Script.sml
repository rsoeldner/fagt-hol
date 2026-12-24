Theory agraph12_7u2

Ancestors agraph12_1u1 agraph9_21c3 agraph9_4 agraph11_5 hlr6_29u1 pred_set

(* Assum 12.7-u2 p242 l40 | deps: Assum 12.1-u1, Assum 6.29-u1, Thm 11.11, Thm 11.3, Lem 11.15, Def A.15, Def 5.27, Lem 11.16, Thm 7.13, Def 9.4 | proof: book *)
Definition fagt_12_7_u2_def:
  agraph_sec122_assum DSIG Sd zc TG Mp P p <=>
    (Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               inj_amor (FST (FST M)) (FST (SND (SND M))) (FST (SND M))} \/
     Mp = {M | M IN (AGraphs_ATG DSIG Sd zc TG).hom (FST M) (SND (SND M)) /\
               INJ (FST (FST (SND M))).fVG (FST (FST (FST M))).VG (FST (FST (SND (SND M)))).VG /\
               INJ (FST (FST (SND M))).fEG (FST (FST (FST M))).EG (FST (FST (SND (SND M)))).EG /\
               INJ (FST (FST (SND M))).fENA (FST (FST (FST M))).ENA (FST (FST (SND (SND M)))).ENA /\
               INJ (FST (FST (SND M))).fEEA (FST (FST (FST M))).EEA (FST (FST (SND (SND M)))).EEA}) /\
    agraph_gen_assum DSIG Sd zc TG Mp /\
    has_binary_coproducts (AGraphs_ATG DSIG Sd zc TG) /\
    has_weak_epi_mprime_factorization (AGraphs_ATG DSIG Sd zc TG) Mp /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp /\
    mprime_pushpull_closed_along_M (AGraphs_ATG DSIG Sd zc TG)
      (agraphs_atg_M DSIG Sd zc TG) Mp /\
    mprime_po_pb_decomp (AGraphs_ATG DSIG Sd zc TG)
      (agraphs_atg_M DSIG Sd zc TG) Mp /\
    is_typed_attr_gts DSIG Sd zc TG P /\ p IN P
End
