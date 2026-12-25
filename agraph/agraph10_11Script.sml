Theory agraph10_11

Ancestors agraph10_10 agraph11_17 agraph11_11 agraph11_5 agraph11_3 agraph10_9 agraph10_2 hlr6_16 hlr6_14 hlr6_12 hlr6_9 hlr6_7 hlr6_1 hlr4_27 catA_1b catA_1 pred_set list

(* Thm 10.11 p214 l12 | deps: Thm 11.14, Thm 11.11, Thm 6.16, Lem 11.17, Fact 10.7, Def 6.1, Def 6.7, Def 6.9, Def 6.12, Def 10.1, Def 10.2, Def 10.9, Def 8.10 | proof: book *)
Theorem fagt_10_11:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) M'
    ts G0 D Gn d0 dn G0' k0 Gn' kn B Cc b0 u c0.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    po_closed_along_M (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) M' /\
    pb_closed_along_M (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) M' /\
    attr_derived_span SIG Sd zc TG ts G0 D Gn d0 dn /\
    is_extension_over (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (MAP ag1010_step ts) G0 D Gn d0 dn G0' k0 Gn' kn /\
    is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      G0 G0' k0 B Cc b0 u c0 /\ k0 IN M' ==>
    is_extension_diagram (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (MAP ag1010_prod (MAP FST ts)) G0 G0' k0 Gn Gn' kn /\
    attr_consistent SIG Sd zc TG ts G0 D Gn d0 dn G0' k0 /\
    ?b D' h l' r' c cn.
      b IN (AGraphs_ATG SIG Sd zc TG).hom B D /\ b IN agraphs_atg_M SIG Sd zc TG /\
      (AGraphs_ATG SIG Sd zc TG).comp B D G0 d0 b = b0 /\
      is_pushout (AGraphs_ATG SIG Sd zc TG) (D,G0,D',G0') (d0,h) (l',k0) /\
      is_pushout (AGraphs_ATG SIG Sd zc TG) (D,Gn,D',Gn') (dn,h) (r',kn) /\
      h IN M' /\ kn IN M' /\
      is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
        D D' h B Cc b u c /\
      is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
        Gn Gn' kn B Cc ((AGraphs_ATG SIG Sd zc TG).comp B D Gn dn b) u cn
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  qspecl_then [`AGraphs_ATG SIG Sd zc TG`,`agraphs_atg_M SIG Sd zc TG`,`M'`,
               `MAP ag1010_step ts`,`G0`,`D`,`Gn`,`d0`,`dn`,`G0'`,`k0`,`Gn'`,`kn`,
               `B`,`Cc`,`b0`,`u`,`c0`] mp_tac fagt_6_16 >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt strip_tac >>
      irule (CONJUNCT2 fagt_11_17) >> asm_rewrite_tac[]) >>
  rewrite_tac[fagt_10_10_aux_fst, fagt_6_12_def] >> strip_tac >>
  asm_rewrite_tac[fagt_10_9_def] >> metis_tac[]
QED
