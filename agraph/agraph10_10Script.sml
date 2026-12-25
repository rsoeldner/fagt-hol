Theory agraph10_10

Ancestors agraph11_11 agraph11_5 agraph11_3 agraph10_14 agraph10_9 agraph10_2 agraph9_2 agraph9_1 agraph4_11c8 hlr6_14 hlr6_12 hlr6_9 hlr6_7 hlr5_2 catA_1b catA_1 pred_set list

(* a typed attributed production as a production of AGraphs_ATG *)
Definition ag1010_prod_def:
  ag1010_prod (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) =
    (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
     (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
End

(* a typed attributed DPO step as a direct transformation of AGraphs_ATG *)
Definition ag1010_step_def:
  ag1010_step ((Alg,(GL,tL),(GK,tK),(GR,tR),l,r),(G,m,D,k,f,H,n,g)) =
    (ag1010_prod (Alg,(GL,tL),(GK,tK),(GR,tR),l,r),(G,D,H),
     ((((GL,Alg),tL),(m,G)),k,(((GR,Alg),tR),(n,H)),f,g))
End

(* aux for 10.10: the productions of the translated steps *)
Theorem fagt_10_10_aux_fst:
  !ts. MAP FST (MAP ag1010_step ts) = MAP ag1010_prod (MAP FST ts)
Proof
  Induct >> simp[pairTheory.FORALL_PROD, ag1010_step_def]
QED

(* aux for 10.10: a derived span of Def 10.2 is one of Def 6.9 in AGraphs_ATG *)
Theorem fagt_10_10_aux_span:
  !SIG Sd zc TG ts G0 D Gn d0 dn.
    attr_derived_span SIG Sd zc TG ts G0 D Gn d0 dn ==>
    derived_span (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
      (MAP ag1010_step ts) G0 D Gn d0 dn
Proof
  ho_match_mp_tac fagt_10_2_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- simp[Once fagt_6_9_cases]
  >- (simp[Once fagt_6_9_cases] >> metis_tac[])
  >- (simp[Once fagt_6_9_cases, ag1010_step_def, ag1010_prod_def,
           fagt_11_11_aux_33] >>
      imp_res_tac fagt_10_14_aux_step >> metis_tac[])
  >> simp[MAP_SNOC, ag1010_step_def] >>
  irule (el 4 (CONJUNCTS fagt_6_9_rules)) >>
  simp[ag1010_prod_def, fagt_11_11_aux_33] >>
  imp_res_tac fagt_10_14_aux_step >> fs[fagt_11_11_aux_33] >> metis_tac[]
QED

(* Thm 10.10 p214 l6 | deps: Thm 11.14, Thm 11.11, Thm 6.14, Def 6.7, Def 6.9, Def 6.12, Def 10.1, Def 10.2, Def 10.9, Fact 10.7 | proof: book *)
Theorem fagt_10_10:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph)
    ts G0 D Gn d0 dn G0' k0.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    attr_consistent SIG Sd zc TG ts G0 D Gn d0 dn G0' k0 ==>
    ?Gn' kn.
      is_extension_diagram (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)
        (MAP ag1010_prod (MAP FST ts)) G0 G0' k0 Gn Gn' kn
Proof
  rpt gen_tac >> strip_tac >>
  `is_category (AGraphs_ATG SIG Sd zc TG)` by metis_tac[fagt_11_3_aux_cat] >>
  `is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG)` by
    (irule (CONJUNCT2 fagt_11_11) >> asm_rewrite_tac[]) >>
  fs[fagt_10_9_def] >> imp_res_tac fagt_10_10_aux_span >>
  rewrite_tac[GSYM fagt_10_10_aux_fst] >>
  irule fagt_6_14 >> asm_rewrite_tac[fagt_6_12_def] >> metis_tac[]
QED
