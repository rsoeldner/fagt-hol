Theory agraph9_5c1

Ancestors agraph8_7 agraph8_6 agraph8_4 agraph9_19u1 agraph11_5 agraph11_11 agraph9_4 agraph9_1 agraph8_10 agraph8_8 hlr5_4 hlr5_1 catA_1 pred_set

(* aux for 9.5-c1: the productions of a typed attributed GTS as productions of AGraphs_ATG *)
Definition c95_prods_def:
  c95_prods SIG Sd zc TG P =
    {(oL,oK,oR,l,r) | ?Alg GL tL GK tK GR tR l0 r0.
       (Alg,(GL,tL),(GK,tK),(GR,tR),l0,r0) IN P /\
       oL = ((GL,Alg),tL) /\ oK = ((GK,Alg),tK) /\ oR = ((GR,Alg),tR) /\
       l = (oK,(l0,oL)) /\ r = (oK,(r0,oR))}
End

(* Claim 9.5-c1 p183 l36 | deps: Def 5.4, Def 8.10, Def 9.1, Def 9.4, Thm 11.11 | proof: own *)
Theorem fagt_9_5_c1:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) P.
    INFINITE univ(:'s) /\ wf_sig DSIG /\ is_attr_type_graph DSIG Sd zc TG /\
    (!s. s IN DSIG.sorts ==> zc s = s) /\
    DISJOINT DSIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    is_typed_attr_gts DSIG Sd zc TG P ==>
    is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) /\
    is_ahs (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG) (c95_prods DSIG Sd zc TG P) /\
    (!Alg GL tL GK tK GR tR l r.
       (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
       (((GK,Alg),tK),(l,((GL,Alg),tL))) IN ag919_M DSIG Sd zc TG /\
       (((GK,Alg),tK),(r,((GR,Alg),tR))) IN ag919_M DSIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >>
  `is_adhesive_hlr_category (AGraphs_ATG DSIG Sd zc TG) (ag919_M DSIG Sd zc TG)` by
    (mp_tac (CONJUNCT2 fagt_11_11) >> disch_then (qspecl_then [`DSIG`,`Sd`,`zc`,`TG`] mp_tac) >>
     simp[fagt_11_5_ag_def]) >>
  `!Alg GL tL GK tK GR tR l r.
     (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P ==>
     (((GK,Alg),tK),(l,((GL,Alg),tL))) IN ag919_M DSIG Sd zc TG /\
     (((GK,Alg),tK),(r,((GR,Alg),tR))) IN ag919_M DSIG Sd zc TG` by
    (rpt strip_tac >> fs[fagt_9_4_def] >> res_tac >>
     fs[fagt_9_1_def, ag919_M_def]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (simp[fagt_5_4_ahs_def, c95_prods_def] >> rpt strip_tac >>
      gvs[fagt_5_1_def] >> res_tac >> fs[fagt_9_4_def] >> res_tac >> fs[fagt_9_1_def, ag919_M_def, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def, fagt_8_8_def, fagt_A_5_def])
  >> metis_tac[]
QED
