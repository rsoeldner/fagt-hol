Theory agraph10_19c2

Ancestors agraph11_16 agraph10_18 agraph9_19u1 agraph9_21c3 agraph12_2c3 hlr6_19u1 hlr6_6u1 hlr5_27 graph2_2

(* aux for 10.19-c2: closure of M' under pushouts and pullbacks along M gives the form of Thm 10.18 *)
Theorem fagt_10_19_c2_aux_closed:
  !(C : ('o,'m) cat) M M'.
    closed_under_po_pb_along_M C M M' ==> mprime_closed_along_M C M M'
Proof
  rewrite_tac[fagt_9_19_u1_def, fagt_6_19_u1_def, fagt_6_6_u1_def, fagt_6_6_u1_pb_def] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`A`,`B`,`Cc`,`D`,`m`,`f`,`g`,`n`] mp_tac) >>
  (impl_tac >- (fs[fagt_2_16_def, fagt_2_22_def] >> metis_tac[])) >>
  metis_tac[]
QED

(* M'_1 of Ex 9.22 is agM0 (9.21-c3), M'_2 is agM2 (12.2-c3), as in DECISIONS row 10.15-c1 and Claims 9.22-c4/c5 *)
(* INFINITE univ(:'s) is inherited from Lem 11.16 (ENCODING difference 5, DECISIONS row 10.19-c2) *)
(* Claim 10.19-c2 p219 l47 | deps: Thm 10.18, Ex 9.22, Def 9.20, Def 5.27, Lem 11.16 | proof: book *)
Theorem fagt_10_19_c2:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('s,'s,'s,'s,'s) egraph) M'.
    INFINITE univ(:'s) /\ wf_sig SIG /\ is_attr_type_graph SIG Sd zc TG /\
    (!s. s IN SIG.sorts ==> zc s = s) /\
    DISJOINT SIG.sorts (TG.VG UNION TG.EG UNION TG.ENA UNION TG.EEA) /\
    DISJOINT TG.VG TG.EG /\ DISJOINT TG.VG TG.ENA /\ DISJOINT TG.VG TG.EEA /\
    DISJOINT TG.EG TG.ENA /\ DISJOINT TG.EG TG.EEA /\ DISJOINT TG.ENA TG.EEA /\
    (M' = agM0 SIG Sd zc TG \/ M' = agM2 SIG Sd zc TG) ==>
    closed_under_po_pb_along_M (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M' /\
    mprime_closed_along_M (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M' /\
    has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
      (agraphs_atg_M SIG Sd zc TG) M'
Proof
  rpt gen_tac >> strip_tac >>
  `closed_under_po_pb_along_M (AGraphs_ATG SIG Sd zc TG)
     (agraphs_atg_M SIG Sd zc TG) M' /\
   has_M_Mprime_po_pb_decomp (AGraphs_ATG SIG Sd zc TG)
     (agraphs_atg_M SIG Sd zc TG) M'` by metis_tac[fagt_11_16] >>
  metis_tac[fagt_10_19_c2_aux_closed]
QED
