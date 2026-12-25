Theory agraph9_28c2c

Ancestors agraph9_26 agraph9_6c1b agraph9_25 agraph9_24 agraph9_6u1 agraph9_6u1a agraph9_5c1 agraph9_4 agraph11_3 agraph8_8 hlr4_27 catA_1b catA_1 pred_set

(* aux for 9.28-c2: pushing out along an identity returns the other leg (L* = C_1) *)
Theorem fagt_9_28_c2_aux_po_id:
  !(DSIG : ('o, 's) alg_sig) Sd zc (TG : ('s, 's, 's, 's, 's) egraph) A B f.
    is_attr_type_graph DSIG Sd zc TG /\ (!s. s IN DSIG.sorts ==> zc s = s) /\
    A IN (AGraphs_ATG DSIG Sd zc TG).obj /\ B IN (AGraphs_ATG DSIG Sd zc TG).obj /\
    f IN (AGraphs_ATG DSIG Sd zc TG).hom A B ==>
    is_pushout (AGraphs_ATG DSIG Sd zc TG) (A,B,A,B)
      (f, (AGraphs_ATG DSIG Sd zc TG).id A) (f, (AGraphs_ATG DSIG Sd zc TG).id B)
Proof
  rpt strip_tac >> imp_res_tac fagt_11_3_aux_cat >>
  metis_tac[fagt_4_27]
QED

(* aux for 9.28-c2: MethodModeling is a typed attributed GTS *)
Theorem fagt_9_28_c2_aux_gts:
  is_typed_attr_gts mm_sig mm_SD I mm_TG mm_P
Proof
  assume_tac fagt_9_6_u1_aux_grammar >> fs[fagt_9_6_u1_def, fagt_9_4_grammar_def]
QED

(* aux for 9.28-c2: addClass and addParameter as productions of AGraphs_ATG *)
Theorem fagt_9_28_c2_aux_prods:
  (((mm_addClass_L,mm_T),mm_addClass_tL), ((mm_addClass_K,mm_T),mm_addClass_tK),
   ((mm_addClass_R,mm_T),mm_addClass_tR),
   (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_L,mm_T),mm_addClass_tL))),
   (((mm_addClass_K,mm_T),mm_addClass_tK),(mm_addClass_k,((mm_addClass_R,mm_T),mm_addClass_tR))))
    IN c95_prods mm_sig mm_SD I mm_TG mm_P /\
  (((mm_addParameter_L,mm_T),mm_addParameter_tL), ((mm_addParameter_K,mm_T),mm_addParameter_tK),
   ((mm_addParameter_R,mm_T),mm_addParameter_tR),
   (((mm_addParameter_K,mm_T),mm_addParameter_tK),
    (mm_addParameter_k,((mm_addParameter_L,mm_T),mm_addParameter_tL))),
   (((mm_addParameter_K,mm_T),mm_addParameter_tK),
    (mm_addParameter_k,((mm_addParameter_R,mm_T),mm_addParameter_tR))))
    IN c95_prods mm_sig mm_SD I mm_TG mm_P
Proof
  simp[c95_prods_def, mm_P_def, mm_addClass_def, mm_addParameter_def]
QED

(* aux for 9.28-c2: the synthesis of Thm 9.26 in MethodModeling *)
Theorem fagt_9_28_c2_aux_synth:
  !E' L1 K1 R1 l1 r1 L2 K2 R2 l2 r2 E e1 e2 C1 C2 s1 s2 ef1 ef2 kk1 kk2 lC rC q1 q2 L K R l r
   G D1 H1 m1 k1 n1 f1 g1 D2 G' m2 k2 n2 f2 g2.
    (L1,K1,R1,l1,r1) IN c95_prods mm_sig mm_SD (I : mm_el -> mm_el) mm_TG mm_P /\
    (L2,K2,R2,l2,r2) IN c95_prods mm_sig mm_SD (I : mm_el -> mm_el) mm_TG mm_P /\
    is_E_concurrent_constr (AGraphs_ATG mm_sig mm_SD (I : mm_el -> mm_el) mm_TG) (ag919_M mm_sig mm_SD (I : mm_el -> mm_el) mm_TG) E'
      (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (C1,C2,s1,s2,ef1,ef2) (kk1,kk2,lC,rC,q1,q2) (L,K,R,l,r) /\
    is_E_related_AGraphs_ATG mm_sig mm_SD (I : mm_el -> mm_el) mm_TG E' (L1,K1,R1,l1,r1) (L2,K2,R2,l2,r2) E e1 e2
      (G,D1,H1) (m1,k1,n1,f1,g1) (D2,G') (m2,k2,n2,f2,g2) ==>
    ?D m k n f g.
      is_direct_trans (AGraphs_ATG mm_sig mm_SD (I : mm_el -> mm_el) mm_TG) (ag919_M mm_sig mm_SD (I : mm_el -> mm_el) mm_TG)
        (L,K,R,l,r) (G,D,G') (m,k,n,f,g)
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_9_6_u1_aux_norm >> assume_tac fagt_9_28_c2_aux_gts >>
  mp_tac (ISPECL [``mm_sig``,``mm_SD``,``I : mm_el -> mm_el``,``mm_TG``,``mm_P``] fagt_9_26) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`E'`,`L1`,`K1`,`R1`,`l1`,`r1`,`L2`,`K2`,`R2`,`l2`,`r2`,`E`,`e1`,`e2`,
    `C1`,`C2`,`s1`,`s2`,`ef1`,`ef2`,`kk1`,`kk2`,`lC`,`rC`,`q1`,`q2`,`L`,`K'`,`R`,`l`,`r`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (drule o CONJUNCT1) >> metis_tac[]
QED

(* aux for 9.28-c2: the given sequence AG_1 => AG_2 (addClass, m_2) => AG_3 (addParameter, m_3) of Ex 9.6 *)
Theorem fagt_9_28_c2_aux_seq:
  ?m2 D2 k2 f2 n2 g2 m3 D3 k3 f3 n3 g3.
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addClass_L,mm_addClass_tL) (mm_addClass_K,mm_addClass_tK)
      (mm_addClass_R,mm_addClass_tR) mm_addClass_k mm_addClass_k
      c96_AG1 m2 D2 k2 f2 c96_AG2 n2 g2 /\
    attr_dpo_step mm_sig mm_SD I mm_TG mm_T
      (mm_addParameter_L,mm_addParameter_tL) (mm_addParameter_K,mm_addParameter_tK)
      (mm_addParameter_R,mm_addParameter_tR) mm_addParameter_k mm_addParameter_k
      c96_AG2 m3 D3 k3 f3 c96_AG3 n3 g3
Proof
  metis_tac[fagt_9_6_c1_aux_s2, fagt_9_6_c1_aux_s3]
QED
