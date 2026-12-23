Theory agraph10_14

Ancestors agraph9_2 agraph9_1 agraph4_11c8 hlr5_2 hlr5_1 agraph8_10 catA_1b catA_1 pred_set

(* aux for 10.14: a typed attributed DPO step is a direct transformation of AGraphs_ATG with atg_M *)
Theorem fagt_10_14_aux_step:
  !SIG Sd TG Alg GL tL GK tK GR tR l r G m D k f H n g.
    attr_dpo_step SIG Sd TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
    is_direct_trans (AGraphs_ATG SIG Sd TG) (atg_M SIG Sd TG)
      (((GL,Alg),tL),((GK,Alg),tK),((GR,Alg),tR),
       (((GK,Alg),tK),(l,((GL,Alg),tL))), (((GK,Alg),tK),(r,((GR,Alg),tR))))
      (G,D,H)
      ((((GL,Alg),tL),(m,G)), k, (((GR,Alg),tR),(n,H)), f, g)
Proof
  rw[fagt_9_2_def, fagt_5_2_def, fagt_5_1_def, fagt_9_1_def,
     fagt_4_11_c8_aux_memM] >>
  fs[fagt_A_17_def, fagt_4_11_c8_aux_hom, fagt_8_10_def] >> metis_tac[]
QED
