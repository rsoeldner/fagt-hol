Theory agraph12_20c1

Ancestors agraph12_15 agraph9_4 pred_set

(* Claim 12.20-c1 p253 l35 | deps: Def 12.15 | proof: own *)
Theorem fagt_12_20_c1:
  !DSIG Sd zc TG P G0 Mp pl k0 NACp cl dl del k G
   Alg GL tL GK tK GR tR l r.
    is_layered_grammar ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp cl dl del /\
    k <= k0 /\ ~del k /\
    f1215_derivable DSIG Sd zc TG Mp P pl NACp k0 G0 k G /\
    (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) IN P /\
    pl (Alg,(GL,tL),(GK,tK),(GR,tR),l,r) = k ==>
    FINITE {m | m IN (AGraphs_ATG DSIG Sd zc TG).hom ((GL,Alg),tL) G /\
                f1215_nacs_sat DSIG Sd zc TG Mp ((GL,Alg),tL) G m
                  (NACp (Alg,(GL,tL),(GK,tK),(GR,tR),l,r))}
Proof
  rw[fagt_12_15_def, f1215_finitary_def] >> metis_tac[]
QED
