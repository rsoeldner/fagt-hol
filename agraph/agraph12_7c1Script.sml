Theory agraph12_7c1

Ancestors agraph12_5 agraph12_4 hlr7_9 hlr7_8 hlr7_6 hlr6_29u1 agraph8_8 catA_1

(* Claim 12.7-c1 p242 l31 | deps: Fact 7.9, Def 7.8, Def 12.4, Def 12.5 | proof: own *)
Theorem fagt_12_7_c1:
  !DSIG Sd zc TG Mp.
    is_category (AGraphs_ATG DSIG Sd zc TG) /\
    mprime_comp_decomp_closed (AGraphs_ATG DSIG Sd zc TG) Mp ==>
    (!L X x G m.
       L IN (AGraphs_ATG DSIG Sd zc TG).obj /\ G IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       X IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       x IN (AGraphs_ATG DSIG Sd zc TG).hom L X /\
       m IN (AGraphs_ATG DSIG Sd zc TG).hom L G ==>
       (agraph_nac_sat DSIG Sd zc TG Mp L G m X x <=>
        agraph_acon_sat DSIG Sd zc TG Mp L G m
          (acon_atom ({} : 'i set) X x (\i. ARB) (\i. ARB)))) /\
    (!L X x I Cf xif G m.
       L IN (AGraphs_ATG DSIG Sd zc TG).obj /\ G IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       X IN (AGraphs_ATG DSIG Sd zc TG).obj /\
       x IN (AGraphs_ATG DSIG Sd zc TG).hom L X /\
       m IN (AGraphs_ATG DSIG Sd zc TG).hom L G /\
       (!i. i IN I ==> Cf i IN (AGraphs_ATG DSIG Sd zc TG).obj /\
                       xif i IN (AGraphs_ATG DSIG Sd zc TG).hom X (Cf i)) ==>
       (nacon_sat (AGraphs_ATG DSIG Sd zc TG) Mp L G m X x I Cf xif <=>
        agraph_acon_sat DSIG Sd zc TG Mp L G m
          (acon_conj {i | i IN I /\ xif i IN Mp}
            (\i. acon_atom ({} : 'i set) (Cf i)
                   ((AGraphs_ATG DSIG Sd zc TG).comp L X (Cf i) (xif i) x)
                   (\i. ARB) (\i. ARB)))))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all fagt_7_9 >> strip_tac >>
  simp[fagt_12_4_def, fagt_12_5_def] >> metis_tac[]
QED
