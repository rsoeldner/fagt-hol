Theory agraph10_1

Ancestors agraph9_2 agraph9_1 agraph8_8 catA_1 catA_1b pred_set list

(* Def 10.1 p206 l35 | deps: Def 6.7, Def 9.1, Def 9.2, Def 8.7, Def 8.8 | proof: book *)
Inductive fagt_10_1:
  (!SIG Sd zc TG G G' k.
     G IN (AGraphs_ATG SIG Sd zc TG).obj /\ G' IN (AGraphs_ATG SIG Sd zc TG).obj /\
     k IN (AGraphs_ATG SIG Sd zc TG).hom G G' ==>
     attr_ext_diagram SIG Sd zc TG [] G G' k G G' k) /\
  (!SIG Sd zc TG Alg GL tL GK tK GR tR l r ps
    G m D j f G1 n g G' D' f' G1' g' k k1 d Gn Gn' kn.
     attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
       G m D j f G1 n g /\
     attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
       G' (FST (SND ((AGraphs_ATG SIG Sd zc TG).comp ((GL,Alg),tL) G G' k
                       (((GL,Alg),tL),(m,G)))))
       D' ((AGraphs_ATG SIG Sd zc TG).comp ((GK,Alg),tK) D D' d j) f'
       G1' (FST (SND ((AGraphs_ATG SIG Sd zc TG).comp ((GR,Alg),tR) G1 G1' k1
                        (((GR,Alg),tR),(n,G1))))) g' /\
     k IN (AGraphs_ATG SIG Sd zc TG).hom G G' /\
     k1 IN (AGraphs_ATG SIG Sd zc TG).hom G1 G1' /\
     d IN (AGraphs_ATG SIG Sd zc TG).hom D D' /\
     is_pushout (AGraphs_ATG SIG Sd zc TG) (D,G,D',G') (f,d) (f',k) /\
     is_pushout (AGraphs_ATG SIG Sd zc TG) (D,G1,D',G1') (g,d) (g',k1) /\
     attr_ext_diagram SIG Sd zc TG ps G1 G1' k1 Gn Gn' kn ==>
     attr_ext_diagram SIG Sd zc TG
       ((Alg,(GL,tL),(GK,tK),(GR,tR),l,r)::ps) G G' k Gn Gn' kn)
End
