Theory agraph10_2

Ancestors agraph9_2 agraph8_14 agraph8_10 agraph8_8 agraph8_7 agraph8_6
  agraph8_4 agraph8_1 hlr6_9 catA_23 catA_1b catA_1 catA_3 graph2_2b
  graph2_2 algB_11 algB_9 algB_8 algB_7 algB_1 pred_set pair list

(* Def 10.2 p208 l44 | deps: Def 9.2, Fact 8.14, Def 8.10, Def 6.9, Def A.22 | proof: book *)
Inductive fagt_10_2:
  (!SIG Sd zc TG G.
     G IN (AGraphs_ATG SIG Sd zc TG).obj ==>
     attr_derived_span SIG Sd zc TG [] G G G
       ((AGraphs_ATG SIG Sd zc TG).id G)
       ((AGraphs_ATG SIG Sd zc TG).id G)) /\
  (!SIG Sd zc TG G G' i j.
     G IN (AGraphs_ATG SIG Sd zc TG).obj /\
     G' IN (AGraphs_ATG SIG Sd zc TG).obj /\
     i IN (AGraphs_ATG SIG Sd zc TG).hom G G' /\
     j IN (AGraphs_ATG SIG Sd zc TG).hom G' G /\
     (AGraphs_ATG SIG Sd zc TG).comp G G' G j i =
       (AGraphs_ATG SIG Sd zc TG).id G /\
     (AGraphs_ATG SIG Sd zc TG).comp G' G G' i j =
       (AGraphs_ATG SIG Sd zc TG).id G' ==>
     attr_derived_span SIG Sd zc TG [] G G G'
       ((AGraphs_ATG SIG Sd zc TG).id G) i) /\
  (!SIG Sd zc TG Alg GL tL GK tK GR tR l r G m D k f H n g.
     attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r G m D k f H n g ==>
     attr_derived_span SIG Sd zc TG
       [((Alg,(GL,tL),(GK,tK),(GR,tR),l,r),(G,m,D,k,f,H,n,g))]
       G D H f g) /\
  (!SIG Sd zc TG ts G0 D' Gn d0 d1
    Alg GL tL GK tK GR tR l r Gn1 m Dn k f n g D d2 d3.
     attr_derived_span SIG Sd zc TG ts G0 D' Gn d0 d1 /\
     attr_dpo_step SIG Sd zc TG Alg (GL,tL) (GK,tK) (GR,tR) l r
       Gn m Dn k f Gn1 n g /\
     is_pullback (AGraphs_ATG SIG Sd zc TG)
       (D,Dn,D',Gn) (d1,f) (d3,d2) ==>
     attr_derived_span SIG Sd zc TG
       (SNOC ((Alg,(GL,tL),(GK,tK),(GR,tR),l,r),
              (Gn,m,Dn,k,f,Gn1,n,g)) ts)
       G0 D Gn1
       ((AGraphs_ATG SIG Sd zc TG).comp D D' G0 d0 d2)
       ((AGraphs_ATG SIG Sd zc TG).comp D Dn Gn1 g d3))
End
