Theory hlr5_2

Ancestors hlr5_1 graph2_2 catA_1 pred_set

(* Def 5.2 p102 l14 | deps: Def 5.1, Def A.17, Def 3.2, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_5_2_def:
  is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) <=>
    is_production C M L K R l r /\
    G IN C.obj /\ D IN C.obj /\ H IN C.obj /\
    m IN C.hom L G /\ k IN C.hom K D /\ n IN C.hom R H /\
    f IN C.hom D G /\ g IN C.hom D H /\
    is_pushout C (K,L,D,G) (l,k) (f,m) /\
    is_pushout C (K,R,D,H) (r,k) (g,n)
End

(* Def 5.2 p102 l28 | deps: Def 5.1, Def A.17, Def 3.2, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_5_2_iso_def:
  objs_iso C G G' <=>
    ?i j. i IN C.hom G G' /\ j IN C.hom G' G /\
          C.comp G G' G j i = C.id G /\ C.comp G' G G' i j = C.id G'
End

(* Def 5.2 p102 l24 | deps: Def 5.1, Def A.17, Def 3.2, Def 4.9, Def 4.13 | proof: book *)
Inductive is_transformation:
  (!C M P G G'. G IN C.obj /\ objs_iso C G G' ==> is_transformation C M P G G') /\
  (!C M P G H H' p D d.
     p IN P /\ is_direct_trans C M p (G,D,H) d /\
     is_transformation C M P H H' ==> is_transformation C M P G H')
End
