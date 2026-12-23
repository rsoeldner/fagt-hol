Theory hlr6_7

Ancestors hlr5_2 hlr5_1 catA_1 pred_set list

(* Def 6.7 p130 l14 | deps: Def 5.1, Def 5.2, Def 5.4, Def 4.9, Def 4.13, Def A.17 | proof: book *)
Inductive fagt_6_7:
  (* n = 0: just the extension morphism k0 *)
  (!C M G G' k. G IN C.obj /\ G' IN C.obj /\ k IN C.hom G G' ==>
     is_extension_diagram C M [] G G' k G G' k) /\
  (* n = 0 up to isomorphism: G iso Gn, G' iso Gn', and the square commutes *)
  (!C M G G' k Gn Gn' kn i i'.
     k IN C.hom G G' /\ kn IN C.hom Gn Gn' /\
     iso C G Gn i /\ iso C G' Gn' i' /\
     C.comp G Gn Gn' kn i = C.comp G G' Gn' i' k ==>
     is_extension_diagram C M [] G G' k Gn Gn' kn) /\
  (* first DPO step of t and t' (matches k o m), then the rest *)
  (!C M L K R l r ps G D G1 G' D' G1' k k1 d m j n f g f' g' Gn Gn' kn.
     is_direct_trans C M (L,K,R,l,r) (G,D,G1) (m,j,n,f,g) /\
     is_direct_trans C M (L,K,R,l,r) (G',D',G1')
       (C.comp L G G' k m, C.comp K D D' d j, C.comp R G1 G1' k1 n, f', g') /\
     k IN C.hom G G' /\ k1 IN C.hom G1 G1' /\ d IN C.hom D D' /\
     is_pushout C (D,G,D',G') (f,d) (f',k) /\
     is_pushout C (D,G1,D',G1') (g,d) (g',k1) /\
     is_extension_diagram C M ps G1 G1' k1 Gn Gn' kn ==>
     is_extension_diagram C M ((L,K,R,l,r)::ps) G G' k Gn Gn' kn)
End
