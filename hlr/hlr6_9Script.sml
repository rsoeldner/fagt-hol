Theory hlr6_9

Ancestors hlr5_2 hlr5_1 catA_1b catA_1 pred_set list

(* Def 6.9 p131 l46 | deps: Def 5.2, Def 5.1, Def 4.9, Def 4.13, Def A.22 | proof: book *)
Inductive fagt_6_9:
  (* identical transformation, and the n = 0 case G0 iso G0' *)
  (!C M G. G IN C.obj ==>
     derived_span C M [] G G G (C.id G) (C.id G)) /\
  (!C M G G' i j. G IN C.obj /\ G' IN C.obj /\ i IN C.hom G G' /\ j IN C.hom G' G /\
     C.comp G G' G j i = C.id G /\ C.comp G' G G' i j = C.id G' ==>
     derived_span C M [] G G G' (C.id G) i) /\
  (* direct transformation: the span (G <- D -> H) *)
  (!C M p G D H m k n f g. is_direct_trans C M p (G,D,H) (m,k,n,f,g) ==>
     derived_span C M [(p,(G,D,H),(m,k,n,f,g))] G D H f g) /\
  (* last step: composition via the pullback (P) *)
  (!C M ts G0 D' Gn d0 d1 p Dn Gn1 m k n f g D d2 d3.
     derived_span C M ts G0 D' Gn d0 d1 /\
     is_direct_trans C M p (Gn,Dn,Gn1) (m,k,n,f,g) /\
     is_pullback C (D,D',Dn,Gn) (f,d1) (d2,d3) ==>
     derived_span C M (SNOC (p,(Gn,Dn,Gn1),(m,k,n,f,g)) ts) G0 D Gn1
       (C.comp D D' G0 d0 d2) (C.comp D Dn Gn1 g d3))
End
