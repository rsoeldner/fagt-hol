Theory hlr4_1

Ancestors catA_1b graph2_2 catA_1

(* Def 4.1 p78 l7 | deps: Def 2.16, Def 2.22, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_1_def:
  is_van_kampen_square C A B Cc D m f g n <=>
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
    (!A' B' Cc' D' a b c d m' f' g' n'.
       A' IN C.obj /\ B' IN C.obj /\ Cc' IN C.obj /\ D' IN C.obj /\
       a IN C.hom A' A /\ b IN C.hom B' B /\
       c IN C.hom Cc' Cc /\ d IN C.hom D' D /\
       m' IN C.hom A' B' /\ f' IN C.hom A' Cc' /\
       g' IN C.hom B' D' /\ n' IN C.hom Cc' D' /\
       C.comp A' A Cc f a = C.comp A' Cc' Cc c f' /\
       C.comp A' A B m a = C.comp A' B' B b m' /\
       C.comp A' B' D' g' m' = C.comp A' Cc' D' n' f' /\
       C.comp Cc' D' D d n' = C.comp Cc' Cc D n c /\
       C.comp B' D' D d g' = C.comp B' B D g b /\
       C.comp A B D g m = C.comp A Cc D n f /\
       is_pullback C (A',Cc',A,Cc) (f,c) (f',a) /\
       is_pullback C (A',B',A,B) (m,b) (m',a) ==>
       (is_pushout C (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback C (Cc',D',Cc,D) (n,d) (n',c) /\
        is_pullback C (B',D',B,D) (g,d) (g',b)))
End
