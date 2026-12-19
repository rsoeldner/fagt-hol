Theory hlr4_13

Ancestors hlr4_4 hlr4_1 hlr4_10u1 catA_1

(* aux for 4.13: VK property restricted to cubes with m in M and (f in M or b,c,d in M) *)
Definition fagt_4_13_wvk_def:
  is_weak_vk_square C M A B Cc D m f g n <=>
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
       is_pullback C (A',B',A,B) (m,b) (m',a) /\
       m IN M /\ (f IN M \/ (b IN M /\ c IN M /\ d IN M)) ==>
       (is_pushout C (A',B',Cc',D') (m',f') (n',g') <=>
        is_pullback C (Cc',D',Cc,D) (n,d) (n',c) /\
        is_pullback C (B',D',B,D) (g,d) (g',b)))
End

(* Def 4.13 p87 l43 | deps: Def 4.1, Def 4.9, Def 4.10-u1, Def A.12, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_13_def:
  is_weak_adhesive_hlr_category C M <=>
    (!A B f. A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ f IN M ==>
       mono C A B f) /\
    (!A B A' B' f i j.
       A IN C.obj /\ B IN C.obj /\ A' IN C.obj /\ B' IN C.obj /\
       f IN C.hom A B /\ f IN M /\
       iso C A' A i /\ iso C B B' j ==>
       C.comp A' B B' j (C.comp A' A B f i) IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\ f IN M /\ g IN M ==>
       C.comp A B Cc g f IN M) /\
    (!A B Cc f g.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       f IN C.hom A B /\ g IN C.hom B Cc /\
       C.comp A B Cc g f IN M /\ g IN M ==>
       f IN M) /\
    (!A B Cc m f.
       A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
       m IN C.hom A B /\ f IN C.hom A Cc /\
       (m IN M \/ f IN M) ==>
       ?D f' g'. is_pushout C (A,B,Cc,D) (m,f) (f',g')) /\
    (!B Cc D f g.
       B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
       f IN C.hom Cc D /\ g IN C.hom B D /\
       (f IN M \/ g IN M) ==>
       ?A f' g'. is_pullback C (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B Cc D m f n g.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
       (m IN M \/ f IN M) ==>
       (m IN M ==> n IN M) /\ (f IN M ==> g IN M)) /\
    (!A B Cc D f g f' g'.
       is_pullback C (A,B,Cc,D) (f,g) (f',g') /\
       (f IN M \/ g IN M) ==>
       (f IN M ==> f' IN M) /\ (g IN M ==> g' IN M)) /\
    (!A B Cc D m f g n.
       is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==>
       is_weak_vk_square C M A B Cc D m f g n)
End
