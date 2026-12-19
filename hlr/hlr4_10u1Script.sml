Theory hlr4_10u1

Ancestors hlr4_4 catA_1

(* Def 4.10-u1 p86 l41 | deps: Def 4.9, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_10_u1_def:
  po_along_M C M A B Cc D m f g n <=>
    is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ (m IN M \/ f IN M)
End

(* Def 4.10-u1 p86 l41 | deps: Def 4.9, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_10_u1_pocl_def:
  pushouts_closed_under C M <=>
    !A B Cc D m f g n.
      is_pushout C (A,B,Cc,D) (m,f) (n,g) /\ m IN M ==> n IN M
End

(* Def 4.10-u1 p86 l41 | deps: Def 4.9, Def A.17, Def A.22 | proof: book *)
Definition fagt_4_10_u1_pbcl_def:
  pullbacks_closed_under C M <=>
    !A B Cc D m f g n.
      is_pullback C (A,B,Cc,D) (n,g) (m,f) /\ n IN M ==> m IN M
End
