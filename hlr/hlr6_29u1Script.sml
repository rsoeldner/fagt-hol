Theory hlr6_29u1

Ancestors hlr5_27 hlr6_6u1 catA_1 graph2_2 pred_set

(* Assum 6.29-u1 p151 l25 | deps: Def 4.9, Def 4.13, Def 5.4, Def 5.27, Def 6.6-u1, Def A.15, Def A.17, Def A.22, Def A.26 | proof: book *)
Definition fagt_6_29_u1_def:
  has_binary_coproducts (C : ('o,'m) cat) <=>
    !A B.
      A IN C.obj /\ B IN C.obj ==>
      ?D iA iB. is_coproduct C (A,B,D) (iA,iB)
End

(* Assum 6.29-u1 p151 l25 | deps: Def A.15 | proof: book *)
Definition fagt_6_29_u1_epi_def:
  has_weak_epi_mprime_factorization (C : ('o,'m) cat) Mp <=>
    !A B f.
      A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
      ?D e m.
        D IN C.obj /\ e IN C.hom A D /\ m IN C.hom D B /\
        epi C A D e /\ m IN Mp /\ C.comp A D B m e = f
End

(* Assum 6.29-u1 p151 l25 | deps: - | proof: book *)
Definition fagt_6_29_u1_comp_def:
  mprime_comp_decomp_closed (C : ('o,'m) cat) Mp <=>
    !A B Cc f g.
      A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
      f IN C.hom A B /\ g IN C.hom B Cc ==>
      (f IN Mp /\ g IN Mp ==> C.comp A B Cc g f IN Mp) /\
      (C.comp A B Cc g f IN Mp /\ g IN Mp ==> f IN Mp)
End

(* Assum 6.29-u1 p151 l25 | deps: Def 4.9, Def 6.6-u1, Def A.17, Def A.22 | proof: book *)
Definition fagt_6_29_u1_pp_def:
  mprime_pushpull_closed_along_M (C : ('o,'m) cat) M Mp <=>
    (!A B Cc D m f n g.
      is_pushout C (A,B,Cc,D) (m,f) (n,g) /\
      m IN M /\ f IN Mp ==> g IN Mp) /\
    (!A B Cc D m f n g.
      is_pullback C (A,B,Cc,D) (n,g) (m,f) /\
      n IN M /\ g IN Mp ==> f IN Mp)
End

(* Assum 6.29-u1 p151 l25 | deps: Def 5.27 | proof: book *)
Definition fagt_6_29_u1_popb_def:
  mprime_po_pb_decomp (C : ('o,'m) cat) M Mp <=>
    has_M_Mprime_po_pb_decomp C M Mp
End
