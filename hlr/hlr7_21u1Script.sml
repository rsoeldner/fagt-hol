Theory hlr7_21u1

Ancestors hlr7_6 hlr7_10 hlr6_29u1 catA_1 relation

(* aux for 7.21-u1 *)
Definition acon_over_rel_def:
  acon_over_rel = inv_image acon_sub (\(C,L,c). c)
End

(* aux for 7.21-u1 *)
Theorem acon_over_rel_wf:
  WF acon_over_rel
Proof
  rw[acon_over_rel_def] >> irule relationTheory.WF_inv_image >> rw[acon_sub_wf]
QED

(* aux for 7.21-u1 *)
Definition acon_over_def:
  (acon_over (C : ('o,'m) cat) L acon_true <=> L IN C.obj) /\
  (acon_over C L (acon_atom I X x Cf xif) <=>
     L IN C.obj /\ X IN C.obj /\ x IN C.hom L X /\
     (!i. i IN I ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i))) /\
  (acon_over C L (acon_neg c) <=> L IN C.obj /\ ~acon_over C L c) /\
  (acon_over C L (acon_conj I k) <=>
     L IN C.obj /\ (!i. i IN I ==> acon_over C L (k i))) /\
  (acon_over C L (acon_disj I k) <=>
     L IN C.obj /\ (?i. i IN I /\ acon_over C L (k i)))
Termination
  WF_REL_TAC `acon_over_rel` >>
  rw[acon_over_rel_wf, acon_over_rel_def, relationTheory.inv_image_thm,
     acon_sub_def] >> metis_tac[]
End

(* Def 7.21-u1 p164 l19 | deps: Def 5.1, Def 5.2, Def 7.10 | proof: book *)
Definition fagt_7_21_u1_def:
  is_ext_prod (C : ('o,'m) cat) M L K R l r AL AR <=>
    is_production C M L K R l r /\
    acon_over C L AL /\ acon_over C R AR
End

(* aux for 7.21-u1 *)
Definition fagt_7_21_u1_trans_def:
  is_ext_direct_trans (C : ('o,'m) cat) M Mp
    (L,K,R,l,r) (G,D,H) (m,k,n,f,g) AL AR <=>
    is_ext_prod C M L K R l r AL AR /\
    is_direct_trans C M (L,K,R,l,r) (G,D,H) (m,k,n,f,g) /\
    acon_sat C Mp L G m AL /\
    acon_sat C Mp R H n AR
End
