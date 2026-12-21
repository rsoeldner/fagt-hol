Theory hlr7_6

Ancestors hlr6_29u1 catA_1 relation

Datatype:
  acon =
      acon_true
    | acon_atom ('i set) 'a 'b ('i -> 'a) ('i -> 'b)
    | acon_neg acon
    | acon_conj ('i set) ('i -> acon)
    | acon_disj ('i set) ('i -> acon)
End

(* aux for 7.6 *)
Definition acon_sub_def:
  acon_sub x y <=>
    (?c. y = acon_neg c /\ x = c) \/
    (?I k. y = acon_conj I k /\ x IN IMAGE k UNIV) \/
    (?I k. y = acon_disj I k /\ x IN IMAGE k UNIV)
End

(* aux for 7.6 *)
Definition acon_sat_rel_def:
  acon_sat_rel = inv_image acon_sub (\(C,Mp,L,G,m,c). c)
End

(* aux for 7.6 *)
Theorem acon_sub_wf:
  WF acon_sub
Proof
  rw[relationTheory.WF_EQ_INDUCTION_THM] >>
  MATCH_MP_TAC (DB.fetch "hlr7_6" "acon_induction") >>
  rpt strip_tac >>
  rw[acon_sub_def, DB.fetch "hlr7_6" "acon_distinct"]
QED

(* aux for 7.6 *)
Theorem acon_sat_rel_wf:
  WF acon_sat_rel
Proof
  rw[acon_sat_rel_def] >>
  irule relationTheory.WF_inv_image >> rw[acon_sub_wf]
QED

(* Def 7.6 p154 l25 | deps: Def 3.45, Assum 6.29-u1 | proof: book *)
Definition fagt_7_6_def:
  (acon_sat (C : ('o,'m) cat) Mp L G m acon_true <=>
     L IN C.obj /\ G IN C.obj /\ m IN C.hom L G) /\
  (acon_sat C Mp L G m (acon_atom I X x Cf xif) <=>
     L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\
     X IN C.obj /\ x IN C.hom L X /\
     (!i. i IN I ==> Cf i IN C.obj /\ xif i IN C.hom X (Cf i)) /\
     (!p. p IN C.hom X G /\ p IN Mp /\ C.comp L X G p x = m ==>
          ?i q. i IN I /\ q IN C.hom (Cf i) G /\ q IN Mp /\
                C.comp X (Cf i) G q (xif i) = p)) /\
  (acon_sat C Mp L G m (acon_neg c) <=>
     L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\
     ~acon_sat C Mp L G m c) /\
  (acon_sat C Mp L G m (acon_conj I k) <=>
     L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\
     (!i. i IN I ==> acon_sat C Mp L G m (k i))) /\
  (acon_sat C Mp L G m (acon_disj I k) <=>
     L IN C.obj /\ G IN C.obj /\ m IN C.hom L G /\
     (?i. i IN I /\ acon_sat C Mp L G m (k i)))
Termination
  WF_REL_TAC `acon_sat_rel` >>
  rw[acon_sat_rel_wf, acon_sat_rel_def, relationTheory.inv_image_thm,
     acon_sub_def] >> metis_tac[]
End

(* aux for 7.6 *)
Definition acon_equiv_def:
  acon_equiv C Mp L acc acc' <=>
    !G m. L IN C.obj /\ G IN C.obj /\ m IN C.hom L G ==>
          (acon_sat C Mp L G m acc <=> acon_sat C Mp L G m acc')
End

(* aux for 7.6 *)
Definition acon_false_def:
  acon_false = acon_neg acon_true
End
