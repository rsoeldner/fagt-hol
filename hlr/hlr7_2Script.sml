Theory hlr7_2

Ancestors hlr6_29u1 catA_1 relation

Datatype:
  constraint =
      con_true
    | con_atom 'a 'a 'b
    | con_neg constraint
    | con_conj (num -> constraint)
    | con_disj (num -> constraint)
End

(* aux for 7.2 *)
Definition con_sub_def:
  con_sub x y <=>
    (?c. y = con_neg c /\ x = c) \/
    (?k. y = con_conj k /\ x IN IMAGE k UNIV) \/
    (?k. y = con_disj k /\ x IN IMAGE k UNIV)
End

(* aux for 7.2 *)
Definition con_sub5_def:
  con_sub5 = inv_image con_sub (\(C,Mp,G,c). c)
End

(* aux for 7.2 *)
Theorem con_sub_wf:
  WF con_sub
Proof
  rw[relationTheory.WF_EQ_INDUCTION_THM] >>
  MATCH_MP_TAC (DB.fetch "hlr7_2" "constraint_induction") >>
  rpt strip_tac >>
  rw[con_sub_def, DB.fetch "hlr7_2" "constraint_distinct"]
QED

(* aux for 7.2 *)
Theorem con_sub5_wf:
  WF con_sub5
Proof
  rw[con_sub5_def] >> irule relationTheory.WF_inv_image >> rw[con_sub_wf]
QED

(* Def 7.2 p152 l41 | deps: Assum 6.29-u1, Def 3.39, Def 4.9, Def 4.13 | proof: book *)
Definition fagt_7_2_def:
  (con_sat (C : ('b,'a) cat) Mp (G : 'a) con_true <=> G IN C.obj) /\
  (con_sat C Mp G (con_atom P Cc a) <=>
     G IN C.obj /\ P IN C.obj /\ Cc IN C.obj /\ a IN C.hom P Cc /\
     (!p. p IN C.hom P G /\ p IN Mp ==>
          ?q. q IN C.hom Cc G /\ q IN Mp /\ C.comp P Cc G q a = p)) /\
  (con_sat C Mp G (con_neg c) <=>
     G IN C.obj /\ ~con_sat C Mp G c) /\
  (con_sat C Mp G (con_conj k) <=>
     G IN C.obj /\ (!i. con_sat C Mp G (k i))) /\
  (con_sat C Mp G (con_disj k) <=>
     G IN C.obj /\ (?i. con_sat C Mp G (k i)))
Termination
  WF_REL_TAC `con_sub5` >>
  rw[con_sub5_wf, con_sub5_def, relationTheory.inv_image_thm,
     con_sub_def] >> metis_tac[]
End

(* aux for 7.2 *)
Definition con_equiv_def:
  con_equiv (C : ('b,'a) cat) Mp c c' <=>
    !G. G IN C.obj ==> (con_sat C Mp G c <=> con_sat C Mp G c')
End

(* aux for 7.2 *)
Definition con_false_def:
  con_false = con_neg con_true
End
