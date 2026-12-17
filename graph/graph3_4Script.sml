Theory graph3_4

Ancestors graph2_1 graph2_2 relation

Datatype:
  gcon =
      gcon_true
    | gcon_atom (('v,'e) graph) (('v,'e) graph) (('v,'v,'e,'e) gmor)
    | gcon_neg gcon
    | gcon_conj (num -> gcon)
    | gcon_disj (num -> gcon)
End

Datatype:
  tcon =
      tcon_true
    | tcon_atom (('v,'e) graph) (('v,'vt,'e,'et) gmor)
                 (('v,'e) graph) (('v,'vt,'e,'et) gmor)
                 (('v,'v,'e,'e) gmor)
    | tcon_neg tcon
    | tcon_conj (num -> tcon)
    | tcon_disj (num -> tcon)
End

(* aux for 3.39 *)
Definition gcon_sub_def:
  gcon_sub x y <=>
    (?c. y = gcon_neg c /\ x = c) \/
    (?k. y = gcon_conj k /\ x IN IMAGE k UNIV) \/
    (?k. y = gcon_disj k /\ x IN IMAGE k UNIV)
End

Definition tcon_sub_def:
  tcon_sub x y <=>
    (?c. y = tcon_neg c /\ x = c) \/
    (?k. y = tcon_conj k /\ x IN IMAGE k UNIV) \/
    (?k. y = tcon_disj k /\ x IN IMAGE k UNIV)
End

Definition gcon_sub2_def:
  gcon_sub2 = inv_image gcon_sub SND
End

Definition tcon_sub4_def:
  tcon_sub4 = inv_image tcon_sub (\(TG,G,tG,c). c)
End

Theorem gcon_sub_wf:
  WF gcon_sub
Proof
rw[relationTheory.WF_EQ_INDUCTION_THM] >>
MATCH_MP_TAC (DB.fetch "graph3_4" "gcon_induction") >>
rpt strip_tac >>
rw[gcon_sub_def, DB.fetch "graph3_4" "gcon_distinct"]
QED

Theorem tcon_sub_wf:
  WF tcon_sub
Proof
rw[relationTheory.WF_EQ_INDUCTION_THM] >>
MATCH_MP_TAC (DB.fetch "graph3_4" "tcon_induction") >>
rpt strip_tac >>
rw[tcon_sub_def, DB.fetch "graph3_4" "tcon_distinct"]
QED

Theorem gcon_sub2_wf:
  WF gcon_sub2
Proof
  rw[gcon_sub2_def] >> irule relationTheory.WF_inv_image >> rw[gcon_sub_wf]
QED

Theorem tcon_sub4_wf:
  WF tcon_sub4
Proof
  rw[tcon_sub4_def] >> irule relationTheory.WF_inv_image >> rw[tcon_sub_wf]
QED

(* Def 3.39 p65 l3 | deps: Def 2.4, Def 2.6 | proof: book *)
Definition fagt_3_39_def:
  (gcon_sat (G : ('v,'e) graph) (gcon_true : ('v,'e) gcon) <=> wf_graph G) /\
  (gcon_sat G (gcon_atom P C a) <=>
     wf_graph G /\ wf_graph P /\ wf_graph C /\ is_gmor P C a /\
     (!p. gmor_inj P G p ==>
          ?q. gmor_inj C G q /\ gmor_comp P q a = p)) /\
  (gcon_sat G (gcon_neg c) <=> wf_graph G /\ ~gcon_sat G c) /\
  (gcon_sat G (gcon_conj k) <=> wf_graph G /\ (!i. gcon_sat G (k i))) /\
  (gcon_sat G (gcon_disj k) <=> wf_graph G /\ (?i. gcon_sat G (k i)))
Termination
  WF_REL_TAC `gcon_sub2` >>
  rw[gcon_sub2_wf, gcon_sub2_def, relationTheory.inv_image_thm,
     gcon_sub_def] >> metis_tac[]
End

(* aux for 3.39 *)
Definition tcon_sat_def:
  (tcon_sat TG G tG tcon_true <=>
     wf_graph G /\ is_typed_graph TG G tG) /\
  (tcon_sat TG G tG (tcon_atom P tP C tC a) <=>
     wf_graph G /\ wf_graph P /\ wf_graph C /\
     is_typed_graph TG G tG /\ is_typed_graph TG P tP /\
     is_typed_graph TG C tC /\ is_typed_gmor TG P tP C tC a /\
     (!p. is_typed_gmor TG P tP G tG (p : ('v,'v,'e,'e) gmor) /\
          gmor_inj P G (p : ('v,'v,'e,'e) gmor) ==>
          ?q. is_typed_gmor TG C tC G tG (q : ('v,'v,'e,'e) gmor) /\
              gmor_inj C G (q : ('v,'v,'e,'e) gmor) /\
              gmor_comp P (q : ('v,'v,'e,'e) gmor) a =
              (p : ('v,'v,'e,'e) gmor))) /\
  (tcon_sat TG G tG (tcon_neg c) <=>
     wf_graph G /\ is_typed_graph TG G tG /\
     ~tcon_sat TG G tG c) /\
  (tcon_sat TG G tG (tcon_conj k) <=>
     wf_graph G /\ is_typed_graph TG G tG /\
     (!i. tcon_sat TG G tG (k i))) /\
  (tcon_sat TG G tG (tcon_disj k) <=>
     wf_graph G /\ is_typed_graph TG G tG /\
     (?i. tcon_sat TG G tG (k i)))
Termination
  WF_REL_TAC `tcon_sub4` >>
  rw[tcon_sub4_wf, tcon_sub4_def, relationTheory.inv_image_thm,
     tcon_sub_def] >> metis_tac[]
End

(* aux for 3.39 *)
Definition gcon_equiv_def:
  gcon_equiv c c' <=>
    (!G. wf_graph G ==> (gcon_sat G c <=> gcon_sat G c'))
End

Definition tcon_equiv_def:
  tcon_equiv TG c c' <=>
    (!G tG. wf_graph G /\ is_typed_graph TG G tG ==>
             (tcon_sat TG G tG c <=> tcon_sat TG G tG c'))
End
