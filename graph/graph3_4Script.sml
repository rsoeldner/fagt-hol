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

Datatype:
  acon =
      acon_true
    | acon_atom ('i set) (('a,'b) graph) (('a,'a,'b,'b) gmor)
                ('i -> ('a,'b) graph)
                ('i -> ('a,'a,'b,'b) gmor)
    | acon_neg acon
    | acon_conj ('i set) ('i -> acon)
    | acon_disj ('i set) ('i -> acon)
End

Datatype:
  tacon =
      tacon_true
    | tacon_atom ('i set) (('a,'b) graph) (('a,'c,'b,'d) gmor)
                 (('a,'a,'b,'b) gmor)
                 ('i -> ('a,'b) graph)
                 ('i -> ('a,'c,'b,'d) gmor)
                 ('i -> ('a,'a,'b,'b) gmor)
    | tacon_neg tacon
    | tacon_conj ('i set) ('i -> tacon)
    | tacon_disj ('i set) ('i -> tacon)
End

(* aux for 3.45 *)
Definition acon_sub_def:
  acon_sub x y <=>
    (?c. y = acon_neg c /\ x = c) \/
    (?I k. y = acon_conj I k /\ x IN IMAGE k UNIV) \/
    (?I k. y = acon_disj I k /\ x IN IMAGE k UNIV)
End

Definition tacon_sub_def:
  tacon_sub x y <=>
    (?c. y = tacon_neg c /\ x = c) \/
    (?I k. y = tacon_conj I k /\ x IN IMAGE k UNIV) \/
    (?I k. y = tacon_disj I k /\ x IN IMAGE k UNIV)
End

Definition acon_sat_rel_def:
  acon_sat_rel = inv_image acon_sub (\(L,G,m,c). c)
End

Definition tacon_sat_rel_def:
  tacon_sat_rel = inv_image tacon_sub (\(TG,L,tL,G,tG,m,c). c)
End

Theorem acon_sub_wf:
  WF acon_sub
Proof
  rw[relationTheory.WF_EQ_INDUCTION_THM] >>
  MATCH_MP_TAC (DB.fetch "graph3_4" "acon_induction") >>
  rpt strip_tac >>
  rw[acon_sub_def, DB.fetch "graph3_4" "acon_distinct"]
QED

Theorem tacon_sub_wf:
  WF tacon_sub
Proof
  rw[relationTheory.WF_EQ_INDUCTION_THM] >>
  MATCH_MP_TAC (DB.fetch "graph3_4" "tacon_induction") >>
  rpt strip_tac >>
  rw[tacon_sub_def, DB.fetch "graph3_4" "tacon_distinct"]
QED

Theorem acon_sat_rel_wf:
  WF acon_sat_rel
Proof
  rw[acon_sat_rel_def] >> irule relationTheory.WF_inv_image >>
  rw[acon_sub_wf]
QED

Theorem tacon_sat_rel_wf:
  WF tacon_sat_rel
Proof
  rw[tacon_sat_rel_def] >> irule relationTheory.WF_inv_image >>
  rw[tacon_sub_wf]
QED

(* Def 3.45 p67 l31 | deps: Def 2.4, Def 2.6 | proof: book *)
Definition fagt_3_45_def:
  (acon_sat (L : ('v,'e) graph) (G : ('v,'e) graph)
            (m : ('v,'v,'e,'e) gmor)
            (acon_true : ('v,'e,'i) acon) <=>
     wf_graph L /\ wf_graph G /\ is_gmor L G m) /\
  (acon_sat L G m (acon_atom I X x Cf xif) <=>
     wf_graph L /\ wf_graph G /\ is_gmor L G m /\
     wf_graph X /\ is_gmor L X x /\
     (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
     (!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
          ?i q. i IN I /\ gmor_inj (Cf i) G q /\
                gmor_comp X q (xif i) = p)) /\
  (acon_sat L G m (acon_neg c) <=>
     wf_graph L /\ wf_graph G /\ is_gmor L G m /\
     ~acon_sat L G m c) /\
  (acon_sat L G m (acon_conj I k) <=>
     wf_graph L /\ wf_graph G /\ is_gmor L G m /\
     (!i. i IN I ==> acon_sat L G m (k i))) /\
  (acon_sat L G m (acon_disj I k) <=>
     wf_graph L /\ wf_graph G /\ is_gmor L G m /\
     (?i. i IN I /\ acon_sat L G m (k i)))
Termination
  WF_REL_TAC `acon_sat_rel` >>
  rw[acon_sat_rel_wf, acon_sat_rel_def, relationTheory.inv_image_thm,
     acon_sub_def] >> metis_tac[]
End

(* aux for 3.45 *)
Definition tacon_sat_def:
  (tacon_sat TG L tL G tG m tacon_true <=>
     wf_graph L /\ wf_graph G /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_gmor TG L tL G tG m) /\
  (tacon_sat TG L tL G tG m (tacon_atom I X tX x Cf tCf xif) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_graph TG X tX /\
     is_typed_gmor TG L tL G tG m /\
     is_typed_gmor TG L tL X tX (x : ('v,'v,'e,'e) gmor) /\
     (!i. i IN I ==> wf_graph (Cf i) /\
          is_typed_graph TG (Cf i) (tCf i) /\
          is_typed_gmor TG X tX (Cf i) (tCf i) (xif i)) /\
     (!p. is_typed_gmor TG X tX G tG (p : ('v,'v,'e,'e) gmor) /\
          gmor_inj X G (p : ('v,'v,'e,'e) gmor) /\
          gmor_comp L (p : ('v,'v,'e,'e) gmor)
                   (x : ('v,'v,'e,'e) gmor) = m ==>
          ?i q. i IN I /\
                is_typed_gmor TG (Cf i) (tCf i) G tG
                 (q : ('v,'v,'e,'e) gmor) /\
                gmor_inj (Cf i) G (q : ('v,'v,'e,'e) gmor) /\
                gmor_comp X (q : ('v,'v,'e,'e) gmor) (xif i) =
                (p : ('v,'v,'e,'e) gmor))) /\
  (tacon_sat TG L tL G tG m (tacon_neg c) <=>
     wf_graph L /\ wf_graph G /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_gmor TG L tL G tG m /\
     ~tacon_sat TG L tL G tG m c) /\
  (tacon_sat TG L tL G tG m (tacon_conj I k) <=>
     wf_graph L /\ wf_graph G /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_gmor TG L tL G tG m /\
     (!i. i IN I ==> tacon_sat TG L tL G tG m (k i))) /\
  (tacon_sat TG L tL G tG m (tacon_disj I k) <=>
     wf_graph L /\ wf_graph G /\
     is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
     is_typed_gmor TG L tL G tG m /\
     (?i. i IN I /\ tacon_sat TG L tL G tG m (k i)))
Termination
  WF_REL_TAC `tacon_sat_rel` >>
  rw[tacon_sat_rel_wf, tacon_sat_rel_def, relationTheory.inv_image_thm,
     tacon_sub_def] >> metis_tac[]
End

(* aux for 3.45 *)
Definition acon_equiv_def:
  acon_equiv L acc acc' <=>
    (!G m. wf_graph L /\ wf_graph G /\ is_gmor L G m ==>
           (acon_sat L G m acc <=> acon_sat L G m acc'))
End

Definition tacon_equiv_def:
  tacon_equiv TG L tL acc acc' <=>
    (!G tG m. wf_graph L /\ wf_graph G /\
              is_typed_graph TG L tL /\ is_typed_graph TG G tG /\
              is_typed_gmor TG L tL G tG m ==>
              (tacon_sat TG L tL G tG m acc <=>
               tacon_sat TG L tL G tG m acc'))
End

Definition acon_false_def:
  acon_false = acon_neg acon_true
End

Definition tacon_false_def:
  tacon_false = tacon_neg tacon_true
End
