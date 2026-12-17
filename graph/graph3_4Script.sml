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

(* aux for 3.40-u1 *)
Definition gempty_def:
  gempty = <| V := {} ; E := {} ; s := (\e. ARB) ; t := (\e. ARB) |>
End

Definition gempty_mor_def:
  gempty_mor = <| fV := (\v. ARB) ; fE := (\e. ARB) |>
End

(* Def 3.40-u1 p65 l33 | deps: Def 3.39 | proof: book *)
Definition fagt_3_40_u1_def:
  gcon_pc C = gcon_atom gempty C gempty_mor
End

Definition gcon_false_def:
  gcon_false = gcon_neg gcon_true
End

Definition tcon_pc_def:
  tcon_pc C tC = tcon_atom gempty gempty_mor C tC gempty_mor
End

Definition tcon_false_def:
  tcon_false = tcon_neg tcon_true
End

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_1:
  is_gmor gempty G p ==> p = gempty_mor
Proof
  rw[fagt_2_4_def, gempty_def, gempty_mor_def, gmor_component_equality, FUN_EQ_THM]
QED

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_2:
  wf_graph gempty /\ is_gmor gempty G gempty_mor /\ gmor_inj gempty G gempty_mor
Proof
  rw[fagt_2_1_def, fagt_2_4_def, fagt_2_4_inj_def, gempty_def, gempty_mor_def]
QED

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_3:
  is_gmor gempty G gempty_mor
Proof
  rw[fagt_2_4_def, gempty_def, gempty_mor_def]
QED

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_4:
  wf_graph gempty
Proof
  rw[fagt_2_1_def, gempty_def]
QED

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_5:
  gmor_comp gempty gempty_mor gempty_mor = gempty_mor
Proof
  rw[gmor_comp_def, gempty_def, gempty_mor_def, restrict_def, gmor_component_equality, FUN_EQ_THM]
QED

(* aux for 3.40-u1 *)
Theorem fagt_3_40_u1_aux_6:
  is_typed_graph TG G tG ==>
  is_typed_gmor TG gempty gempty_mor G tG gempty_mor /\
  is_typed_graph TG gempty gempty_mor
Proof
  rw[fagt_2_6_mor_def, fagt_2_6_def, fagt_3_40_u1_aux_3, gempty_def]
QED

(* Def 3.40-u1 p65 l33 | deps: Def 3.39 | proof: own *)
Theorem fagt_3_40_u1:
  (!G. wf_graph G ==> ?!p. is_gmor gempty G p) /\
  (!TG G tG. is_typed_graph TG G tG ==>
     ?!p. is_typed_gmor TG gempty gempty_mor G tG p) /\
  gcon_equiv (gcon_pc gempty) gcon_true /\
  (!TG. tcon_equiv TG (tcon_pc gempty gempty_mor) tcon_true)
Proof
  `wf_graph gempty` by rw[fagt_2_1_def, gempty_def] >>
  `gmor_comp gempty gempty_mor gempty_mor = gempty_mor` by
    rw[gmor_comp_def, gempty_def, gempty_mor_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rpt conj_tac
  >- (rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `gempty_mor` >> simp[fagt_3_40_u1_aux_3])
      >- metis_tac[fagt_3_40_u1_aux_1])
  >- (rpt strip_tac >> simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `gempty_mor` >>
          simp[fagt_2_6_mor_def, fagt_2_6_def, fagt_3_40_u1_aux_3] >> fs[fagt_2_6_def] >>
          simp[gempty_def])
      >- metis_tac[fagt_3_40_u1_aux_1, fagt_2_6_mor_def])
  >- (rw[gcon_equiv_def, fagt_3_40_u1_def, fagt_3_39_def, EQ_IMP_THM] >>
      rpt strip_tac >>
      TRY (simp[fagt_3_40_u1_aux_4] >> NO_TAC) >>
      TRY (simp[fagt_3_40_u1_aux_3] >> NO_TAC) >>
      qexists_tac `gempty_mor` >> conj_tac
      >- simp[fagt_3_40_u1_aux_2]
      >- (`is_gmor gempty G p` by fs[fagt_2_4_inj_def] >>
          imp_res_tac fagt_3_40_u1_aux_1 >> fs[fagt_3_40_u1_aux_5]))
  >- (rpt strip_tac >> rw[tcon_equiv_def, tcon_pc_def, tcon_sat_def, EQ_IMP_THM] >>
      rpt strip_tac >>
      TRY (simp[fagt_3_40_u1_aux_4] >> NO_TAC) >>
      imp_res_tac fagt_3_40_u1_aux_6 >> fs[] >>
      TRY (fs[fagt_2_6_mor_def] >> NO_TAC) >>
      TRY (simp[fagt_2_6_def, fagt_3_40_u1_aux_3] >> NO_TAC) >>
      TRY (metis_tac[fagt_3_40_u1_aux_6] >> NO_TAC) >>
      `p = gempty_mor` by (fs[fagt_2_6_mor_def] >> imp_res_tac fagt_3_40_u1_aux_1) >>
      qexists_tac `gempty_mor` >> rpt conj_tac
      >- metis_tac[fagt_3_40_u1_aux_6]
      >- simp[fagt_3_40_u1_aux_2]
      >- simp[fagt_3_40_u1_aux_5])
QED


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

(* aux for 3.40-c1 *)
Theorem fagt_3_40_u1_aux_7:
  gmor_comp gempty q gempty_mor = gempty_mor
Proof
  rw[gmor_comp_def, gempty_def, gempty_mor_def, restrict_def, gmor_component_equality, FUN_EQ_THM]
QED

(* Def 3.40-u1 p65 l33 | deps: Def 3.39 | proof: own *)
Theorem fagt_3_40_u1_sat:
  (!G C. wf_graph C ==>
     (gcon_sat G (gcon_pc C) <=> wf_graph G /\ ?q. gmor_inj C G q)) /\
  (!TG G tG C tC. is_typed_graph TG C tC /\ wf_graph C ==>
     (tcon_sat TG G tG (tcon_pc C tC) <=>
      wf_graph G /\ is_typed_graph TG G tG /\
      ?q. is_typed_gmor TG C tC G tG q /\ gmor_inj C G q))
Proof
  conj_tac
  >- (rw[fagt_3_40_u1_def, fagt_3_39_def, fagt_3_40_u1_aux_4, fagt_3_40_u1_aux_3, EQ_IMP_THM]
      >- (first_x_assum (qspec_then `gempty_mor` mp_tac) >>
          simp[fagt_3_40_u1_aux_2] >> metis_tac[])
      >- (`p = gempty_mor` by metis_tac[fagt_2_4_inj_def, fagt_3_40_u1_aux_1] >>
          qexists_tac `q` >> simp[fagt_3_40_u1_aux_7]))
  >- (rpt strip_tac >> simp[tcon_pc_def, tcon_sat_def, fagt_3_40_u1_aux_4] >>
      eq_tac
      >- (strip_tac >>
          first_x_assum (qspec_then `gempty_mor` mp_tac) >>
          imp_res_tac fagt_3_40_u1_aux_6 >> simp[fagt_3_40_u1_aux_2] >>
          strip_tac >> asm_simp_tac bool_ss [] >> metis_tac[])
      >- (strip_tac >> `is_typed_gmor TG gempty gempty_mor C tC gempty_mor /\
                        is_typed_graph TG gempty gempty_mor` by
            metis_tac[fagt_3_40_u1_aux_6] >>
          asm_simp_tac bool_ss [] >>
          rpt conj_tac >> TRY (simp[fagt_2_6_def, fagt_3_40_u1_aux_3] >> NO_TAC) >>
          TRY (metis_tac[fagt_3_40_u1_aux_6] >> NO_TAC) >>
          rpt strip_tac >>
          qexists_tac `q` >> simp[] >>
          qpat_x_assum `gmor_inj gempty G _` (mp_tac o REWRITE_RULE [fagt_2_4_inj_def]) >>
          strip_tac >> imp_res_tac fagt_3_40_u1_aux_1 >> simp[fagt_3_40_u1_aux_7]))
QED

(* aux for 3.41-c2 *)
Definition g42_P_def:
  g42_P = <| V := {0n; 1n}; E := ({} : num set); s := (\e. ARB : num); t := (\e. ARB : num) |>
End

Definition g42_C_def:
  g42_C = <| V := {0n}; E := ({} : num set); s := \e. ARB; t := \e. ARB |>
End

Definition g42_a_def:
  g42_a = <| fV := (\v. if v IN {0n; 1n} then 0n else ARB); fE := (\e. ARB) |>
End

(* aux for 3.41-c2 *)
Theorem fagt_3_41_c2_aux_1:
  wf_graph g42_P /\ wf_graph g42_C /\ is_gmor g42_P g42_C g42_a
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g42_P_def, g42_C_def, g42_a_def] >> rw[]
QED

(* aux for 3.41-c2 *)
Theorem fagt_3_41_c2_aux_P:
  0n IN g42_P.V /\ 1n IN g42_P.V
Proof
  EVAL_TAC
QED

(* aux for 3.41-c2 *)
Theorem fagt_3_41_c2_aux_2:
  wf_graph (G : (num,num) graph) ==>
  ((!p. gmor_inj g42_P G p ==>
        ?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p) <=>
   (!x y. x IN G.V /\ y IN G.V ==> x = y))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> CCONTR_TAC >>
      first_x_assum (qspec_then
        `<| fV := (\v. if v = 0 then x else if v = 1 then y else ARB);
            fE := (\e. ARB) |>` mp_tac) >>
      impl_tac
      >- (rw[fagt_2_4_inj_def, fagt_2_4_def, g42_P_def] >> rw[] >> fs[])
      >- (strip_tac >>
          fs[gmor_comp_def, restrict_def, g42_P_def, g42_a_def,
             gmor_component_equality, FUN_EQ_THM] >>
          first_assum (qspec_then `0` mp_tac) >>
          first_x_assum (qspec_then `1` mp_tac) >> simp[]))
  >- (rpt strip_tac >>
      qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def]) >>
      strip_assume_tac fagt_3_41_c2_aux_P >>
      `p.fV 0 IN G.V` by metis_tac[] >>
      `p.fV 1 IN G.V` by metis_tac[] >>
      `p.fV 0 = p.fV 1` by metis_tac[] >>
      `0n = 1n` by metis_tac[] >>
      fs[])
QED

(* Claim 3.41-c2 p66 l22 | deps: Def 3.39, Claim 3.41-c8 | proof: book *)
Theorem fagt_3_41_c2:
  wf_graph g42_P /\ wf_graph g42_C /\ is_gmor g42_P g42_C g42_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
     FINITE G.V /\ CARD G.V <= 1)
Proof
  strip_assume_tac fagt_3_41_c2_aux_1 >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >>
  simp[fagt_3_39_def] >>
  mp_tac fagt_3_41_c2_aux_2 >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => REWRITE_TAC [th]) >>
  eq_tac
  >- (strip_tac >>
      Cases_on `G.V = {}` >- simp[] >>
      `?x. x IN G.V` by metis_tac[pred_setTheory.MEMBER_NOT_EMPTY] >>
      `G.V = {x}` by (simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
      simp[])
  >- (rpt strip_tac >> CCONTR_TAC >>
      `{x; y} SUBSET G.V` by simp[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_INSERT] >>
      `CARD {x; y} <= CARD G.V` by metis_tac[pred_setTheory.CARD_SUBSET] >>
      `CARD {x; y} = 2` by simp[pred_setTheory.CARD_INSERT] >>
      fs[])
QED
