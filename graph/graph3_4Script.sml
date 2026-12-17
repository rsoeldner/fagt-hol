Theory graph3_4

Ancestors graph2_1 graph2_2 graph3_2 relation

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


(* aux for 3.41-c1 *)
Definition g41_P_def:
  g41_P = <| V := {0n}; E := EMPTY; s := \e. ARB; t := \e. ARB |>
End

Definition g41_tP_def:
  g41_tP = <| fV := \v. if v = 0 then 2 else ARB; fE := \e. ARB |>
End

Definition g41_C_def:
  g41_C = <|
    V := {0n; 1n; 2n} ;
    E := {0n; 1n} ;
    s := \e. if e = 0 then 1 else if e = 1 then 1 else ARB ;
    t := \e. if e = 0 then 0 else if e = 1 then 2 else ARB |>
End

Definition g41_tC_def:
  g41_tC = <|
    fV := \v. if v = 0 then 0 else if v = 1 then 1 else
              if v = 2 then 2 else ARB ;
    fE := \e. if e = 0 then 6 else if e = 1 then 7 else ARB |>
End

Definition g41_a_def:
  g41_a = <| fV := \v. if v = 0 then 2 else ARB; fE := \e. ARB |>
End

(* aux for 3.41-c1 *)
Theorem fagt_3_41_c1_sf_table:
  sf_TG.V = {0n; 1n; 2n; 3n} /\
  sf_TG.s 0 = 0 /\ sf_TG.s 1 = 0 /\ sf_TG.s 2 = 0 /\ sf_TG.s 3 = 0 /\
  sf_TG.s 4 = 0 /\ sf_TG.s 5 = 3 /\ sf_TG.s 6 = 1 /\ sf_TG.s 7 = 1 /\
  sf_TG.t 0 = 0 /\ sf_TG.t 1 = 0 /\ sf_TG.t 2 = 0 /\ sf_TG.t 3 = 0 /\
  sf_TG.t 4 = 3 /\ sf_TG.t 5 = 2 /\ sf_TG.t 6 = 0 /\ sf_TG.t 7 = 2 /\
  sf_TG.E = {0n; 1n; 2n; 3n; 4n; 5n; 6n; 7n}
Proof
  EVAL_TAC
QED

(* aux for 3.41-c1 *)
Theorem fagt_3_41_c1_aux_6a0:
  !n. n IN sf_TG.E /\ sf_TG.s n = 1 /\ sf_TG.t n = 0 ==> n = 6
Proof
  rpt strip_tac >>
  fs[fagt_3_41_c1_sf_table, pred_setTheory.IN_INSERT,
     pred_setTheory.NOT_IN_EMPTY] >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >>
  fs[fagt_3_41_c1_sf_table]
QED

Theorem fagt_3_41_c1_aux_6b0:
  !n. n IN sf_TG.E /\ sf_TG.s n = 1 /\ sf_TG.t n = 2 ==> n = 7
Proof
  rpt strip_tac >>
  fs[fagt_3_41_c1_sf_table, pred_setTheory.IN_INSERT,
     pred_setTheory.NOT_IN_EMPTY] >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >>
  fs[fagt_3_41_c1_sf_table]
QED

(* aux for 3.41-c1 *)
Theorem fagt_3_41_c1_aux_1:
  wf_graph g41_P /\ wf_graph g41_C /\
  is_typed_graph sf_TG g41_P g41_tP /\
  is_typed_graph sf_TG g41_C g41_tC /\
  is_typed_gmor sf_TG g41_P g41_tP g41_C g41_tC g41_a
Proof
PURE_REWRITE_TAC[fagt_2_1_def, fagt_2_6_def, fagt_2_6_mor_def,
  fagt_2_4_def, sf_TG_def, g41_P_def, g41_tP_def, g41_C_def,
  g41_tC_def, g41_a_def] >>
SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
rpt strip_tac >> rw[]
QED

Theorem fagt_3_41_c1_aux_2:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (p : (num,num,num,num) gmor).
    is_typed_gmor sf_TG g41_P g41_tP G tG p /\
    gmor_inj g41_P G p ==>
    p.fV 0 IN G.V /\ tG.fV (p.fV 0) = 2 /\
    p = <| fV := (\v. if v = 0 then p.fV 0 else ARB) ; fE := (\e. ARB) |>
Proof
rw[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_4_inj_def,
   g41_P_def, g41_tP_def, gmor_component_equality, FUN_EQ_THM] >>
rw[]
QED

Theorem fagt_3_41_c1_aux_3:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor) r'.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ tG.fV r' = 2 ==>
    is_typed_gmor sf_TG (g41_P : (num,num) graph) g41_tP G tG
      <| fV := (\v. if v = 0 then r' else ARB) ; fE := (\e. ARB) |> /\
    gmor_inj (g41_P : (num,num) graph) G
      <| fV := (\v. if v = 0 then r' else ARB) ; fE := (\e. ARB) |>
Proof
PURE_REWRITE_TAC[fagt_2_1_def, fagt_2_6_def, fagt_2_6_mor_def,
  fagt_2_4_def, fagt_2_4_inj_def, sf_TG_def, g41_P_def, g41_tP_def] >>
SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
rpt strip_tac >> rw[]
QED

Theorem fagt_3_41_c1_aux_4:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (q : (num,num,num,num) gmor).
    is_typed_gmor sf_TG g41_C g41_tC G tG q /\
    gmor_inj g41_C G q ==>
    q.fV 2 IN G.V /\ tG.fV (q.fV 2) = 2 /\
    q.fV 1 IN G.V /\ tG.fV (q.fV 1) = 1 /\
    q.fV 0 IN G.V /\ tG.fV (q.fV 0) = 0 /\
    q.fE 0 IN G.E /\ q.fE 1 IN G.E /\
    G.s (q.fE 0) = q.fV 1 /\ G.t (q.fE 0) = q.fV 0 /\
    G.s (q.fE 1) = q.fV 1 /\ G.t (q.fE 1) = q.fV 2
Proof
rpt strip_tac >>
fs[fagt_2_6_mor_def, fagt_2_4_def, g41_C_def, g41_tC_def] >>
qpat_x_assum `∀e. e = 0 ∨ e = 1 ⇒ q.fV (if e = 0 then 0 else 2) = G.t (q.fE e)`
  (fn th => assume_tac (Q.SPEC `0` th) >> assume_tac (Q.SPEC `1` th)) >>
rw[]
QED

Theorem fagt_3_41_c1_aux_5:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (q : (num,num,num,num) gmor).
    is_typed_gmor sf_TG g41_C g41_tC G tG q /\
    gmor_inj g41_C G q ==>
    q = <|
      fV := (\v. if v = 0 then q.fV 0 else if v = 1 then q.fV 1 else
                  if v = 2 then q.fV 2 else ARB) ;
      fE := (\e. if e = 0 then q.fE 0 else if e = 1 then q.fE 1 else ARB) |>
Proof
rpt strip_tac >>
fs[fagt_2_6_mor_def, fagt_2_4_def, g41_C_def, gmor_component_equality, FUN_EQ_THM] >>
rw[]
QED

Theorem fagt_3_41_c1_aux_6:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   r' t' p' e1 e2.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ t' IN G.V /\ p' IN G.V /\
    tG.fV r' = 2 /\ tG.fV t' = 1 /\ tG.fV p' = 0 /\
    e1 IN G.E /\ e2 IN G.E /\
    G.s e1 = t' /\ G.t e1 = p' /\
    G.s e2 = t' /\ G.t e2 = r' ==>
    is_typed_gmor sf_TG g41_C g41_tC G tG
      <| fV := (\v. if v = 0 then p' else if v = 1 then t' else
                    if v = 2 then r' else ARB) ;
         fE := (\e. if e = 0 then e1 else if e = 1 then e2 else ARB) |> /\
    gmor_inj g41_C G
      <| fV := (\v. if v = 0 then p' else if v = 1 then t' else
                    if v = 2 then r' else ARB) ;
         fE := (\e. if e = 0 then e1 else if e = 1 then e2 else ARB) |>
Proof
rpt strip_tac >>
`tG.fV (G.s e1) = 1` by fs[] >>
`tG.fV (G.t e1) = 0` by fs[] >>
`tG.fV (G.s e2) = 1` by fs[] >>
`tG.fV (G.t e2) = 2` by fs[] >>
`tG.fE e1 = 6` by (
  qpat_x_assum `is_typed_graph sf_TG G tG` mp_tac >>
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def] >>
  SIMP_TAC bool_ss [] >>
  rpt strip_tac >>
  rpt (qpat_x_assum `∀e. e ∈ G.E ⇒ _`
    (fn th => qpat_assum `e1 ∈ G.E`
      (fn h => assume_tac (MP (Q.SPEC `e1` th) h)))) >>
  qspecl_then [`tG.fE e1`] mp_tac fagt_3_41_c1_aux_6a0 >>
  fs[]
) >>
`tG.fE e2 = 7` by (
  qpat_x_assum `is_typed_graph sf_TG G tG` mp_tac >>
  PURE_REWRITE_TAC[fagt_2_6_def, fagt_2_4_def] >>
  SIMP_TAC bool_ss [] >>
  rpt strip_tac >>
  rpt (qpat_x_assum `∀e. e ∈ G.E ⇒ _`
    (fn th => qpat_assum `e2 ∈ G.E`
      (fn h => assume_tac (MP (Q.SPEC `e2` th) h)))) >>
  qspecl_then [`tG.fE e2`] mp_tac fagt_3_41_c1_aux_6b0 >>
  fs[]
) >>
`is_typed_graph sf_TG g41_C g41_tC` by metis_tac[fagt_3_41_c1_aux_1] >>
fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_4_inj_def,
   g41_C_def, g41_tC_def] >>
rw[] >>
rw[fagt_3_41_c1_sf_table, pred_setTheory.IN_INSERT,
   pred_setTheory.NOT_IN_EMPTY] >>
rpt strip_tac >> fs[]
QED

(* aux for 3.41-c1 *)
Theorem fagt_3_41_c1_aux_7a0:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (q : (num,num,num,num) gmor) r'.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ tG.fV r' = 2 /\
    is_typed_gmor sf_TG g41_C g41_tC G tG q /\
    gmor_inj g41_C G q /\
    gmor_comp g41_P q g41_a =
      <| fV := (\v. if v = 0 then r' else ARB) ; fE := (\e. ARB) |>
    ==> q.fV 2 = r'
Proof
rpt strip_tac >>
qspecl_then [`G`,`tG`,`q`] mp_tac fagt_3_41_c1_aux_4 >>
fs[] >>
fs[gmor_comp_def, restrict_def, g41_P_def, g41_a_def,
   gmor_component_equality, FUN_EQ_THM] >>
qpat_x_assum `∀x. _` (fn th => assume_tac (Q.SPEC `0` th)) >>
fs[]
QED

Theorem fagt_3_41_c1_aux_7a:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (q : (num,num,num,num) gmor) r'.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ tG.fV r' = 2 /\
    is_typed_gmor sf_TG g41_C g41_tC G tG q /\
    gmor_inj g41_C G q /\
    gmor_comp g41_P q g41_a =
      <| fV := (\v. if v = 0 then r' else ARB) ; fE := (\e. ARB) |>
    ==> ?e1 e2.
      G.s e1 IN G.V /\ G.t e1 IN G.V /\
      tG.fV (G.s e1) = 1 /\ tG.fV (G.t e1) = 0 /\
      e1 IN G.E /\ e2 IN G.E /\
      G.s e2 = G.s e1 /\ G.t e2 = r'
Proof
rpt strip_tac >>
qspecl_then [`G`,`tG`,`q`] mp_tac fagt_3_41_c1_aux_4 >>
fs[] >>
fs[gmor_comp_def, restrict_def, g41_P_def, g41_a_def,
   gmor_component_equality, FUN_EQ_THM] >>
qpat_x_assum `∀x. _` (fn th => assume_tac (Q.SPEC `0` th)) >>
fs[] >>
rpt strip_tac >>
qexists_tac `q.fE 0` >>
qexists_tac `q.fE 1` >>
fs[]
QED

Theorem fagt_3_41_c1_aux_7b:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (p : (num,num,num,num) gmor).
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    is_typed_gmor sf_TG g41_P g41_tP G tG p /\
    gmor_inj g41_P G p /\
    (!r'. r' IN G.V /\ tG.fV r' = 2 ==>
          ?t' p' e1 e2.
            t' IN G.V /\ p' IN G.V /\
            tG.fV t' = 1 /\ tG.fV p' = 0 /\
            e1 IN G.E /\ e2 IN G.E /\
            G.s e1 = t' /\ G.t e1 = p' /\
            G.s e2 = t' /\ G.t e2 = r')
    ==> ?q. is_typed_gmor sf_TG g41_C g41_tC G tG q /\
            gmor_inj g41_C G q /\
            gmor_comp g41_P q g41_a = p
Proof
rpt strip_tac >>
qspecl_then [`G`,`tG`,`p`] mp_tac fagt_3_41_c1_aux_2 >>
fs[] >>
rpt strip_tac >>
res_tac >>
qexists_tac `<| fV := (\v. if v = 0 then G.t e1 else if v = 1 then G.s e1 else if v = 2 then p.fV 0 else ARB) ; fE := (\e. if e = 0 then e1 else if e = 1 then e2 else ARB) |>` >>
qspecl_then [`G`,`tG`,`p.fV 0`,`G.s e1`,`G.t e1`,`e1`,`e2`] mp_tac fagt_3_41_c1_aux_6 >>
fs[] >>
rpt strip_tac >>
rw[gmor_comp_def, restrict_def, g41_P_def, g41_a_def,
   gmor_component_equality, FUN_EQ_THM] >>
fs[] >>
qpat_x_assum `p = _` SUBST_ALL_TAC >>
fs[]
QED

(* aux for 3.41-c1 *)
Theorem fagt_3_41_c1_sf_S_table:
  sf_S.V = {0n; 1n; 2n; 3n} /\
  sf_S.E = {0n; 1n; 2n; 3n; 4n; 5n} /\
  sf_S.s 0 = 0 /\ sf_S.s 1 = 0 /\ sf_S.s 2 = 1 /\ sf_S.s 3 = 1 /\
  sf_S.s 4 = 2 /\ sf_S.s 5 = 2 /\
  sf_S.t 0 = 0 /\ sf_S.t 1 = 0 /\ sf_S.t 2 = 1 /\ sf_S.t 3 = 1 /\
  sf_S.t 4 = 0 /\ sf_S.t 5 = 3 /\
  sf_tS.fV 0 = 0 /\ sf_tS.fV 1 = 0 /\ sf_tS.fV 2 = 1 /\ sf_tS.fV 3 = 2
Proof
  EVAL_TAC
QED

Theorem fagt_3_41_c1_aux_7c:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor) r'.
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    r' IN G.V /\ tG.fV r' = 2 /\
    (!(p : (num,num,num,num) gmor).
       is_typed_gmor sf_TG g41_P g41_tP G tG p /\
       gmor_inj g41_P G p ==>
       (?q. is_typed_gmor sf_TG g41_C g41_tC G tG q /\
            gmor_inj g41_C G q /\
            gmor_comp g41_P q g41_a = p))
    ==> ?e1 e2.
      G.s e1 IN G.V /\ G.t e1 IN G.V /\
      tG.fV (G.s e1) = 1 /\ tG.fV (G.t e1) = 0 /\
      e1 IN G.E /\ e2 IN G.E /\
      G.s e2 = G.s e1 /\ G.t e2 = r'
Proof
rpt strip_tac >>
qspecl_then [`G`,`tG`,`r'`] mp_tac fagt_3_41_c1_aux_3 >>
fs[] >> rpt strip_tac >>
pop_assum (fn h2 => pop_assum (fn h1 => pop_assum (fn th =>
  assume_tac (MP (SPEC (last (snd (strip_comb (concl h1)))) th)
                 (CONJ h1 h2))))) >>
pop_assum strip_assume_tac >>
metis_tac[fagt_3_41_c1_aux_7a]
QED

Theorem fagt_3_41_c1_aux_7d:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor)
   (p : (num,num,num,num) gmor).
    wf_graph G /\ is_typed_graph sf_TG G tG /\
    is_typed_gmor sf_TG g41_P g41_tP G tG p /\
    gmor_inj g41_P G p /\
    (!r'. r' IN G.V /\ tG.fV r' = 2 ==>
      ?e1 e2.
        G.s e1 IN G.V /\ G.t e1 IN G.V /\
        tG.fV (G.s e1) = 1 /\ tG.fV (G.t e1) = 0 /\
        e1 IN G.E /\ e2 IN G.E /\
        G.s e2 = G.s e1 /\ G.t e2 = r')
    ==> ?q. is_typed_gmor sf_TG g41_C g41_tC G tG q /\
            gmor_inj g41_C G q /\
            gmor_comp g41_P q g41_a = p
Proof
rpt strip_tac >>
qspecl_then [`G`,`tG`,`p`] mp_tac fagt_3_41_c1_aux_2 >>
fs[] >>
rpt strip_tac >>
res_tac >>
qexists_tac `<| fV := (\v. if v = 0 then G.t e1 else if v = 1 then G.s e1 else if v = 2 then p.fV 0 else ARB) ; fE := (\e. if e = 0 then e1 else if e = 1 then e2 else ARB) |>` >>
qspecl_then [`G`,`tG`,`p.fV 0`,`G.s e1`,`G.t e1`,`e1`,`e2`] mp_tac fagt_3_41_c1_aux_6 >>
fs[] >>
rpt strip_tac >>
rw[gmor_comp_def, restrict_def, g41_P_def, g41_a_def,
   gmor_component_equality, FUN_EQ_THM] >>
fs[] >>
qpat_x_assum `p = _` SUBST_ALL_TAC >>
fs[]
QED

Theorem fagt_3_41_c1_aux_7:
  !(G : (num,num) graph) (tG : (num,num,num,num) gmor).
     wf_graph G /\ is_typed_graph sf_TG G tG ==>
     (tcon_sat sf_TG G tG
        (tcon_atom g41_P g41_tP g41_C g41_tC g41_a) <=>
      (!r'. r' IN G.V /\ tG.fV r' = 2 ==>
         (?t' p' e1 e2.
            t' IN G.V /\ p' IN G.V /\
            tG.fV t' = 1 /\ tG.fV p' = 0 /\
            e1 IN G.E /\ e2 IN G.E /\
            G.s e1 = t' /\ G.t e1 = p' /\
            G.s e2 = t' /\ G.t e2 = r')))
Proof
rpt strip_tac >>
PURE_REWRITE_TAC[tcon_sat_def] >>
fs[fagt_3_41_c1_aux_1] >>
rw[EQ_IMP_THM]
>- (qspecl_then [`G`,`tG`,`r'`] mp_tac fagt_3_41_c1_aux_7c >> fs[])
>- (qspecl_then [`G`,`tG`,`p`] mp_tac fagt_3_41_c1_aux_7d >> fs[])
QED

Theorem fagt_3_41_c1_aux_8node:
  !r'. r' IN sf_S.V /\ sf_tS.fV r' = 2 ==>
      ?e1 e2.
        sf_S.s e1 IN sf_S.V /\ sf_S.t e1 IN sf_S.V /\
        sf_tS.fV (sf_S.s e1) = 1 /\ sf_tS.fV (sf_S.t e1) = 0 /\
        e1 IN sf_S.E /\ e2 IN sf_S.E /\
        sf_S.s e2 = sf_S.s e1 /\ sf_S.t e2 = r'
Proof
rpt strip_tac >>
fs[fagt_3_41_c1_sf_S_table, pred_setTheory.IN_INSERT,
   pred_setTheory.NOT_IN_EMPTY] >>
gvs[fagt_3_41_c1_sf_S_table] >>
qexistsl_tac [`4`,`5`] >>
simp[fagt_3_41_c1_sf_S_table]
QED

Theorem fagt_3_41_c1_aux_8:
  tcon_sat sf_TG sf_S sf_tS
    (tcon_atom g41_P g41_tP g41_C g41_tC g41_a)
Proof
qspecl_then [`sf_S`,`sf_tS`] mp_tac fagt_3_41_c1_aux_7 >>
impl_tac >- simp[fagt_3_10_c1_aux_8, fagt_3_10_c1_aux_3] >>
disch_then (fn th => irule (snd (EQ_IMP_RULE th))) >>
rpt strip_tac >>
drule_all fagt_3_41_c1_aux_8node >> strip_tac >>
qexistsl_tac [`sf_S.s e1`,`sf_S.t e1`,`e1`,`e2`] >>
fs[]
QED

(* Claim 3.41-c1 p66 l3 | deps: Def 3.39, Ex 3.6 | proof: book *)
Theorem fagt_3_41_c1:
  wf_graph g41_P /\ wf_graph g41_C /\
  is_typed_graph sf_TG g41_P g41_tP /\
  is_typed_graph sf_TG g41_C g41_tC /\
  is_typed_gmor sf_TG g41_P g41_tP g41_C g41_tC g41_a /\
  (!(G : (num,num) graph) (tG : (num,num,num,num) gmor).
     wf_graph G /\ is_typed_graph sf_TG G tG ==>
     (tcon_sat sf_TG G tG
        (tcon_atom g41_P g41_tP g41_C g41_tC g41_a) <=>
      (!r'. r' IN G.V /\ tG.fV r' = 2 ==>
         (?t' p' e1 e2.
            t' IN G.V /\ p' IN G.V /\
            tG.fV t' = 1 /\ tG.fV p' = 0 /\
            e1 IN G.E /\ e2 IN G.E /\
            G.s e1 = t' /\ G.t e1 = p' /\
            G.s e2 = t' /\ G.t e2 = r')))) /\
  tcon_sat sf_TG sf_S sf_tS
    (tcon_atom g41_P g41_tP g41_C g41_tC g41_a)
Proof
  strip_assume_tac fagt_3_41_c1_aux_1 >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> drule_all fagt_3_41_c1_aux_7 >> simp[])
  >- ACCEPT_TAC fagt_3_41_c1_aux_8
QED

(* aux for 3.46-c1 *)
Theorem fagt_3_46_c1_aux_1:
  is_gmor X C f /\ gmor_inj C G q /\ gmor_inj X G (gmor_comp X q f) ==>
  gmor_inj X C f
Proof
  rw[fagt_2_4_inj_def] >>
  fs[fagt_2_4_inj_def, gmor_comp_def, restrict_def] >>
  metis_tac[]
QED

(* aux for 3.46-c1: the atomic case *)
Theorem fagt_3_46_c1_aux_2:
  wf_graph L /\ wf_graph X /\ is_gmor L X x /\
  (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
  wf_graph G /\ is_gmor L G m ==>
  (acon_sat L G m (acon_atom I X x Cf xif) <=>
   acon_sat L G m (acon_atom {i | i IN I /\ gmor_inj X (Cf i) (xif i)} X x Cf xif))
Proof
  strip_tac >> simp[fagt_3_45_def] >> eq_tac >> rpt strip_tac >> fs[] >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl_tac [`i`,`q`] >> simp[] >>
  metis_tac[fagt_3_46_c1_aux_1]
QED

(* aux for 3.46-c1: keep only injective second components *)
Definition acon_inj_def:
  (acon_inj acon_true = acon_true) /\
  (acon_inj (acon_atom I X x Cf xif) =
     acon_atom {i | i IN I /\ gmor_inj X (Cf i) (xif i)} X x Cf xif) /\
  (acon_inj (acon_neg c) = acon_neg (acon_inj c)) /\
  (acon_inj (acon_conj I k) = acon_conj I (\i. acon_inj (k i))) /\
  (acon_inj (acon_disj I k) = acon_disj I (\i. acon_inj (k i)))
Termination
  WF_REL_TAC `acon_sub` >> rw[acon_sub_wf, acon_sub_def] >> metis_tac[]
End

(* aux for 3.46-c1: well-formed atoms *)
Definition acon_wfc_def:
  (acon_wfc L acon_true <=> T) /\
  (acon_wfc L (acon_atom I X x Cf xif) <=>
     wf_graph X /\ is_gmor L X x /\
     (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i))) /\
  (acon_wfc L (acon_neg c) <=> acon_wfc L c) /\
  (acon_wfc L (acon_conj I k) <=> (!i. i IN I ==> acon_wfc L (k i))) /\
  (acon_wfc L (acon_disj I k) <=> (!i. i IN I ==> acon_wfc L (k i)))
Termination
  WF_REL_TAC `inv_image acon_sub SND` >>
  rw[relationTheory.WF_inv_image, acon_sub_wf, relationTheory.inv_image_thm,
     acon_sub_def] >> metis_tac[]
End

(* aux for 3.46-c1: all atoms have injective second components *)
Definition acon_injective_def:
  (acon_injective acon_true <=> T) /\
  (acon_injective (acon_atom I X x Cf xif) <=>
     (!i. i IN I ==> gmor_inj X (Cf i) (xif i))) /\
  (acon_injective (acon_neg c) <=> acon_injective c) /\
  (acon_injective (acon_conj I k) <=> (!i. i IN I ==> acon_injective (k i))) /\
  (acon_injective (acon_disj I k) <=> (!i. i IN I ==> acon_injective (k i)))
Termination
  WF_REL_TAC `acon_sub` >> rw[acon_sub_wf, acon_sub_def] >> metis_tac[]
End

(* Claim 3.46-c1 p68 l11 | deps: Def 3.45 | proof: own *)
Theorem fagt_3_46_c1:
  (wf_graph L /\ wf_graph X /\ is_gmor L X x /\
   (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
   wf_graph G /\ is_gmor L G m ==>
   (acon_sat L G m (acon_atom I X x Cf xif) <=>
    acon_sat L G m
      (acon_atom {i | i IN I /\ gmor_inj X (Cf i) (xif i)} X x Cf xif))) /\
  (!c. acon_injective (acon_inj c)) /\
  (!c. acon_wfc L c /\ wf_graph L /\ wf_graph G /\ is_gmor L G m ==>
       (acon_sat L G m c <=> acon_sat L G m (acon_inj c)))
Proof
  rpt conj_tac
  >- (strip_tac >> irule fagt_3_46_c1_aux_2 >> simp[])
  >- (Induct >> simp[acon_inj_def, acon_injective_def])
  >- (Induct >> rpt strip_tac >>
      fs[acon_wfc_def, acon_inj_def, fagt_3_45_def]
      >- (eq_tac >> strip_tac >> gen_tac >> strip_tac >>
          first_x_assum drule_all >> strip_tac >>
          qexistsl_tac [`i`,`q`] >> simp[] >>
          `gmor_inj g G (gmor_comp g q (f1 i))` by metis_tac[] >>
          metis_tac[fagt_3_46_c1_aux_1])
      >- metis_tac[]
      >- (eq_tac >> rw[] >> metis_tac[]))
QED

(* aux for 3.41-c4 *)
Definition g44_P_def:
  g44_P = <| V := {0n}; E := ({} : num set); s := (\e. ARB : num); t := (\e. ARB : num) |>
End
Definition g44_C_def:
  g44_C = <| V := {0n}; E := {0n}; s := (\e. 0n); t := (\e. 0n) |>
End
Definition g44_a_def:
  g44_a = <| fV := (\v. if v = 0n then 0n else ARB); fE := (\e. ARB : num) |>
End
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_1:
  wf_graph g44_P /\ wf_graph g44_C /\ is_gmor g44_P g44_C g44_a
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g44_P_def, g44_C_def, g44_a_def]
QED
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_2:
  g44_C.V = {0n} /\ g44_C.E = {0n} /\ g44_C.s 0 = 0 /\ g44_C.t 0 = 0 /\
  g44_P.V = {0n} /\ g44_P.E = {}
Proof
  EVAL_TAC
QED
(* aux for 3.41-c4 *)
Theorem fagt_3_41_c4_aux_3:
  wf_graph (G : (num,num) graph) /\ x IN G.V /\ e IN G.E /\ G.s e = x /\ G.t e = x ==>
  gmor_inj g44_C G <| fV := (\v. if v = 0n then x else ARB);
                      fE := (\e'. if e' = 0n then e else ARB) |>
Proof
  strip_tac >>
  strip_assume_tac fagt_3_41_c4_aux_2 >>
  rw[fagt_2_4_inj_def, fagt_2_4_def] >> rw[] >> fs[]
QED
(* Claim 3.41-c4 p66 l24 | deps: Def 3.39 | proof: book *)
Theorem fagt_3_41_c4:
  wf_graph g44_P /\ wf_graph g44_C /\ is_gmor g44_P g44_C g44_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (gcon_sat G (gcon_atom g44_P g44_C g44_a) <=>
     !v. v IN G.V ==> ?e. e IN G.E /\ G.s e = v /\ G.t e = v)
Proof
  strip_assume_tac fagt_3_41_c4_aux_1 >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >> simp[fagt_3_39_def] >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      first_x_assum (qspec_then
        `<| fV := (\x. if x = 0n then v else ARB); fE := (\e. ARB) |>` mp_tac) >>
      impl_tac
      >- (rw[fagt_2_4_inj_def, fagt_2_4_def, g44_P_def] >> rw[])
      >- (strip_tac >>
          qpat_x_assum `gmor_comp _ _ _ = _` mp_tac >>
          simp[gmor_comp_def, restrict_def, g44_P_def, g44_a_def,
               gmor_component_equality, FUN_EQ_THM] >>
          disch_then (qspec_then `0` mp_tac) >> simp[] >> strip_tac >>
          qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def]) >>
          qexists_tac `q.fE 0` >>
          `0n IN g44_C.E` by EVAL_TAC >>
          `g44_C.s 0 = 0 /\ g44_C.t 0 = 0` by EVAL_TAC >>
          `!e. e IN g44_C.E ==> q.fE e IN G.E` by metis_tac[] >>
          `!e. e IN g44_C.E ==> q.fV (g44_C.s e) = G.s (q.fE e)` by metis_tac[] >>
          `!e. e IN g44_C.E ==> q.fV (g44_C.t e) = G.t (q.fE e)` by metis_tac[] >>
          first_assum (qspec_then `0` mp_tac) >>
          first_assum (qspec_then `0` mp_tac) >>
          first_assum (qspec_then `0` mp_tac) >>
          asm_rewrite_tac[] >> metis_tac[]))
  >- (strip_tac >> rpt strip_tac >>
      qpat_x_assum `gmor_inj _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def]) >>
      `0n IN g44_P.V` by EVAL_TAC >>
      `p.fV 0 IN G.V` by metis_tac[] >>
      `?e'. e' IN G.E /\ G.s e' = p.fV 0 /\ G.t e' = p.fV 0` by metis_tac[] >>
      pop_assum strip_assume_tac >>
      `g44_C.V = {0n} /\ g44_C.E = {0n} /\ g44_C.s 0 = 0 /\ g44_C.t 0 = 0` by EVAL_TAC >>
      `g44_P.V = {0n} /\ g44_P.E = {}` by EVAL_TAC >>
      qexists_tac `<| fV := (\x. if x = 0n then p.fV 0 else ARB); fE := (\e. if e = 0n then e' else ARB) |>` >>
      conj_tac
      >- (irule fagt_3_41_c4_aux_3 >> rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (REWRITE_TAC[gmor_comp_def, gmor_component_equality] >>
          conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
          REWRITE_TAC[restrict_def] >> BETA_TAC
          >- (Cases_on `n IN g44_P.V`
              >- (`n = 0n` by metis_tac[pred_setTheory.IN_SING] >>
                  pop_assum SUBST_ALL_TAC >>
                  rpt (pop_assum kall_tac) >> simp[g44_a_def, fagt_3_41_c4_aux_2])
              >- (`p.fV n = ARB` by metis_tac[] >> pop_assum (fn h => pop_assum (fn h2 => rpt (pop_assum kall_tac) >> simp[h, h2]))))
          >- (`n NOTIN g44_P.E` by metis_tac[pred_setTheory.NOT_IN_EMPTY] >>
              `p.fE n = ARB` by metis_tac[] >> pop_assum (fn h => pop_assum (fn h2 => rpt (pop_assum kall_tac) >> simp[h, h2])))))
QED

(* Def 3.42-u1 p66 l51 | deps: Def 3.39 | proof: book *)
Definition fagt_3_42_u1_def:
  fagt_3_42_u1 (G : ('v,'e) graph) (P : ('v,'e) graph) (C : ('v,'e) graph)
          (a : ('v,'v,'e,'e) gmor) <=>
    wf_graph G /\ wf_graph P /\ wf_graph C /\ is_gmor P C a /\
    (!p. gmor_inj P G p ==>
         ~(?q. gmor_inj C G q /\ gmor_comp P q a = p))
End

(* Def 3.47 p68 l24 | deps: Def 3.45 | proof: book *)
Definition fagt_3_47_nac_def:
  fagt_3_47_nac (L : ('v,'e) graph) (G : ('v,'e) graph)
                 (m : ('v,'v,'e,'e) gmor) (X : ('v,'e) graph)
                 (x : ('v,'v,'e,'e) gmor) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     ~(?p. gmor_inj X G p /\ gmor_comp L p x = m)
End

(* Def 3.47 p68 l31 | deps: Def 3.45 | proof: book *)
Definition fagt_3_47_def:
  fagt_3_47 (L : ('v,'e) graph) (G : ('v,'e) graph)
                    (m : ('v,'v,'e,'e) gmor) (X : ('v,'e) graph)
                    (x : ('v,'v,'e,'e) gmor) (I : 'i set)
                    (Cf : 'i -> ('v,'e) graph)
                    (xif : 'i -> ('v,'v,'e,'e) gmor) <=>
     wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\
     is_gmor L X x /\
     (!i. i IN I ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) /\
     (!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
          ~(?i q. i IN I /\ gmor_inj (Cf i) G q /\
                  gmor_comp X q (xif i) = p))
End

(* aux for 3.49-c5 *)
Definition g349_D2_def:
  g349_D2 = <| V := {1n;2}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349_E12_def:
  g349_E12 = <| V := {1n;2}; E := {1n}; s := (\e. 1n); t := (\e. 2n) |>
End
Definition g349_B12_def:
  g349_B12 = <| V := {1n;2}; E := {1n;2};
                s := (\e. if e = 1 then 1n else 2);
                t := (\e. if e = 1 then 2n else 1) |>
End
Definition g349_x_def:
  g349_x = <| fV := restrict {1n;2} (\v. v); fE := restrict {} (\e:num. e) |>
End
Definition g349_x1_def:
  g349_x1 = <| fV := restrict {1n;2} (\v. v); fE := restrict {1n} (\e:num. e) |>
End
Theorem fagt_3_49_c5_aux_0:
  g349_D2.V = {1n;2} /\ g349_D2.E = {} /\
  g349_E12.V = {1n;2} /\ g349_E12.E = {1n} /\
  g349_B12.V = {1n;2} /\ g349_B12.E = {1n;2}
Proof
  EVAL_TAC
QED
(* aux for 3.49-c5 *)
Theorem fagt_3_49_c5_aux_1:
  wf_graph g349_D2 /\ wf_graph g349_E12 /\ wf_graph g349_B12 /\
  is_gmor g349_D2 g349_E12 g349_x /\ is_gmor g349_E12 g349_B12 g349_x1
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g349_D2_def, g349_E12_def, g349_B12_def,
     g349_x_def, g349_x1_def, restrict_def] >> rw[] >> fs[]
QED
(* aux for 3.49-c5 *)
Theorem fagt_3_49_c5_aux_2:
  gmor_comp g349_D2 p g349_x = m ==>
  p.fV 1 = m.fV 1 /\ p.fV 2 = m.fV 2
Proof
  rw[] >> simp[gmor_comp_def, restrict_def, g349_D2_def, g349_x_def]
QED
(* Claim 3.49-c5 p69 l28 | deps: Def 3.45 | proof: own *)
Theorem fagt_3_49_c5:
  !G m. wf_graph (G : (num,num) graph) /\ gmor_inj g349_D2 G m ==>
    (acon_sat g349_D2 G m
       (acon_atom {0n} g349_E12 g349_x (\i. g349_B12) (\i. g349_x1)) <=>
     ((?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = m.fV 2) ==>
      (?e. e IN G.E /\ G.s e = m.fV 2 /\ G.t e = m.fV 1)))
Proof
  rpt strip_tac >>
  `m.fV 1 <> m.fV 2` by
    (strip_tac >>
     `!v1 v2. v1 IN g349_D2.V /\ v2 IN g349_D2.V /\ m.fV v1 = m.fV v2 ==> v1 = v2`
       by metis_tac[fagt_2_4_inj_def] >>
     `1n IN g349_D2.V /\ 2n IN g349_D2.V` by
       simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
     first_x_assum (qspecl_then [`1`,`2`] mp_tac) >>
     asm_simp_tac std_ss []) >>
  `is_gmor g349_D2 G m` by fs[fagt_2_4_inj_def] >>
  assume_tac fagt_3_49_c5_aux_1 >>
  simp[fagt_3_45_def] >> eq_tac
  >- (strip_tac >> strip_tac >>
      first_x_assum (qspec_then `<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else m.fV 2);
                                   fE := restrict {1n} (\x. e) |>` mp_tac) >>
      impl_tac
      >- (conj_tac
          >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
              simp_tac std_ss [fagt_3_49_c5_aux_0, g349_E12_def, restrict_def,
                               pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
                               pred_setTheory.NOT_IN_EMPTY] >>
              fs[fagt_2_4_def, fagt_3_49_c5_aux_0] >>
              rpt conj_tac >> rpt strip_tac >> rw[] >> fs[] >>
              metis_tac[fagt_2_4_def, fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT])
          >- (simp[gmor_comp_def, g349_D2_def, g349_x_def, restrict_def, gmor_component_equality,
                   FUN_EQ_THM] >> rw[] >>
                  qpat_x_assum `is_gmor g349_D2 G m` (mp_tac o REWRITE_RULE [fagt_2_4_def, fagt_3_49_c5_aux_0]) >>
                  rw[] >> metis_tac[]))
      >- (strip_tac >>
          qexists_tac `q.fE 2` >>
          `q.fV 1 = m.fV 1 /\ q.fV 2 = m.fV 2` by
            (qpat_x_assum `gmor_comp _ _ _ = _` (fn th =>
               mp_tac (AP_TERM ``\r:(num,num,num,num) gmor. (r.fV 1n, r.fV 2n)`` th)) >>
             simp[gmor_comp_def, restrict_def, g349_E12_def, g349_x1_def,
                  fagt_3_49_c5_aux_0]) >>
          `is_gmor g349_B12 G q` by metis_tac[fagt_2_4_inj_def] >>
          `2n IN g349_B12.E` by simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
          `q.fE 2 IN G.E` by metis_tac[fagt_2_4_def] >>
          `q.fV (g349_B12.s 2) = G.s (q.fE 2)` by metis_tac[fagt_2_4_def] >>
          `q.fV (g349_B12.t 2) = G.t (q.fE 2)` by metis_tac[fagt_2_4_def] >>
          `g349_B12.s 2 = 2n /\ g349_B12.t 2 = 1n` by EVAL_TAC >>
          fs[]))
  >- (strip_tac >> rpt strip_tac >>
      `p.fV 1 = m.fV 1 /\ p.fV 2 = m.fV 2` by metis_tac[fagt_3_49_c5_aux_2] >>
      `is_gmor g349_E12 G p` by metis_tac[fagt_2_4_inj_def] >>
      `1n IN g349_E12.E` by simp_tac std_ss [fagt_3_49_c5_aux_0, pred_setTheory.IN_INSERT] >>
      `p.fE 1 IN G.E /\ p.fV (g349_E12.s 1) = G.s (p.fE 1) /\
       p.fV (g349_E12.t 1) = G.t (p.fE 1)` by metis_tac[fagt_2_4_def] >>
      `g349_E12.s 1 = 1n /\ g349_E12.t 1 = 2n` by EVAL_TAC >>
      `?e'. e' IN G.E /\ G.s e' = m.fV 2 /\ G.t e' = m.fV 1` by
        (first_x_assum irule >> qexists_tac `p.fE 1` >> fs[]) >>
      `p.fE 1 <> e'` by (strip_tac >> fs[]) >>
      qpat_x_assum `gmor_inj g349_E12 G p` (fn th =>
        strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c5_aux_0] th)) >>
      `m.fV 1 IN G.V /\ m.fV 2 IN G.V` by
        (qpat_x_assum `!v. v IN {1n;2} ==> p.fV v IN G.V` (fn th =>
           mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `2` th)) >>
         simp_tac std_ss [pred_setTheory.IN_INSERT] >> metis_tac[]) >>
      `G.s (p.fE 1) = m.fV 1 /\ G.t (p.fE 1) = m.fV 2` by
        (metis_tac[])  >>
      `p.fV 1 <> p.fV 2` by metis_tac[] >>
      qexists_tac `<| fV := restrict {1n;2} p.fV;
                      fE := restrict {1n;2} (\x. if x = 1 then p.fE 1 else e') |>` >>
      conj_tac
      >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
          simp_tac std_ss [fagt_3_49_c5_aux_0, restrict_def, g349_B12_def,
                           pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
          rpt conj_tac >> rpt strip_tac >> simp_tac (srw_ss()) [] >> rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> TRY (asm_simp_tac std_ss [] >> NO_TAC) >> TRY (qpat_x_assum `~(_ \/ _)` mp_tac >> asm_simp_tac std_ss [] >> NO_TAC) >>
          TRY (qpat_x_assum `!v. v NOTIN _ ==> p.fV v = ARB` (qspec_then `v` mp_tac) >>
               simp_tac std_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
               asm_simp_tac std_ss [] >> NO_TAC) >>
          TRY (rpt BasicProvers.VAR_EQ_TAC >> pop_assum mp_tac >>
               simp_tac (srw_ss()) [] >>
               qpat_x_assum `p.fV 1 <> p.fV 2` mp_tac >>
               metis_tac[] >> NO_TAC) >> metis_tac[])
      >- (REWRITE_TAC[gmor_comp_def, g349_x1_def, g349_E12_def, gmor_component_equality] >>
          conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
          simp_tac (srw_ss()) [restrict_def]
          >- (Cases_on `n = 1 \/ n = 2` >> simp_tac std_ss [] >>
              qpat_x_assum `!v. v NOTIN _ ==> p.fV v = ARB` (qspec_then `n` mp_tac) >>
              simp_tac std_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
              strip_tac >> Cases_on `n = 1 \/ n = 2` >> pop_assum (fn c => qpat_x_assum `_ ==> _` mp_tac >> assume_tac c) >>
              simp_tac std_ss [] >> metis_tac[])
          >- (Cases_on `n = 1` >> simp_tac std_ss []
              >- (pop_assum SUBST_ALL_TAC >> simp_tac std_ss [])
              >- (qpat_x_assum `!e. e NOTIN _ ==> p.fE e = ARB` (qspec_then `n` mp_tac) >>
                  simp_tac std_ss [pred_setTheory.IN_SING] >> strip_tac >>
                  asm_simp_tac bool_ss [] >> simp_tac std_ss []))))
QED

(* aux for 3.49-c6 *)
Definition g349c6_D1_def:
  g349c6_D1 = <| V := {1n}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349c6_D2_def:
  g349c6_D2 = <| V := {1n;2}; E := ({} : num set); s := (\e. e); t := (\e. e) |>
End
Definition g349c6_E12_def:
  g349c6_E12 = <| V := {1n;2}; E := {1n}; s := (\e. 1n); t := (\e. 2n) |>
End
Definition g349c6_E21_def:
  g349c6_E21 = <| V := {1n;2}; E := {1n}; s := (\e. 2n); t := (\e. 1n) |>
End
Definition g349c6_x_def:
  g349c6_x = <| fV := restrict {1n} (\v. v); fE := restrict {} (\e:num. e) |>
End
Definition g349c6_xi_def:
  g349c6_xi = <| fV := restrict {1n;2} (\v. v); fE := restrict {} (\e:num. e) |>
End
Theorem fagt_3_49_c6_aux_0:
  g349c6_D1.V = {1n} /\ g349c6_D1.E = {} /\
  g349c6_D2.V = {1n;2} /\ g349c6_D2.E = {} /\
  g349c6_E12.V = {1n;2} /\ g349c6_E12.E = {1n} /\
  g349c6_E12.s 1 = 1 /\ g349c6_E12.t 1 = 2 /\
  g349c6_E21.V = {1n;2} /\ g349c6_E21.E = {1n} /\
  g349c6_E21.s 1 = 2 /\ g349c6_E21.t 1 = 1
Proof
  EVAL_TAC
QED
Theorem fagt_3_49_c6_aux_1:
  wf_graph g349c6_D1 /\ wf_graph g349c6_D2 /\ wf_graph g349c6_E12 /\
  wf_graph g349c6_E21 /\ is_gmor g349c6_D1 g349c6_D2 g349c6_x /\
  is_gmor g349c6_D2 g349c6_E12 g349c6_xi /\
  is_gmor g349c6_D2 g349c6_E21 g349c6_xi
Proof
  rw[fagt_2_1_def, fagt_2_4_def, g349c6_D1_def, g349c6_D2_def, g349c6_E12_def,
     g349c6_E21_def, g349c6_x_def, g349c6_xi_def, restrict_def] >> rw[]
QED
(* aux for 3.49-c6: a pair of distinct nodes gives an injective p *)
Theorem fagt_3_49_c6_aux_2:
  a IN (G : (num,num) graph).V /\ w IN G.V /\ a <> w ==>
  gmor_inj g349c6_D2 G
    <| fV := restrict {1n;2} (\v. if v = 1 then a else w);
       fE := restrict {} (\e:num. e) |>
Proof
  strip_tac >>
  REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] >>
  simp_tac (srw_ss()) [restrict_def] >>
  rpt conj_tac >> rpt strip_tac >> rw[] >> fs[]
QED
(* aux for 3.49-c6 *)
Theorem fagt_3_49_c6_aux_3:
  is_gmor g349c6_D1 G m ==>
  gmor_comp g349c6_D1
    <| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w);
       fE := restrict {} (\e:num. e) |> g349c6_x = m
Proof
  strip_tac >>
  `!v. v NOTIN {1n} ==> m.fV v = ARB` by
    metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0] >>
  `!e. m.fE e = ARB` by metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0, pred_setTheory.NOT_IN_EMPTY] >>
  REWRITE_TAC[gmor_comp_def, g349c6_x_def, gmor_component_equality, fagt_3_49_c6_aux_0] >>
  conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  simp_tac (srw_ss()) [restrict_def] >>
  Cases_on `n = 1`
  >> asm_simp_tac std_ss [pred_setTheory.IN_SING]
QED
(* aux for 3.49-c6: read an edge off a witness q *)
Theorem fagt_3_49_c6_aux_4:
  is_gmor g349c6_E12 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p ==>
  ?e. e IN G.E /\ G.s e = p.fV 1 /\ G.t e = p.fV 2
Proof
  strip_tac >>
  `p.fV 1 = q.fV 1 /\ p.fV 2 = q.fV 2` by
    (pop_assum (SUBST_ALL_TAC o SYM) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D2_def, g349c6_xi_def]) >>
  qexists_tac `q.fE 1` >>
  `1n IN g349c6_E12.E` by simp_tac (srw_ss()) [fagt_3_49_c6_aux_0] >>
  `q.fE 1 IN G.E /\ q.fV (g349c6_E12.s 1) = G.s (q.fE 1) /\
   q.fV (g349c6_E12.t 1) = G.t (q.fE 1)` by metis_tac[fagt_2_4_def] >>
  fs[fagt_3_49_c6_aux_0]
QED
Theorem fagt_3_49_c6_aux_5:
  is_gmor g349c6_E21 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p ==>
  ?e. e IN G.E /\ G.s e = p.fV 2 /\ G.t e = p.fV 1
Proof
  strip_tac >>
  `p.fV 1 = q.fV 1 /\ p.fV 2 = q.fV 2` by
    (pop_assum (SUBST_ALL_TAC o SYM) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D2_def, g349c6_xi_def]) >>
  qexists_tac `q.fE 1` >>
  `1n IN g349c6_E21.E` by simp_tac (srw_ss()) [fagt_3_49_c6_aux_0] >>
  `q.fE 1 IN G.E /\ q.fV (g349c6_E21.s 1) = G.s (q.fE 1) /\
   q.fV (g349c6_E21.t 1) = G.t (q.fE 1)` by metis_tac[fagt_2_4_def] >>
  fs[fagt_3_49_c6_aux_0]
QED
(* aux for 3.49-c6: extend p along the inclusion over one edge *)
Theorem fagt_3_49_c6_aux_6:
  gmor_inj g349c6_D2 (G : (num,num) graph) p /\ E.V = {1n;2} /\ E.E = {1n} /\
  e IN G.E /\ G.s e = p.fV (E.s 1) /\ G.t e = p.fV (E.t 1) /\
  E.s 1 IN {1n;2} /\ E.t 1 IN {1n;2} ==>
  ?q. gmor_inj E G q /\ gmor_comp g349c6_D2 q g349c6_xi = p
Proof
  strip_tac >>
  qpat_x_assum `gmor_inj _ _ _` (fn th =>
    strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
  qexists_tac `<| fV := p.fV; fE := restrict {1n} (\x. e) |>` >>
  conj_tac
  >- (REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
      ASM_REWRITE_TAC[] >> simp_tac std_ss [restrict_def, pred_setTheory.IN_SING] >>
      rpt conj_tac >> rpt strip_tac >> simp_tac (srw_ss()) [] >>
      TRY (first_x_assum irule >> simp_tac (srw_ss()) [] >> NO_TAC) >>
      TRY (res_tac >> NO_TAC) >> TRY (first_assum (ACCEPT_TAC o SYM) >> NO_TAC) >>
      TRY (qpat_x_assum `e' <> 1` (fn th => REWRITE_TAC [th]) >> NO_TAC) >>
      TRY (pop_assum (assume_tac o SIMP_RULE (srw_ss()) []) >>
           qpat_x_assum `!v1 v2. v1 IN _ /\ v2 IN _ /\ _ ==> _` (qspecl_then [`v1`,`v2`] mp_tac) >>
           asm_simp_tac bool_ss [] >> NO_TAC) >> FAIL_TAC "b")
  >- (REWRITE_TAC[gmor_comp_def, g349c6_xi_def, gmor_component_equality] >>
      conj_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
      simp_tac (srw_ss()) [restrict_def, g349c6_D2_def]
      >- (Cases_on `n = 1 \/ n = 2` >> simp_tac std_ss [] >>
          metis_tac[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY])
      >- (metis_tac[pred_setTheory.NOT_IN_EMPTY]))
QED
(* Claim 3.49-c6 p69 l32 | deps: Def 3.45 | proof: own *)
Theorem fagt_3_49_c6:
  !G m. wf_graph (G : (num,num) graph) /\ is_gmor g349c6_D1 G m ==>
    (acon_sat g349c6_D1 G m
       (acon_atom {1n;2n} g349c6_D2 g349c6_x
          (\i. if i = 1 then g349c6_E12 else g349c6_E21) (\i. g349c6_xi)) <=>
     (!w. w IN G.V /\ w <> m.fV 1 ==>
          (?e. e IN G.E /\ G.s e = m.fV 1 /\ G.t e = w) \/
          (?e. e IN G.E /\ G.s e = w /\ G.t e = m.fV 1)))
Proof
  rpt strip_tac >> assume_tac fagt_3_49_c6_aux_1 >>
  `m.fV 1 IN G.V` by metis_tac[fagt_2_4_def, fagt_3_49_c6_aux_0, pred_setTheory.IN_SING] >>
  simp_tac std_ss [fagt_3_45_def] >> eq_tac
  >- (strip_tac >> rpt strip_tac >>
      first_x_assum (qspec_then `<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w);
                                    fE := restrict {} (\e:num. e) |>` mp_tac) >>
      impl_tac
      >- (conj_tac >- metis_tac[fagt_3_49_c6_aux_2] >- metis_tac[fagt_3_49_c6_aux_3])
      >- (strip_tac >>
          Cases_on `i = 1`
          >- (qpat_x_assum `i = 1` SUBST_ALL_TAC >> disj1_tac >>
              `is_gmor g349c6_E12 G q` by
                (qpat_x_assum `gmor_inj (if _ then _ else _) G q` mp_tac >> simp_tac std_ss [fagt_2_4_inj_def] >> metis_tac[]) >>
              `?e. e IN G.E /\ G.s e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 1 /\ G.t e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 2` by metis_tac[fagt_3_49_c6_aux_4] >>
              pop_assum strip_assume_tac >> qexists_tac `e` >>
              pop_assum mp_tac >> pop_assum mp_tac >> simp_tac (srw_ss()) [restrict_def] >> rpt strip_tac >> first_assum ACCEPT_TAC)
          >- (disj2_tac >>
              `is_gmor g349c6_E21 G q` by
                (qpat_x_assum `gmor_inj (if _ then _ else _) G q` mp_tac >> asm_simp_tac std_ss [fagt_2_4_inj_def] >> metis_tac[]) >>
              `?e. e IN G.E /\ G.s e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 2 /\ G.t e = (<| fV := restrict {1n;2} (\v. if v = 1 then m.fV 1 else w); fE := restrict {} (\e:num. e) |>).fV 1` by metis_tac[fagt_3_49_c6_aux_5] >>
              pop_assum strip_assume_tac >> qexists_tac `e` >>
              pop_assum mp_tac >> pop_assum mp_tac >> simp_tac (srw_ss()) [restrict_def] >> rpt strip_tac >> first_assum ACCEPT_TAC)))
  >- (strip_tac >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      TRY (metis_tac[] >> NO_TAC) >> rpt strip_tac >>
      `p.fV 1 = m.fV 1` by
        (qpat_x_assum `gmor_comp _ _ _ = m` (SUBST_ALL_TAC o SYM) >>
         simp_tac (srw_ss()) [gmor_comp_def, restrict_def, g349c6_D1_def, g349c6_x_def]) >>
      `p.fV 2 IN G.V /\ p.fV 1 IN G.V` by
        (qpat_x_assum `gmor_inj g349c6_D2 G p` (fn th =>
           strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
         metis_tac[pred_setTheory.IN_INSERT]) >>
      `p.fV 2 <> m.fV 1` by
        (qpat_x_assum `gmor_inj g349c6_D2 G p` (fn th =>
           strip_assume_tac (REWRITE_RULE [fagt_2_4_inj_def, fagt_2_4_def, fagt_3_49_c6_aux_0] th)) >>
         strip_tac >>
         `2n = 1n` suffices_by simp_tac std_ss [] >>
         qpat_x_assum `!v1 v2. v1 IN {1n;2} /\ v2 IN {1n;2} /\ _ ==> _` (qspecl_then [`2`,`1`] mp_tac) >>
         asm_simp_tac std_ss [pred_setTheory.IN_INSERT]) >>
      first_x_assum (qspec_then `p.fV 2` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac
      >- (qexistsl_tac [`1`,`@q. gmor_inj g349c6_E12 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p`] >>
          simp_tac std_ss [pred_setTheory.IN_INSERT] >>
          SELECT_ELIM_TAC >> conj_tac
          >- (irule fagt_3_49_c6_aux_6 >> rpt conj_tac >>
              TRY (qexists_tac `e` >> asm_simp_tac std_ss [fagt_3_49_c6_aux_0] >> NO_TAC) >>
              asm_simp_tac std_ss [fagt_3_49_c6_aux_0, pred_setTheory.IN_INSERT])
          >- (rpt strip_tac >> asm_simp_tac std_ss []))
      >- (qexistsl_tac [`2`,`@q. gmor_inj g349c6_E21 G q /\ gmor_comp g349c6_D2 q g349c6_xi = p`] >>
          simp_tac std_ss [pred_setTheory.IN_INSERT] >>
          SELECT_ELIM_TAC >> conj_tac
          >- (irule fagt_3_49_c6_aux_6 >> rpt conj_tac >>
              TRY (qexists_tac `e` >> asm_simp_tac std_ss [fagt_3_49_c6_aux_0] >> NO_TAC) >>
              asm_simp_tac std_ss [fagt_3_49_c6_aux_0, pred_setTheory.IN_INSERT])
          >- (rpt strip_tac >> asm_simp_tac std_ss [])))
QED
