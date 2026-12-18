Theory graph3_4c

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 relation

(* Claim 3.41-c8 p66 l38 | deps: Def 3.39, 3.41-c2 | proof: book *)
Theorem fagt_3_41_c8:
  wf_graph g42_P /\ wf_graph g42_C /\ is_gmor g42_P g42_C g42_a /\
  !(G : (num,num) graph).
    wf_graph G ==>
    (((?v1 v2. v1 IN G.V /\ v2 IN G.V /\ v1 <> v2) ==>
       (?p. gmor_inj g42_P G p /\
            ~(?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p)) /\
       ~gcon_sat G (gcon_atom g42_P g42_C g42_a)) /\
     (gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
       !v1 v2. v1 IN G.V /\ v2 IN G.V ==> v1 = v2))
Proof
  strip_assume_tac fagt_3_41_c2_aux_1 >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  rpt strip_tac >>
  `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
     (!p. gmor_inj g42_P G p ==> ?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p)` by
    fs[fagt_3_39_def] >>
  `((!p. gmor_inj g42_P G p ==> ?q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p) <=>
     !x y. x IN G.V /\ y IN G.V ==> x = y)` by
    (mp_tac fagt_3_41_c2_aux_2 >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (fn th => REWRITE_TAC [th])) >>
  `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
     !x y. x IN G.V /\ y IN G.V ==> x = y` by metis_tac[]
  >- (qabbrev_tac `p = (<| fV := (\n : num. if n = 0n then v1 else if n = 1n then v2 else ARB);
                          fE := (\e : num. ARB) |> : (num,num,num,num) gmor)` >>
      `gmor_inj g42_P G p` by
        (rw[fagt_2_4_inj_def, fagt_2_4_def, g42_P_def, Abbr `p`] >> fs[]) >>
      `!q. gmor_inj g42_C G q /\ gmor_comp g42_P q g42_a = p ==> F` by
        (rpt strip_tac >>
         fs[gmor_comp_def, restrict_def, g42_P_def, g42_a_def,
            gmor_component_equality, FUN_EQ_THM, Abbr `p`] >>
         qpat_assum `∀x. _ = _`
           (fn th => qspec_then `0n`
              (fn thv => assume_tac (SIMP_RULE (srw_ss()) [] thv)) th) >>
         qpat_assum `∀x. _ = _`
           (fn th => qspec_then `1n`
              (fn thv => assume_tac (SIMP_RULE (srw_ss()) [] thv)) th) >>
         metis_tac[]) >>
      qexists_tac `p` >> conj_tac
      >- first_assum ACCEPT_TAC
      >- metis_tac[])
  >- (qpat_assum `gcon_sat G (gcon_atom g42_P g42_C g42_a) <=>
         !x y. x IN G.V /\ y IN G.V ==> x = y`
        (fn th =>
           qpat_assum `gcon_sat G (gcon_atom g42_P g42_C g42_a)`
             (fn thg => assume_tac (EQ_MP th thg))) >>
      metis_tac[])
QED

(* aux for 3.42-c1 *)
Definition gcon_norm_def:
  (gcon_norm gcon_true = gcon_true) /\
  (gcon_norm (gcon_atom P C a) =
     if wf_graph P /\ wf_graph C /\ is_gmor P C a then
       if gmor_inj P C a then gcon_atom P C a else gcon_neg (gcon_pc P)
     else gcon_false) /\
  (gcon_norm (gcon_neg c) = gcon_neg (gcon_norm c)) /\
  (gcon_norm (gcon_conj k) = gcon_conj (\i. gcon_norm (k i))) /\
  (gcon_norm (gcon_disj k) = gcon_disj (\i. gcon_norm (k i)))
Termination
  WF_REL_TAC `gcon_sub` >>
  rw[gcon_sub_wf, gcon_sub_def] >> qexists_tac `i` >> simp[]
End

Definition tcon_norm_def:
  (tcon_norm TG tcon_true = tcon_true) /\
  (tcon_norm TG (tcon_atom P tP C tC a) =
     if wf_graph P /\ wf_graph C /\
        is_typed_graph TG P tP /\ is_typed_graph TG C tC /\
        is_typed_gmor TG P tP C tC a then
       if gmor_inj P C a then tcon_atom P tP C tC a
       else tcon_neg (tcon_pc P tP)
     else tcon_false) /\
  (tcon_norm TG (tcon_neg c) = tcon_neg (tcon_norm TG c)) /\
  (tcon_norm TG (tcon_conj k) = tcon_conj (\i. tcon_norm TG (k i))) /\
  (tcon_norm TG (tcon_disj k) = tcon_disj (\i. tcon_norm TG (k i)))
Termination
  WF_REL_TAC `inv_image tcon_sub SND` >>
  rw[relationTheory.WF_inv_image, tcon_sub_wf, relationTheory.inv_image_thm,
     tcon_sub_def] >> metis_tac[]
End

Definition gcon_atoms_inj_def:
  (gcon_atoms_inj gcon_true <=> T) /\
  (gcon_atoms_inj (gcon_atom P C a) <=> gmor_inj P C a) /\
  (gcon_atoms_inj (gcon_neg c) <=> gcon_atoms_inj c) /\
  (gcon_atoms_inj (gcon_conj k) <=> !i. gcon_atoms_inj (k i)) /\
  (gcon_atoms_inj (gcon_disj k) <=> !i. gcon_atoms_inj (k i))
Termination
  WF_REL_TAC `gcon_sub` >>
  rw[gcon_sub_wf, gcon_sub_def] >> qexists_tac `i` >> simp[]
End

Definition tcon_atoms_inj_def:
  (tcon_atoms_inj tcon_true <=> T) /\
  (tcon_atoms_inj (tcon_atom P tP C tC a) <=> gmor_inj P C a) /\
  (tcon_atoms_inj (tcon_neg c) <=> tcon_atoms_inj c) /\
  (tcon_atoms_inj (tcon_conj k) <=> !i. tcon_atoms_inj (k i)) /\
  (tcon_atoms_inj (tcon_disj k) <=> !i. tcon_atoms_inj (k i))
Termination
  WF_REL_TAC `tcon_sub` >>
  rw[tcon_sub_wf, tcon_sub_def] >> qexists_tac `i` >> simp[]
End

(* aux for 3.42-c1 *)
Theorem fagt_3_42_c1_aux_1:
  !(P : ('v,'e) graph) C (a : ('v,'v,'e,'e) gmor).
    wf_graph P /\ wf_graph C /\ is_gmor P C a /\ ~gmor_inj P C a ==>
    gcon_equiv (gcon_atom P C a) (gcon_neg (gcon_pc P))
Proof
  rpt strip_tac >>
  rw[gcon_equiv_def] >> rpt strip_tac >>
  `gcon_sat G (gcon_pc P) <=> wf_graph G /\ ?q. gmor_inj P G q` by
    metis_tac[fagt_3_40_u1_sat] >>
  fs[fagt_3_39_def] >>
  eq_tac >> rpt strip_tac >- metis_tac[fagt_3_46_c1_aux_1] >- metis_tac[]
QED

(* aux for 3.42-c1 *)
Theorem fagt_3_42_c1_aux_2:
  !TG (P : ('v,'e) graph) (tP : ('v,'vt,'e,'et) gmor)
     (C : ('v,'e) graph) (tC : ('v,'vt,'e,'et) gmor)
     (a : ('v,'v,'e,'e) gmor).
    wf_graph TG /\ wf_graph P /\ wf_graph C /\
    is_typed_graph TG P tP /\ is_typed_graph TG C tC /\
    is_typed_gmor TG P tP C tC a /\ ~gmor_inj P C a ==>
    tcon_equiv TG (tcon_atom P tP C tC a) (tcon_neg (tcon_pc P tP))
Proof
  rpt strip_tac >> rw[tcon_equiv_def] >> rpt strip_tac >>
  `tcon_sat TG G tG (tcon_pc P tP) <=>
     wf_graph G /\ is_typed_graph TG G tG /\
     ?q. is_typed_gmor TG P tP G tG q /\ gmor_inj P G q` by
    metis_tac[fagt_3_40_u1_sat] >>
  fs[tcon_sat_def] >>
  eq_tac >> rpt strip_tac >- metis_tac[fagt_3_46_c1_aux_1, fagt_2_6_mor_def] >- metis_tac[]
QED

(* aux for 3.42-c1 *)
Theorem fagt_3_42_c1_aux_3:
  !c. gcon_equiv c (gcon_norm c) /\ gcon_atoms_inj (gcon_norm c)
Proof
  Induct >>
  rpt conj_tac >>
  rw[gcon_norm_def, gcon_atoms_inj_def, gcon_equiv_def, fagt_3_39_def] >>
  TRY (metis_tac[fagt_3_40_u1_aux_2, gcon_atoms_inj_def, fagt_3_40_u1_def]) >>
  TRY (rw[gcon_atoms_inj_def, gcon_false_def]) >>
  TRY (rw[fagt_3_39_def, gcon_false_def]) >>
  TRY (metis_tac[]) >>
  TRY (qspecl_then [`G`,`g`] mp_tac (CONJUNCT1 fagt_3_40_u1_sat) >>
       impl_tac >- fs[] >> strip_tac >> fs[] >>
       eq_tac >> rpt strip_tac >- metis_tac[fagt_3_46_c1_aux_1] >- metis_tac[]) >>
  fs[gcon_equiv_def] >>
  TRY (metis_tac[])
QED

(* aux for 3.42-c1 *)
Theorem fagt_3_42_c1_aux_4:
  !TG c. tcon_equiv TG c (tcon_norm TG c) /\
         tcon_atoms_inj (tcon_norm TG c)
Proof
  gen_tac >> Induct >>
  rpt conj_tac >>
  rw[tcon_norm_def, tcon_atoms_inj_def, tcon_equiv_def, tcon_sat_def] >>
  TRY (metis_tac[tcon_atoms_inj_def, tcon_pc_def, fagt_3_40_u1_aux_2]) >>
  TRY (rw[tcon_atoms_inj_def, tcon_false_def]) >>
  TRY (rw[tcon_sat_def, tcon_false_def]) >>
  TRY (metis_tac[]) >>
  TRY (qspecl_then [`TG`,`G`,`tG`,`g`,`g0`] mp_tac (CONJUNCT2 fagt_3_40_u1_sat) >>
       impl_tac >- fs[] >> strip_tac >> fs[] >>
       eq_tac >> rpt strip_tac
       >- metis_tac[fagt_3_46_c1_aux_1, fagt_2_6_mor_def]
       >- metis_tac[]) >>
  fs[tcon_equiv_def] >>
  TRY (metis_tac[])
QED

(* Claim 3.42-c1 p66 l39 | deps: Def 3.39, 3.40-u1 | proof: book *)
Theorem fagt_3_42_c1:
  (!(P : ('v,'e) graph) C (a : ('v,'v,'e,'e) gmor).
    wf_graph P /\ wf_graph C /\ is_gmor P C a /\ ~gmor_inj P C a ==>
    gcon_equiv (gcon_atom P C a) (gcon_neg (gcon_pc P))) /\
  (!TG (P : ('v,'e) graph) (tP : ('v,'vt,'e,'et) gmor)
       (C : ('v,'e) graph) (tC : ('v,'vt,'e,'et) gmor)
       (a : ('v,'v,'e,'e) gmor).
    wf_graph TG /\ wf_graph P /\ wf_graph C /\
    is_typed_graph TG P tP /\ is_typed_graph TG C tC /\
    is_typed_gmor TG P tP C tC a /\ ~gmor_inj P C a ==>
    tcon_equiv TG (tcon_atom P tP C tC a) (tcon_neg (tcon_pc P tP))) /\
  (!c. gcon_equiv c (gcon_norm c) /\ gcon_atoms_inj (gcon_norm c)) /\
  (!TG c. tcon_equiv TG c (tcon_norm TG c) /\
          tcon_atoms_inj (tcon_norm TG c))
Proof
  metis_tac[fagt_3_42_c1_aux_1, fagt_3_42_c1_aux_2,
            fagt_3_42_c1_aux_3, fagt_3_42_c1_aux_4]
QED
