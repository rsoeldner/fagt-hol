Theory graph3_48c2

Ancestors graph2_1 graph2_2 graph3_4 graph3_4b graph3_48c3 catA_1

(* aux for 3.48-c2 *)
Theorem f749_aux_assoc:
  !(L : ('v,'e) graph) (X : ('v,'e) graph) (C : ('v,'e) graph)
   (G : ('v,'e) graph) x xi q.
    wf_graph L /\ wf_graph X /\ wf_graph C /\ wf_graph G /\
    is_gmor L X x /\ is_gmor X C xi /\ is_gmor C G q ==>
    gmor_comp L q (gmor_comp L xi x) =
    gmor_comp L (gmor_comp X q xi) x
Proof
  rpt strip_tac >>
  fs[fagt_2_4_def] >>
  rw[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def] >>
  rpt strip_tac >>
  Cases_on `x' IN L.V` >> simp[] >>
  fs[] >> rw[]
QED

(* aux for 3.48-c2 *)
Theorem f749_aux_inj_comp:
  !(A : ('v,'e) graph) (B : ('v,'e) graph) (Cc : ('v,'e) graph) f g.
    wf_graph A /\ wf_graph B /\ wf_graph Cc /\
    gmor_inj A B f /\ gmor_inj B Cc g ==>
    gmor_inj A Cc (gmor_comp A g f)
Proof
  rpt strip_tac >>
  `is_gmor A B f /\ is_gmor B Cc g` by fs[fagt_2_4_inj_def] >>
  `!v1 v2. v1 IN A.V /\ v2 IN A.V /\ f.fV v1 = f.fV v2 ==> v1 = v2` by
    (fs[fagt_2_4_inj_def] >> metis_tac[]) >>
  `!e1 e2. e1 IN A.E /\ e2 IN A.E /\ f.fE e1 = f.fE e2 ==> e1 = e2` by
    (fs[fagt_2_4_inj_def] >> metis_tac[]) >>
  `!v1 v2. v1 IN B.V /\ v2 IN B.V /\ g.fV v1 = g.fV v2 ==> v1 = v2` by
    (fs[fagt_2_4_inj_def] >> metis_tac[]) >>
  `!e1 e2. e1 IN B.E /\ e2 IN B.E /\ g.fE e1 = g.fE e2 ==> e1 = e2` by
    (fs[fagt_2_4_inj_def] >> metis_tac[]) >>
  `!v. v IN A.V ==> f.fV v IN B.V` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `!e. e IN A.E ==> f.fE e IN B.E` by
    (fs[fagt_2_4_def] >> metis_tac[]) >>
  `is_gmor A Cc (gmor_comp A g f)` by
    (fs[gmor_comp_def] >> metis_tac[fagt_2_5]) >>
  simp[fagt_2_4_inj_def] >>
  rpt conj_tac
  >- (rpt strip_tac >>
      fs[gmor_comp_def, restrict_def] >>
      `f.fV v1 IN B.V /\ f.fV v2 IN B.V` by metis_tac[] >>
      `f.fV v1 = f.fV v2` by metis_tac[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      fs[gmor_comp_def, restrict_def] >>
      `f.fE e1 IN B.E /\ f.fE e2 IN B.E` by metis_tac[] >>
      `f.fE e1 = f.fE e2` by metis_tac[] >>
      metis_tac[])
QED

(* aux for 3.48-c2 *)
Theorem f749_aux_inj_decomp:
  !(A : ('v,'e) graph) (B : ('v,'e) graph) (Cc : ('v,'e) graph) f g.
    is_gmor A B f /\ gmor_inj B Cc g /\
    gmor_inj A Cc (gmor_comp A g f) ==>
    gmor_inj A B f
Proof
  rpt strip_tac >>
  `!v1 v2. v1 IN A.V /\ v2 IN A.V /\ f.fV v1 = f.fV v2 ==> v1 = v2` by
    (rpt strip_tac >>
     `(gmor_comp A g f).fV v1 = (gmor_comp A g f).fV v2` by
       fs[gmor_comp_def, restrict_def] >>
     qpat_x_assum `gmor_inj A Cc (gmor_comp A g f)`
       (fn th => assume_tac (REWRITE_RULE [fagt_2_4_inj_def] th)) >>
     fs[] >> metis_tac[]) >>
  `!e1 e2. e1 IN A.E /\ e2 IN A.E /\ f.fE e1 = f.fE e2 ==> e1 = e2` by
    (rpt strip_tac >>
     `(gmor_comp A g f).fE e1 = (gmor_comp A g f).fE e2` by
       fs[gmor_comp_def, restrict_def] >>
     qpat_x_assum `gmor_inj A Cc (gmor_comp A g f)`
       (fn th => assume_tac (REWRITE_RULE [fagt_2_4_inj_def] th)) >>
     fs[] >> metis_tac[]) >>
  simp[fagt_2_4_inj_def] >> fs[] >> metis_tac[]
QED

(* aux for 3.48-c2 *)
Theorem f749_aux_typed_comp:
  !TG (A : ('v,'e) graph) tA (B : ('v,'e) graph) tB
    (Cc : ('v,'e) graph) tC f g.
    wf_graph A /\ wf_graph B /\ wf_graph Cc /\
    is_typed_gmor TG A tA B tB f /\
    is_typed_gmor TG B tB Cc tC g ==>
    is_typed_gmor TG A tA Cc tC (gmor_comp A g f)
Proof
  rw[fagt_2_6_mor_def, fagt_2_6_def, gmor_comp_def, restrict_def,
     fagt_2_4_def, fagt_2_1_def] >>
  fs[]
QED

(* aux for 3.48-c2 *)
Theorem f749_aux_core:
  !(L : ('v,'e) graph) (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
   (X : ('v,'e) graph) (x : ('v,'v,'e,'e) gmor)
   (J : 'i set) (Cf : 'i -> ('v,'e) graph)
   (xif : 'i -> ('v,'v,'e,'e) gmor).
    wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\ is_gmor L X x /\
    (!i. i IN J ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) ==>
    ((!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
          ~(?i q. i IN J /\ gmor_inj (Cf i) G q /\
                 gmor_comp X q (xif i) = p)) <=>
     (!i. i IN J /\ gmor_inj X (Cf i) (xif i) ==>
          !q. gmor_inj (Cf i) G q ==>
              gmor_comp L q (gmor_comp L (xif i) x) <> m))
Proof
  rpt strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `gmor_inj X G (gmor_comp X q (xif i))` by
        metis_tac[f749_aux_inj_comp, fagt_2_4_inj_def] >>
      `gmor_comp L (gmor_comp X q (xif i)) x = m` by
        metis_tac[f749_aux_assoc, fagt_2_4_inj_def] >>
      `?j r. j IN J /\ gmor_inj (Cf j) G r /\
             gmor_comp X r (xif j) = gmor_comp X q (xif i)` by
        (qexistsl_tac [`i`,`q`] >> simp[]) >>
      metis_tac[])
  >- (rpt strip_tac >>
      `gmor_inj X (Cf i) (xif i)` by
        metis_tac[f749_aux_inj_decomp, fagt_2_4_inj_def] >>
      `gmor_comp L q (gmor_comp L (xif i) x) = m` by
        metis_tac[f749_aux_assoc, fagt_2_4_inj_def] >>
      metis_tac[])
QED

(* Claim 3.48-c2 p69 l5 | deps: Def 3.45, Def 3.47, Claim 3.48-c1, Fact 7.9 | proof: book *)
Theorem fagt_3_48_c2:
  !(L : ('v,'e) graph) (G : ('v,'e) graph) (m : ('v,'v,'e,'e) gmor)
   (X : ('v,'e) graph) (x : ('v,'v,'e,'e) gmor)
   (J : 'i set) (Cf : 'i -> ('v,'e) graph)
   (xif : 'i -> ('v,'v,'e,'e) gmor).
    wf_graph L /\ wf_graph G /\ wf_graph X /\ is_gmor L G m /\ is_gmor L X x /\
    (!i. i IN J ==> wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)) ==>
    (fagt_3_47 L G m X x J Cf xif <=>
     acon_sat L G m
       (acon_conj {i | i IN J /\ gmor_inj X (Cf i) (xif i)}
         (\i. acon_atom ({} : 'i set) (Cf i)
                (gmor_comp L (xif i) x) (\j. ARB) (\j. ARB))))
Proof
  rpt strip_tac >>
  `(!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
       ~(?i q. i IN J /\ gmor_inj (Cf i) G q /\ gmor_comp X q (xif i) = p)) <=>
    (!i. i IN J /\ gmor_inj X (Cf i) (xif i) ==>
       !q. gmor_inj (Cf i) G q ==>
           gmor_comp L q (gmor_comp L (xif i) x) <> m)` by
    metis_tac[f749_aux_core] >>
  `!i. i IN J /\ gmor_inj X (Cf i) (xif i) ==>
       is_gmor L (Cf i) (gmor_comp L (xif i) x)` by
    (rpt strip_tac >>
     `wf_graph (Cf i) /\ is_gmor X (Cf i) (xif i)` by metis_tac[fagt_2_4_inj_def] >>
     rw[gmor_comp_def] >> metis_tac[fagt_2_5]) >>
  fs[fagt_3_47_def, fagt_3_45_def] >>
  metis_tac[]
QED
