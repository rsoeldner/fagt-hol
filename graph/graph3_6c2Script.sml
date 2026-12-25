Theory graph3_6c2

Ancestors graph3_6u1 graph3_37a graph3_18 graph3_2 graph3_1 graph2_2 graph2_1 catA_1 pred_set relation

(* aux for 3.6-c2: at most one edge with type in X per source node *)
Definition src_uniq_def:
  src_uniq (G : ('v,'e) graph) (tG : ('v,num,'e,num) gmor) X <=>
    !e1 e2. e1 IN G.E /\ e2 IN G.E /\ G.s e1 = G.s e2 /\
            tG.fE e1 IN X /\ tG.fE e2 IN X ==> e1 = e2
End

(* aux for 3.6-c2: one turn, one state loop and one flag loop per process, crit at the turn *)
Definition me_inv_def:
  me_inv (G : ('v,'e) graph) (tG : ('v,num,'e,num) gmor) <=>
    (!e1 e2. e1 IN G.E /\ e2 IN G.E /\ tG.fE e1 = 6 /\ tG.fE e2 = 6 ==> e1 = e2) /\
    src_uniq G tG {1;3;8;9} /\ src_uniq G tG {0;2} /\
    (!e. e IN G.E /\ tG.fE e IN {3;8;9} ==>
         ?e'. e' IN G.E /\ tG.fE e' = 2 /\ G.s e' = G.s e) /\
    (!e. e IN G.E /\ tG.fE e = 8 ==>
         ?e'. e' IN G.E /\ tG.fE e' = 6 /\ G.t e' = G.s e)
End

(* aux for 3.6-c2: the elementwise facts of a direct step used below *)
Definition me_step_def:
  me_step (L : ('v,'e) graph) (tL : ('v,num,'e,num) gmor) Kc R tR l r
          G tG D tD k f m H tH g n <=>
    step_facts L Kc D G l k f m /\ step_facts R Kc D H r k g n /\
    (!b. b IN L.E ==> tG.fE (m.fE b) = tL.fE b) /\
    (!c. c IN D.E ==> tG.fE (f.fE c) = tD.fE c) /\
    (!b. b IN R.E ==> tH.fE (n.fE b) = tR.fE b) /\
    (!c. c IN D.E ==> tH.fE (g.fE c) = tD.fE c)
End

(* aux for 3.6-c2: side conditions on a production that make it keep me_inv *)
Definition me_prod_ok_def:
  me_prod_ok (L : ('v,'e) graph) (tL : ('v,num,'e,num) gmor)
             (Kc : ('v,'e) graph) (R : ('v,'e) graph) (tR : ('v,num,'e,num) gmor)
             (l : ('v,'v,'e,'e) gmor) (r : ('v,'v,'e,'e) gmor) <=>
    (!b1 b2. b1 IN R.E /\ b2 IN R.E /\ b1 NOTIN IMAGE r.fE Kc.E /\
             b2 NOTIN IMAGE r.fE Kc.E /\ tR.fE b1 = 6 /\ tR.fE b2 = 6 ==> b1 = b2) /\
    (!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b = 6 ==>
         ?b'. b' IN L.E /\ b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' = 6) /\
    (!X. X = {1;3;8;9} \/ X = {0;2} ==>
      (!b1 b2. b1 IN R.E /\ b2 IN R.E /\ b1 NOTIN IMAGE r.fE Kc.E /\
               b2 NOTIN IMAGE r.fE Kc.E /\ tR.fE b1 IN X /\ tR.fE b2 IN X ==>
               b1 = b2) /\
      (!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b IN X ==>
           ?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
                  b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' IN X /\ L.s b' = l.fV a)) /\
    (!b'. b' IN L.E /\ b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' = 2 ==>
          ?b''. b'' IN L.E /\ b'' NOTIN IMAGE l.fE Kc.E /\
                tL.fE b'' IN {3;8;9} /\ L.s b'' = L.s b') /\
    (!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b IN {3;8;9} ==>
         (?b2. b2 IN R.E /\ tR.fE b2 = 2 /\ R.s b2 = R.s b) \/
         (?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
                 tL.fE b' IN {3;8;9} /\ L.s b' = l.fV a /\
                 !b3. b3 IN L.E /\ b3 NOTIN IMAGE l.fE Kc.E ==> tL.fE b3 <> 2)) /\
    (!b. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ tL.fE b = 6 ==>
         ?b0. b0 IN L.E /\ tL.fE b0 = 0 /\ L.s b0 = L.t b) /\
    (!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b = 8 ==>
         ?b'. b' IN R.E /\ tR.fE b' = 6 /\ R.t b' = R.s b)
End

(* aux for 3.6-c2: a commuting square read pointwise *)
Theorem fagt_3_6_c2_aux_0:
  gmor_comp (Kc : ('v,'e) graph) f k = gmor_comp Kc m l ==>
  (!x. x IN Kc.V ==> f.fV (k.fV x) = m.fV (l.fV x)) /\
  (!x. x IN Kc.E ==> f.fE (k.fE x) = m.fE (l.fE x))
Proof
  rw[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def] >>
  rpt (first_x_assum (qspec_then `x` mp_tac)) >> simp[]
QED

(* aux for 3.6-c2: every edge of G is kept from D or matched by a deleted edge *)
Theorem fagt_3_6_c2_aux_1:
  step_facts L Kc D G l k f m ==>
  !e. e IN G.E ==> (?c. c IN D.E /\ f.fE c = e) \/
                   (?b. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ m.fE b = e)
Proof
  rewrite_tac[step_facts_def] >> strip_tac >> rpt strip_tac >>
  qpat_x_assum `!z. z IN G.E ==> _` drule >> strip_tac
  >- (Cases_on `?a. a IN Kc.E /\ l.fE a = b`
      >- (fs[] >> disj1_tac >> qexists_tac `k.fE a` >>
          imp_res_tac fagt_3_6_c2_aux_0 >> fs[fagt_2_4_def])
      >> disj2_tac >> qexists_tac `b` >> fs[] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 3.6-c2: a deleted edge's image is not kept *)
Theorem fagt_3_6_c2_aux_2:
  step_facts L Kc D G l k f m /\ b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\
  c IN D.E ==> m.fE b <> f.fE c
Proof
  rewrite_tac[step_facts_def] >> rpt strip_tac >> fs[] >> metis_tac[]
QED

(* aux for 3.6-c2: incidences and gluing in a step *)
Theorem fagt_3_6_c2_aux_3:
  step_facts L Kc D G l k f m ==>
  (!a. a IN Kc.V ==> m.fV (l.fV a) = f.fV (k.fV a) /\ k.fV a IN D.V) /\
  (!c. c IN D.E ==> f.fE c IN G.E /\ D.s c IN D.V /\ D.t c IN D.V /\
                    G.s (f.fE c) = f.fV (D.s c) /\ G.t (f.fE c) = f.fV (D.t c)) /\
  (!b. b IN L.E ==> m.fE b IN G.E /\ G.s (m.fE b) = m.fV (L.s b) /\
                    G.t (m.fE b) = m.fV (L.t b)) /\
  (!c1 c2. c1 IN D.V /\ c2 IN D.V /\ f.fV c1 = f.fV c2 ==> c1 = c2) /\
  (!c1 c2. c1 IN D.E /\ c2 IN D.E /\ f.fE c1 = f.fE c2 ==> c1 = c2)
Proof
  rewrite_tac[step_facts_def] >> strip_tac >>
  imp_res_tac fagt_3_6_c2_aux_0 >>
  fs[fagt_2_4_def, fagt_2_1_def] >> metis_tac[]
QED

(* aux for 3.6-c2: the facts of a step used for the invariant *)
Theorem fagt_3_6_c2_aux_4:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n ==>
  (!e. e IN H.E ==> (?c. c IN D.E /\ g.fE c = e) \/
                    (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e)) /\
  (!e. e IN G.E ==> (?c. c IN D.E /\ f.fE c = e) \/
                    (?b. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ m.fE b = e)) /\
  (!b c. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ c IN D.E ==> m.fE b <> f.fE c) /\
  (!a. a IN Kc.V ==> m.fV (l.fV a) = f.fV (k.fV a) /\
                     n.fV (r.fV a) = g.fV (k.fV a) /\ k.fV a IN D.V) /\
  (!c. c IN D.E ==> f.fE c IN G.E /\ g.fE c IN H.E /\
                    D.s c IN D.V /\ D.t c IN D.V /\
                    G.s (f.fE c) = f.fV (D.s c) /\ G.t (f.fE c) = f.fV (D.t c) /\
                    H.s (g.fE c) = g.fV (D.s c) /\ H.t (g.fE c) = g.fV (D.t c) /\
                    tG.fE (f.fE c) = tD.fE c /\ tH.fE (g.fE c) = tD.fE c) /\
  (!b. b IN L.E ==> m.fE b IN G.E /\ G.s (m.fE b) = m.fV (L.s b) /\
                    G.t (m.fE b) = m.fV (L.t b) /\ tG.fE (m.fE b) = tL.fE b) /\
  (!b. b IN R.E ==> n.fE b IN H.E /\ H.s (n.fE b) = n.fV (R.s b) /\
                    H.t (n.fE b) = n.fV (R.t b) /\ tH.fE (n.fE b) = tR.fE b) /\
  (!c1 c2. c1 IN D.V /\ c2 IN D.V /\ f.fV c1 = f.fV c2 ==> c1 = c2) /\
  (!c1 c2. c1 IN D.E /\ c2 IN D.E /\ f.fE c1 = f.fE c2 ==> c1 = c2) /\
  (!c1 c2. c1 IN D.V /\ c2 IN D.V /\ g.fV c1 = g.fV c2 ==> c1 = c2) /\
  (!c1 c2. c1 IN D.E /\ c2 IN D.E /\ g.fE c1 = g.fE c2 ==> c1 = c2)
Proof
  rewrite_tac[me_step_def] >> strip_tac >>
  imp_res_tac fagt_3_6_c2_aux_1 >> imp_res_tac fagt_3_6_c2_aux_3 >>
  rpt conj_tac >> rpt strip_tac >>
  metis_tac[fagt_3_6_c2_aux_2]
QED

(* aux for 3.6-c2: typed pushouts over ME_TG along an injection give step facts *)
Theorem fagt_3_6_c2_aux_5a:
  !(A : (num,num) graph) tA B tB C tC D tD f g f' g'.
     is_pushout (GraphsTG ME_TG) ((A,tA),(B,tB),(C,tC),(D,tD)) (f,g) (f',g') /\
     gmor_inj A B f ==> step_facts B A C D f g f' g'
Proof
  rpt strip_tac >>
  qspecl_then [`ME_TG`,`A`,`tA`,`B`,`tB`,`C`,`tC`,`D`,`tD`,`f`,`g`,`f'`,`g'`]
    mp_tac fagt_3_37_aux_1 >>
  simp[INFINITE_NUM_UNIV, fagt_3_6_u1_aux_TG_wf]
QED

(* aux for 3.6-c2: a typed direct step gives me_step *)
Theorem fagt_3_6_c2_aux_5:
  !L tL Kc tK R tR l r (G : (num,num) graph) tG m D tD k f H tH n g.
    tdpo_step ME_TG L tL Kc tK R tR l r G tG m D tD k f H tH n g ==>
    me_step L tL Kc R tR l r G tG D tD k f m H tH g n
Proof
  rpt gen_tac >> strip_tac >>
  assume_tac fagt_3_6_c2_aux_5a >>
  fs[tdpo_step_def, is_tprod_def] >>
  `step_facts L Kc D G l k f m` by metis_tac[] >>
  `is_typed_gmor ME_TG L tL G tG m /\ is_typed_gmor ME_TG D tD G tG f`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  `step_facts R Kc D H r k g n` by metis_tac[] >>
  `is_typed_gmor ME_TG R tR H tH n /\ is_typed_gmor ME_TG D tD H tH g`
    by fs[fagt_2_16_def, GraphsTG_def] >>
  fs[me_step_def, fagt_2_6_mor_def]
QED

(* aux for 3.6-c2: a step keeps the turn edge unique *)
Theorem fagt_3_6_c2_aux_6:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n /\
  me_prod_ok L tL Kc R tR l r /\ me_inv G tG ==>
  !e1 e2. e1 IN H.E /\ e2 IN H.E /\ tH.fE e1 = 6 /\ tH.fE e2 = 6 ==> e1 = e2
Proof
  strip_tac >> drule fagt_3_6_c2_aux_4 >> strip_tac >>
  qpat_x_assum `me_inv _ _` (strip_assume_tac o REWRITE_RULE [me_inv_def]) >>
  qpat_x_assum `me_prod_ok _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [me_prod_ok_def]) >>
  rpt strip_tac >>
  `(?c. c IN D.E /\ g.fE c = e1) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e1)` by metis_tac[] >>
  `(?c. c IN D.E /\ g.fE c = e2) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e2)` by metis_tac[] >>
  rpt BasicProvers.VAR_EQ_TAC
  >- (`f.fE c = f.fE c'` by metis_tac[] >> metis_tac[])
  >- (`?b'. b' IN L.E /\ b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' = 6` by metis_tac[] >>
      `m.fE b' = f.fE c` by metis_tac[] >> metis_tac[])
  >- (`?b'. b' IN L.E /\ b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' = 6` by metis_tac[] >>
      `m.fE b' = f.fE c` by metis_tac[] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 3.6-c2: a step keeps one edge per source among types X *)
Theorem fagt_3_6_c2_aux_7:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n ==>
  !X. src_uniq G tG X /\
  (!b1 b2. b1 IN R.E /\ b2 IN R.E /\ b1 NOTIN IMAGE r.fE Kc.E /\
           b2 NOTIN IMAGE r.fE Kc.E /\ tR.fE b1 IN X /\ tR.fE b2 IN X ==>
           b1 = b2) /\
  (!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b IN X ==>
       ?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
              b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' IN X /\ L.s b' = l.fV a) ==>
  src_uniq H tH X
Proof
  strip_tac >> gen_tac >> strip_tac >> drule fagt_3_6_c2_aux_4 >> strip_tac >>
  qpat_x_assum `src_uniq G tG X` (assume_tac o REWRITE_RULE [src_uniq_def]) >>
  rewrite_tac[src_uniq_def] >> rpt strip_tac >>
  `(?c. c IN D.E /\ g.fE c = e1) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e1)` by
    (qpat_assum `!e. e IN H.E ==> _` (qspec_then `e1` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  `(?c. c IN D.E /\ g.fE c = e2) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e2)` by
    (qpat_assum `!e. e IN H.E ==> _` (qspec_then `e2` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  rpt BasicProvers.VAR_EQ_TAC
  >- (`D.s c = D.s c'` by metis_tac[] >>
      `f.fE c = f.fE c'` by metis_tac[] >> metis_tac[])
  >- (`?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
              b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' IN X /\ L.s b' = l.fV a` by metis_tac[] >>
      `k.fV a = D.s c` by metis_tac[] >>
      `m.fE b' = f.fE c` by metis_tac[] >> metis_tac[])
  >- (`?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
              b' NOTIN IMAGE l.fE Kc.E /\ tL.fE b' IN X /\ L.s b' = l.fV a` by metis_tac[] >>
      `k.fV a = D.s c` by metis_tac[] >>
      `m.fE b' = f.fE c` by metis_tac[] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 3.6-c2: a step keeps a flag loop next to every state loop beyond N *)
Theorem fagt_3_6_c2_aux_8:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n /\
  me_prod_ok L tL Kc R tR l r /\ me_inv G tG ==>
  !e. e IN H.E /\ tH.fE e IN {3;8;9} ==>
      ?e'. e' IN H.E /\ tH.fE e' = 2 /\ H.s e' = H.s e
Proof
  strip_tac >> drule fagt_3_6_c2_aux_4 >> strip_tac >>
  qpat_x_assum `me_inv _ _` (strip_assume_tac o REWRITE_RULE [me_inv_def, src_uniq_def]) >>
  qpat_x_assum `me_prod_ok _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [me_prod_ok_def]) >>
  rpt strip_tac >>
  `(?c. c IN D.E /\ g.fE c = e) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e)` by
    (qpat_assum `!e. e IN H.E ==> _` (qspec_then `e` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  rpt BasicProvers.VAR_EQ_TAC
  >- (`f.fE c IN G.E /\ tG.fE (f.fE c) IN {3;8;9}` by metis_tac[] >>
      `?e'. e' IN G.E /\ tG.fE e' = 2 /\ G.s e' = G.s (f.fE c)` by metis_tac[] >>
      `(?c'. c' IN D.E /\ f.fE c' = e') \/
       (?b. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ m.fE b = e')` by metis_tac[]
      >- (qexists_tac `g.fE c'` >> rpt BasicProvers.VAR_EQ_TAC >>
          `D.s c' = D.s c` by metis_tac[] >> metis_tac[])
      >> rpt BasicProvers.VAR_EQ_TAC >>
      `?b''. b'' IN L.E /\ b'' NOTIN IMAGE l.fE Kc.E /\
             tL.fE b'' IN {3;8;9} /\ L.s b'' = L.s b` by metis_tac[] >>
      `tG.fE (m.fE b'') = tL.fE b''` by metis_tac[] >>
      `!x:num. x IN {3;8;9} ==> x IN {1;3;8;9}` by simp[] >>
      `tG.fE (m.fE b'') IN {1;3;8;9} /\ tG.fE (f.fE c) IN {1;3;8;9}` by
        metis_tac[] >>
      `m.fE b'' = f.fE c` by metis_tac[] >> metis_tac[])
  >> `(?b2. b2 IN R.E /\ tR.fE b2 = 2 /\ R.s b2 = R.s b) \/
      (?a b'. a IN Kc.V /\ R.s b = r.fV a /\ b' IN L.E /\
              tL.fE b' IN {3;8;9} /\ L.s b' = l.fV a /\
              !b3. b3 IN L.E /\ b3 NOTIN IMAGE l.fE Kc.E ==> tL.fE b3 <> 2)`
       by (`tR.fE b IN {3;8;9}` by metis_tac[] >>
           qpat_x_assum `!b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ tR.fE b IN {3;8;9} ==> _`
             (qspec_then `b` mp_tac) >>
           impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
           disch_then ACCEPT_TAC)
  >- (qexists_tac `n.fE b2` >> metis_tac[])
  >> `?e'. e' IN G.E /\ tG.fE e' = 2 /\ G.s e' = G.s (m.fE b')` by metis_tac[] >>
  `(?c'. c' IN D.E /\ f.fE c' = e') \/
   (?b3. b3 IN L.E /\ b3 NOTIN IMAGE l.fE Kc.E /\ m.fE b3 = e')` by metis_tac[]
  >- (qexists_tac `g.fE c'` >> rpt BasicProvers.VAR_EQ_TAC >>
      `D.s c' = k.fV a` by metis_tac[] >> metis_tac[])
  >> metis_tac[]
QED

(* aux for 3.6-c2: a step keeps every crit loop at the target of the turn *)
Theorem fagt_3_6_c2_aux_9:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n /\
  me_prod_ok L tL Kc R tR l r /\ me_inv G tG ==>
  !e. e IN H.E /\ tH.fE e = 8 ==>
      ?e'. e' IN H.E /\ tH.fE e' = 6 /\ H.t e' = H.s e
Proof
  strip_tac >> drule fagt_3_6_c2_aux_4 >> strip_tac >>
  qpat_x_assum `me_inv _ _` (strip_assume_tac o REWRITE_RULE [me_inv_def, src_uniq_def]) >>
  qpat_x_assum `me_prod_ok _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [me_prod_ok_def]) >>
  rpt strip_tac >>
  `(?c. c IN D.E /\ g.fE c = e) \/ (?b. b IN R.E /\ b NOTIN IMAGE r.fE Kc.E /\ n.fE b = e)` by
    (qpat_assum `!e. e IN H.E ==> _` (qspec_then `e` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  rpt BasicProvers.VAR_EQ_TAC
  >- (`f.fE c IN G.E /\ tG.fE (f.fE c) = 8` by metis_tac[] >>
      `?e'. e' IN G.E /\ tG.fE e' = 6 /\ G.t e' = G.s (f.fE c)` by metis_tac[] >>
      `?e2. e2 IN G.E /\ tG.fE e2 = 2 /\ G.s e2 = G.s (f.fE c)` by
        (qpat_assum `!e. e IN G.E /\ tG.fE e IN {3;8;9} ==> _` irule >> simp[]) >>
      `(?c'. c' IN D.E /\ f.fE c' = e') \/
       (?b. b IN L.E /\ b NOTIN IMAGE l.fE Kc.E /\ m.fE b = e')` by metis_tac[]
      >- (qexists_tac `g.fE c'` >> rpt BasicProvers.VAR_EQ_TAC >>
          `D.t c' = D.s c` by metis_tac[] >> metis_tac[])
      >> rpt BasicProvers.VAR_EQ_TAC >>
      `?b0. b0 IN L.E /\ tL.fE b0 = 0 /\ L.s b0 = L.t b` by metis_tac[] >>
      `G.s (m.fE b0) = G.s e2` by metis_tac[] >>
      `tG.fE (m.fE b0) = 0` by metis_tac[] >>
      `0n IN {0;2} /\ 2n IN {0;2}` by simp[] >>
      `tG.fE (m.fE b0) IN {0;2} /\ tG.fE e2 IN {0;2}` by metis_tac[] >>
      `m.fE b0 = e2` by metis_tac[] >> metis_tac[DECIDE ``0n <> 2``])
  >> `?b'. b' IN R.E /\ tR.fE b' = 6 /\ R.t b' = R.s b` by metis_tac[] >>
  qexists_tac `n.fE b'` >> metis_tac[]
QED

(* aux for 3.6-c2: a step by a production with me_prod_ok keeps me_inv *)
Theorem fagt_3_6_c2_aux_10:
  me_step L tL Kc R tR l r G tG D tD k f m H tH g n /\
  me_prod_ok L tL Kc R tR l r /\ me_inv G tG ==> me_inv H tH
Proof
  strip_tac >>
  `!e1 e2. e1 IN H.E /\ e2 IN H.E /\ tH.fE e1 = 6 /\ tH.fE e2 = 6 ==> e1 = e2`
    by metis_tac[fagt_3_6_c2_aux_6] >>
  `!e. e IN H.E /\ tH.fE e IN {3;8;9} ==>
       ?e'. e' IN H.E /\ tH.fE e' = 2 /\ H.s e' = H.s e`
    by metis_tac[fagt_3_6_c2_aux_8] >>
  `!e. e IN H.E /\ tH.fE e = 8 ==>
       ?e'. e' IN H.E /\ tH.fE e' = 6 /\ H.t e' = H.s e`
    by metis_tac[fagt_3_6_c2_aux_9] >>
  `src_uniq G tG {1;3;8;9} /\ src_uniq G tG {0;2}` by fs[me_inv_def] >>
  qpat_x_assum `me_prod_ok _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [me_prod_ok_def]) >>
  `src_uniq H tH {1;3;8;9}` by
    (qpat_assum `!X. X = _ \/ X = _ ==> _`
       (qspec_then `{1;3;8;9}` (strip_assume_tac o REWRITE_RULE [])) >>
     qpat_assum `me_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     disch_then (mp_tac o MATCH_MP fagt_3_6_c2_aux_7) >>
     disch_then irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `src_uniq H tH {0;2}` by
    (qpat_assum `!X. X = _ \/ X = _ ==> _`
       (qspec_then `{0;2}` (strip_assume_tac o REWRITE_RULE [])) >>
     qpat_assum `me_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     disch_then (mp_tac o MATCH_MP fagt_3_6_c2_aux_7) >>
     disch_then irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rewrite_tac[me_inv_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 3.6-c2: close a ground goal over small numerals, guessing witnesses *)
fun me_red_tac g =
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss)
    [DISJ_IMP_THM, FORALL_AND_THM, GSYM AND_IMP_INTRO] g
fun me_solve_tac (asl, w) =
  ((me_red_tac >> NO_TAC) ORELSE
   (fn g as (_, w) =>
     if is_exists w then
       FIRST (List.tabulate (12, fn n =>
         EXISTS_TAC (numSyntax.term_of_int n) >> me_solve_tac)) g
     else if is_disj w then
       ((DISJ1_TAC >> me_solve_tac) ORELSE (DISJ2_TAC >> me_solve_tac)) g
     else if is_conj w then (CONJ_TAC >> me_solve_tac) g
     else (TRY me_red_tac >> NO_TAC) g)) (asl, w)

(* aux for 3.6-c2: the kept edges of setFlag *)
Theorem fagt_3_6_c2_aux_11a0:
  IMAGE sf_l.fE sf_K.E = {} /\ IMAGE sf_r.fE sf_K.E = {}
Proof
  simp[sf_K_def, sf_l_def, sf_r_def, IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.6-c2: setFlag satisfies me_prod_ok *)
Theorem fagt_3_6_c2_aux_11a:
  me_prod_ok sf_L sf_tL sf_K sf_R sf_tR sf_l sf_r
Proof
  PURE_REWRITE_TAC[me_prod_ok_def, fagt_3_6_c2_aux_11a0] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> conj_tac) >>
  rpt gen_tac >>
  simp_tac (srw_ss()) [sf_L_def, sf_tL_def, sf_K_def, sf_R_def, sf_tR_def, sf_l_def, sf_r_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) [] >>
  me_solve_tac
QED

(* aux for 3.6-c2: the kept edges of setTurn1 *)
Theorem fagt_3_6_c2_aux_11b0:
  IMAGE st1_l.fE st1_K.E = {0n;3n} /\ IMAGE st1_r.fE st1_K.E = {0n;3n}
Proof
  simp[st1_K_def, st1_l_def, st1_r_def, IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.6-c2: setTurn1 satisfies me_prod_ok *)
Theorem fagt_3_6_c2_aux_11b:
  me_prod_ok st1_L st1_tL st1_K st1_R st1_tR st1_l st1_r
Proof
  PURE_REWRITE_TAC[me_prod_ok_def, fagt_3_6_c2_aux_11b0] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> conj_tac) >>
  rpt gen_tac >>
  simp_tac (srw_ss()) [st1_L_def, st1_tL_def, st1_K_def, st1_R_def, st1_tR_def, st1_l_def, st1_r_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) [] >>
  me_solve_tac
QED

(* aux for 3.6-c2: the kept edges of setTurn2 *)
Theorem fagt_3_6_c2_aux_11c0:
  IMAGE st2_l.fE st2_K.E = {1n;2n} /\ IMAGE st2_r.fE st2_K.E = {1n;2n}
Proof
  simp[st2_K_def, st2_l_def, st2_r_def, IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.6-c2: setTurn2 satisfies me_prod_ok *)
Theorem fagt_3_6_c2_aux_11c:
  me_prod_ok st2_L st2_tL st2_K st2_R st2_tR st2_l st2_r
Proof
  PURE_REWRITE_TAC[me_prod_ok_def, fagt_3_6_c2_aux_11c0] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> conj_tac) >>
  rpt gen_tac >>
  simp_tac (srw_ss()) [st2_L_def, st2_tL_def, st2_K_def, st2_R_def, st2_tR_def, st2_l_def, st2_r_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) [] >>
  me_solve_tac
QED

(* aux for 3.6-c2: the kept edges of enter *)
Theorem fagt_3_6_c2_aux_11d0:
  IMAGE en_l.fE en_K.E = {6n;7n} /\ IMAGE en_r.fE en_K.E = {6n;7n}
Proof
  simp[en_K_def, en_l_def, en_r_def, IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.6-c2: enter satisfies me_prod_ok *)
Theorem fagt_3_6_c2_aux_11d:
  me_prod_ok en_L en_tL en_K en_R en_tR en_l en_r
Proof
  PURE_REWRITE_TAC[me_prod_ok_def, fagt_3_6_c2_aux_11d0] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> conj_tac) >>
  rpt gen_tac >>
  simp_tac (srw_ss()) [en_L_def, en_tL_def, en_K_def, en_R_def, en_tR_def, en_l_def, en_r_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) [] >>
  me_solve_tac
QED

(* aux for 3.6-c2: the kept edges of exit *)
Theorem fagt_3_6_c2_aux_11e0:
  IMAGE ex_l.fE ex_K.E = {} /\ IMAGE ex_r.fE ex_K.E = {}
Proof
  simp[ex_K_def, ex_l_def, ex_r_def, IMAGE_INSERT, IMAGE_EMPTY]
QED

(* aux for 3.6-c2: exit satisfies me_prod_ok *)
Theorem fagt_3_6_c2_aux_11e:
  me_prod_ok ex_L ex_tL ex_K ex_R ex_tR ex_l ex_r
Proof
  PURE_REWRITE_TAC[me_prod_ok_def, fagt_3_6_c2_aux_11e0] >>
  rpt conj_tac >>
  TRY (gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> conj_tac) >>
  rpt gen_tac >>
  simp_tac (srw_ss()) [ex_L_def, ex_tL_def, ex_K_def, ex_R_def, ex_tR_def, ex_l_def, ex_r_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) [] >>
  me_solve_tac
QED

(* aux for 3.6-c2: an iso of typed graphs read elementwise *)
Theorem fagt_3_6_c2_aux_12:
  iso (GraphsTG TG) (G,tG) (H,tH) i ==>
  (!e. e IN H.E ==> ?x. x IN G.E /\ i.fE x = e) /\
  (!x. x IN G.E ==> i.fE x IN H.E /\ tH.fE (i.fE x) = tG.fE x /\
                    H.s (i.fE x) = i.fV (G.s x) /\ H.t (i.fE x) = i.fV (G.t x)) /\
  (!x y. x IN G.E /\ y IN G.E /\ i.fE x = i.fE y ==> x = y) /\
  (!x y. x IN G.V /\ y IN G.V /\ i.fV x = i.fV y ==> x = y) /\
  (!x. x IN G.E ==> G.s x IN G.V /\ G.t x IN G.V)
Proof
  rewrite_tac[fagt_A_9_def] >> simp[GraphsTG_def] >> strip_tac >>
  fs[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def] >>
  qpat_x_assum `gmor_comp G j i = _` (strip_assume_tac o
    SIMP_RULE (srw_ss()) [gmor_comp_def, gmor_id_def, restrict_def,
                          gmor_component_equality, FUN_EQ_THM]) >>
  qpat_x_assum `gmor_comp H i j = _` (strip_assume_tac o
    SIMP_RULE (srw_ss()) [gmor_comp_def, gmor_id_def, restrict_def,
                          gmor_component_equality, FUN_EQ_THM]) >>
  `!x. x IN G.E ==> j.fE (i.fE x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `!x. (if x IN G.E then j.fE _ else _) = _` (qspec_then `x` mp_tac) >>
     simp[]) >>
  `!x. x IN G.V ==> j.fV (i.fV x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `!x. (if x IN G.V then j.fV _ else _) = _` (qspec_then `x` mp_tac) >>
     simp[]) >>
  `!x. x IN H.E ==> i.fE (j.fE x) = x` by
    (rpt strip_tac >>
     qpat_x_assum `!x. (if x IN H.E then i.fE _ else _) = _` (qspec_then `x` mp_tac) >>
     simp[]) >>
  fs[fagt_2_1_def] >> rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 3.6-c2: an iso keeps src_uniq *)
Theorem fagt_3_6_c2_aux_13a:
  iso (GraphsTG TG) (G,tG) (H,tH) i ==>
  !X. src_uniq G tG X ==> src_uniq H tH X
Proof
  strip_tac >> drule fagt_3_6_c2_aux_12 >> strip_tac >>
  rewrite_tac[src_uniq_def] >> rpt strip_tac >>
  `?x1. x1 IN G.E /\ i.fE x1 = e1` by metis_tac[] >>
  `?x2. x2 IN G.E /\ i.fE x2 = e2` by metis_tac[] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `G.s x1 = G.s x2` by metis_tac[] >>
  `tG.fE x1 IN X /\ tG.fE x2 IN X` by metis_tac[] >>
  metis_tac[]
QED

(* aux for 3.6-c2: an iso keeps me_inv *)
Theorem fagt_3_6_c2_aux_13:
  iso (GraphsTG TG) (G,tG) (H,tH) i /\ me_inv G tG ==> me_inv H tH
Proof
  strip_tac >> drule fagt_3_6_c2_aux_13a >> strip_tac >>
  drule fagt_3_6_c2_aux_12 >> strip_tac >>
  qpat_x_assum `me_inv G tG` (strip_assume_tac o REWRITE_RULE [me_inv_def]) >>
  rewrite_tac[me_inv_def] >> rpt conj_tac
  >- (rpt strip_tac >>
      `?x1. x1 IN G.E /\ i.fE x1 = e1` by metis_tac[] >>
      `?x2. x2 IN G.E /\ i.fE x2 = e2` by metis_tac[] >>
      rpt BasicProvers.VAR_EQ_TAC >> metis_tac[])
  >- (first_x_assum irule >> first_assum ACCEPT_TAC)
  >- (first_x_assum irule >> first_assum ACCEPT_TAC)
  >- (rpt strip_tac >>
      `?x. x IN G.E /\ i.fE x = e` by metis_tac[] >>
      rpt BasicProvers.VAR_EQ_TAC >>
      `tG.fE x IN {3;8;9}` by metis_tac[] >>
      `?e'. e' IN G.E /\ tG.fE e' = 2 /\ G.s e' = G.s x` by metis_tac[] >>
      qexists_tac `i.fE e'` >> metis_tac[])
  >> rpt strip_tac >>
  `?x. x IN G.E /\ i.fE x = e` by metis_tac[] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `tG.fE x = 8` by metis_tac[] >>
  `?e'. e' IN G.E /\ tG.fE e' = 6 /\ G.t e' = G.s x` by metis_tac[] >>
  qexists_tac `i.fE e'` >> metis_tac[]
QED

(* aux for 3.6-c2: every graph derivable from S satisfies me_inv *)
Theorem fagt_3_6_c2_aux_14:
  !GG HH. tgt_star ME_TG ME_prods GG HH ==>
          me_inv (FST GG) (SND GG) ==> me_inv (FST HH) (SND HH)
Proof
  rewrite_tac[tgt_star_def] >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt gen_tac >> strip_tac >> strip_tac >> first_x_assum irule >>
  PairCases_on `GG` >> PairCases_on `GG'` >> fs[]
  >- (fs[tgt_direct_def] >> drule fagt_3_6_c2_aux_5 >> strip_tac >>
      qpat_x_assum `me_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn th =>
        assume_tac th >> irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          fagt_3_6_c2_aux_10) th)) >>
      simp[] >>
      qpat_x_assum `_ IN ME_prods` mp_tac >>
      rewrite_tac[ME_prods_def, ME_setFlag_def, ME_setTurn1_def, ME_setTurn2_def,
                  ME_enter_def, ME_exit_def, IN_INSERT, NOT_IN_EMPTY, pairTheory.PAIR_EQ] >>
      strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      simp[fagt_3_6_c2_aux_11a, fagt_3_6_c2_aux_11b, fagt_3_6_c2_aux_11c,
           fagt_3_6_c2_aux_11d, fagt_3_6_c2_aux_11e])
  >> metis_tac[fagt_3_6_c2_aux_13]
QED

(* aux for 3.6-c2: the start graph satisfies me_inv *)
Theorem fagt_3_6_c2_aux_15:
  me_inv sf_S sf_tS
Proof
  rewrite_tac[me_inv_def, src_uniq_def] >>
  simp_tac (srw_ss()) [sf_S_def, sf_tS_def] >>
  rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FULL_SIMP_TAC (std_ss ++ numSimps.REDUCE_ss) []
QED

(* Claim 3.6-c2 p42 l23 | deps: Def 3.4, Ex 3.6, Constr 3.6-u1 | proof: own *)
Theorem fagt_3_6_c2:
  !G tG. (G,tG) IN typed_graph_language ME_TG ME_prods sf_S sf_tS ==>
    !e1 e2. e1 IN G.E /\ e2 IN G.E /\ tG.fE e1 = 8 /\ tG.fE e2 = 8 ==>
            e1 = e2
Proof
  rpt gen_tac >> simp[typed_graph_language_def] >> strip_tac >>
  drule fagt_3_6_c2_aux_14 >> simp[fagt_3_6_c2_aux_15] >>
  rewrite_tac[me_inv_def, src_uniq_def] >> strip_tac >> rpt strip_tac >>
  `?t1. t1 IN G.E /\ tG.fE t1 = 6 /\ G.t t1 = G.s e1` by metis_tac[] >>
  `?t2. t2 IN G.E /\ tG.fE t2 = 6 /\ G.t t2 = G.s e2` by metis_tac[] >>
  `t1 = t2` by metis_tac[] >>
  `8n IN {1;3;8;9}` by REWRITE_TAC[IN_INSERT] >>
  metis_tac[]
QED
