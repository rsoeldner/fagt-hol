Theory graph3_37b

Ancestors graph3_37a graph2_1 graph2_2 graph2_3 graph3_1 graph3_2 graph3_18 graph3_48c2 graph3_36u1 catA_1 pred_set

(* aux for 3.37: m is an injective match into (G,tG) that satisfies the NACs NS *)
Definition g337_msat_def:
  g337_msat TG NS (L : ('v,'e) graph) tL (G : ('v,'e) graph) tG m <=>
    gmor_inj L G m /\ is_typed_gmor TG L tL G tG m /\
    !N tN x. (N,tN,x) IN NS ==>
      ~(?q. gmor_inj N G q /\ is_typed_gmor TG N tN G tG q /\
            gmor_comp L q x = m)
End

(* aux for 3.37: the pairs (p, NAC-satisfying injective match of p into G) of layer k *)
Definition g337_pm_def:
  g337_pm TG P pl NACp k (G : ('v,'e) graph) tG =
    {(p,m) | p IN P /\ pl p = k /\
             g337_msat TG (NACp p) (FST (FST p)) (SND (FST p)) G tG m}
End

(* aux for 3.37: finitely many extensional maps from a finite set into a finite set *)
Theorem fagt_3_37_aux_7:
  !(X : 'a set). FINITE X ==> !(A : 'b set). FINITE A ==>
    FINITE {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}
Proof
  Induct_on `FINITE X` >> rpt strip_tac
  >- (`{f | (!x. x IN {} ==> f x IN A) /\ (!x. x NOTIN {} ==> f x = ARB)} =
       {(\x. ARB)}` by (simp[EXTENSION, FUN_EQ_THM] >> metis_tac[]) >>
      simp[])
  >- (first_x_assum drule >> strip_tac >>
      `FINITE (IMAGE (\(a,f). (e =+ a) f) (A CROSS
         {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)}))`
        by (irule IMAGE_FINITE >> irule FINITE_CROSS >> metis_tac[]) >>
      irule SUBSET_FINITE_I >>
      qexists_tac `IMAGE (\(a,f). (e =+ a) f) (A CROSS
         {f | (!x. x IN X ==> f x IN A) /\ (!x. x NOTIN X ==> f x = ARB)})` >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rw[SUBSET_DEF] >> simp[PULL_EXISTS, pairTheory.EXISTS_PROD] >>
      qexistsl_tac [`x e`, `(e =+ ARB) x`] >>
      rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >>
      gvs[] >> metis_tac[])
QED

(* aux for 3.37: finitely many morphisms between finite graphs *)
Theorem fagt_3_37_aux_8:
  !(L : ('v,'e) graph) (G : ('v,'e) graph).
    g336_fin_graph L /\ g336_fin_graph G ==> FINITE {m | is_gmor L G m}
Proof
  rw[g336_fin_graph_def] >>
  irule SUBSET_FINITE_I >>
  qexists_tac `IMAGE (\(a,b). <| fV := a ; fE := b |>)
     ({f | (!x. x IN L.V ==> f x IN G.V) /\ (!x. x NOTIN L.V ==> f x = ARB)} CROSS
      {f | (!x. x IN L.E ==> f x IN G.E) /\ (!x. x NOTIN L.E ==> f x = ARB)})` >>
  conj_tac
  >- (irule IMAGE_FINITE >> irule FINITE_CROSS >> simp[fagt_3_37_aux_7])
  >> rw[SUBSET_DEF, pairTheory.EXISTS_PROD] >>
  qexistsl_tac [`x.fV`,`x.fE`] >> fs[fagt_2_4_def, gmor_component_equality]
QED

(* aux for 3.37: finitely many pairs (p, match) for a finite graph and finitely many finite left-hand sides *)
Theorem fagt_3_37_aux_9:
  !TG P pl NACp k (G : ('v,'e) graph) tG.
    FINITE P /\ g336_fin_graph G /\ (!p. p IN P ==> g336_fin_graph (FST (FST p))) ==>
    FINITE (g337_pm TG P pl NACp k G tG)
Proof
  rpt strip_tac >>
  irule SUBSET_FINITE_I >>
  qexists_tac `BIGUNION (IMAGE (\p. IMAGE (\m. (p,m)) {m | is_gmor (FST (FST p)) G m}) P)` >>
  conj_tac
  >- (simp[FINITE_BIGUNION_EQ, PULL_EXISTS] >> rpt strip_tac >>
      irule fagt_3_37_aux_8 >> simp[])
  >> simp[SUBSET_DEF, g337_pm_def, PULL_EXISTS, g337_msat_def, fagt_2_4_inj_def]
QED

(* aux for 3.37: a match into H whose image lies in the image of the injective h : G -> H is a match into G *)
Theorem fagt_3_37_aux_10:
  !TG (L : ('v,'e) graph) tL (G : ('v,'e) graph) tG (H : ('v,'e) graph) tH h m'.
    wf_graph L /\ wf_graph G /\
    gmor_inj G H h /\ is_typed_gmor TG G tG H tH h /\
    gmor_inj L H m' /\ is_typed_gmor TG L tL H tH m' /\
    (!v. v IN L.V ==> ?z. z IN G.V /\ h.fV z = m'.fV v) /\
    (!e. e IN L.E ==> ?z. z IN G.E /\ h.fE z = m'.fE e) ==>
    ?m. gmor_inj L G m /\ is_typed_gmor TG L tL G tG m /\ gmor_comp L h m = m'
Proof
  rpt strip_tac >>
  qabbrev_tac `iv = \x. @z. z IN G.V /\ h.fV z = m'.fV x` >>
  qabbrev_tac `ie = \x. @z. z IN G.E /\ h.fE z = m'.fE x` >>
  `!x. x IN L.V ==> iv x IN G.V /\ h.fV (iv x) = m'.fV x` by
    (gen_tac >> strip_tac >> simp[Abbr `iv`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `!x. x IN L.E ==> ie x IN G.E /\ h.fE (ie x) = m'.fE x` by
    (gen_tac >> strip_tac >> simp[Abbr `ie`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  qexists_tac `<| fV := restrict L.V iv ; fE := restrict L.E ie |>` >>
  `is_gmor G H h /\ is_gmor L H m'` by fs[fagt_2_4_inj_def] >>
  qspecl_then [`L`,`G`,`H`,`h`,`m'`,`iv`,`ie`] mp_tac fagt_3_18_aux_lift >>
  (impl_tac >- (asm_rewrite_tac[] >> fs[fagt_2_4_inj_def] >> metis_tac[])) >>
  strip_tac >>
  qpat_x_assum `gmor_comp _ _ _ = _` (fn th => rewrite_tac[th]) >>
  asm_rewrite_tac[fagt_2_4_inj_def, fagt_2_6_mor_def] >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (qpat_x_assum `gmor_inj _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def])) >>
  rpt (qpat_x_assum `is_typed_gmor _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def])) >>
  rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
  rpt (qpat_x_assum `wf_graph _` kall_tac) >>
  simp_tac (srw_ss()) [restrict_def] >> metis_tac[]
QED

(* aux for 3.37: composition of injective typed morphisms, graphs of different element types *)
Theorem fagt_3_37_aux_comp:
  !TG (A : ('v1,'e1) graph) tA (B : ('v2,'e2) graph) tB (Cc : ('v3,'e3) graph) tC f g.
    gmor_inj A B f /\ gmor_inj B Cc g /\
    is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG B tB Cc tC g /\
    (!e. e IN A.E ==> A.s e IN A.V /\ A.t e IN A.V) ==>
    gmor_inj A Cc (gmor_comp A g f) /\
    is_typed_gmor TG A tA Cc tC (gmor_comp A g f)
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor A Cc (gmor_comp A g f)` by
    (fs[fagt_2_4_inj_def, fagt_2_4_def, gmor_comp_def, restrict_def]) >>
  rpt (qpat_x_assum `gmor_inj _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_4_inj_def])) >>
  rpt (qpat_x_assum `is_typed_gmor _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [fagt_2_6_mor_def])) >>
  `(!v. v IN A.V ==> f.fV v IN B.V) /\ (!e. e IN A.E ==> f.fE e IN B.E)` by
    (qpat_x_assum `is_gmor A B f` mp_tac >> simp[fagt_2_4_def]) >>
  asm_rewrite_tac[fagt_2_4_inj_def, fagt_2_6_mor_def] >>
  rpt (qpat_x_assum `is_gmor _ _ _` kall_tac) >>
  simp[gmor_comp_def, restrict_def] >> metis_tac[]
QED

(* aux for 3.37: associativity of composition, graphs of different element types *)
Theorem fagt_3_37_aux_assoc:
  !(L : ('v1,'e1) graph) (N : ('v2,'e2) graph)
     (x : ('v1,'v2,'e1,'e2) gmor) (q : ('v2,'v3,'e2,'e3) gmor) (h : ('v3,'v4,'e3,'e4) gmor).
    is_gmor L N x ==>
    gmor_comp L (gmor_comp N h q) x = gmor_comp L h (gmor_comp L q x)
Proof
  rpt strip_tac >>
  `(!v. v IN L.V ==> x.fV v IN N.V) /\ (!e. e IN L.E ==> x.fE e IN N.E)` by
    fs[fagt_2_4_def] >>
  simp[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >> rw[]
QED

(* aux for 3.37: an injective match pulled back along the injective h keeps satisfying the NACs *)
Theorem fagt_3_37_aux_11:
  !TG (NS : (('v2,'e2) graph # ('v2,'vt,'e2,'et) gmor # ('v,'v2,'e,'e2) gmor) set)
     (L : ('v,'e) graph) tL (G : ('v,'e) graph) tG (H : ('v,'e) graph) tH h m.
    wf_graph L /\ wf_graph G /\ wf_graph H /\
    gmor_inj G H h /\ is_typed_gmor TG G tG H tH h /\
    gmor_inj L G m /\ is_typed_gmor TG L tL G tG m /\
    (!N tN x. (N,tN,x) IN NS ==> wf_graph N /\ is_gmor L N x) /\
    g337_msat TG NS L tL H tH (gmor_comp L h m) ==>
    g337_msat TG NS L tL G tG m
Proof
  rewrite_tac[g337_msat_def] >> rpt strip_tac >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  first_x_assum drule >> rewrite_tac[] >>
  qexists_tac `gmor_comp N h q` >>
  `wf_graph N /\ is_gmor L N x` by metis_tac[] >>
  `!e. e IN N.E ==> N.s e IN N.V /\ N.t e IN N.V` by fs[fagt_2_1_def] >>
  `gmor_inj N H (gmor_comp N h q) /\ is_typed_gmor TG N tN H tH (gmor_comp N h q)` by
    (match_mp_tac fagt_3_37_aux_comp >> qexistsl_tac [`G`,`tG`] >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `gmor_comp L q x = m` (SUBST1_TAC o SYM) >>
  irule fagt_3_37_aux_assoc >> first_assum ACCEPT_TAC
QED

(* aux for 3.37: after a step with the NAC n : L -> N, n' : N -> R, the old match followed by h violates that NAC *)
Theorem fagt_3_37_aux_12:
  !TG (NS : (('v2,'e2) graph # ('v2,'vt,'e2,'et) gmor # ('v,'v2,'e,'e2) gmor) set)
     (L : ('v,'e) graph) tL (Kc : ('v,'e) graph) (R : ('v,'e) graph) tR
     (G : ('v,'e) graph) (H : ('v,'e) graph) tH l r h m n N tN x n'.
    wf_graph L /\ wf_graph N /\ wf_graph R /\ wf_graph H /\
    (N,tN,x) IN NS /\ is_gmor L N x /\
    is_typed_gmor TG N tN R tR n' /\ gmor_inj N R n' /\
    is_typed_gmor TG R tR H tH n /\ gmor_inj R H n /\
    is_gmor L G m /\
    (!b. b IN L.V ==> ?a. a IN Kc.V /\ l.fV a = b) /\
    (!b. b IN L.E ==> ?a. a IN Kc.E /\ l.fE a = b) /\
    (!v. v IN Kc.V ==> n'.fV (x.fV (l.fV v)) = r.fV v) /\
    (!e. e IN Kc.E ==> n'.fE (x.fE (l.fE e)) = r.fE e) /\
    (!a. a IN Kc.V ==> h.fV (m.fV (l.fV a)) = n.fV (r.fV a)) /\
    (!a. a IN Kc.E ==> h.fE (m.fE (l.fE a)) = n.fE (r.fE a)) ==>
    ~g337_msat TG NS L tL H tH (gmor_comp L h m)
Proof
  rewrite_tac[g337_msat_def] >> rpt strip_tac >>
  first_x_assum drule >> rewrite_tac[] >>
  qexists_tac `gmor_comp N n n'` >>
  `!e. e IN N.E ==> N.s e IN N.V /\ N.t e IN N.V` by fs[fagt_2_1_def] >>
  `gmor_inj N H (gmor_comp N n n') /\ is_typed_gmor TG N tN H tH (gmor_comp N n n')` by
    (match_mp_tac fagt_3_37_aux_comp >> qexistsl_tac [`R`,`tR`] >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  `(!b. b IN L.V ==> x.fV b IN N.V) /\ (!b. b IN L.E ==> x.fE b IN N.E)`
       by (qpat_x_assum `is_gmor L N x` mp_tac >> simp[fagt_2_4_def]) >>
  simp[gmor_comp_def, restrict_def, gmor_component_equality, FUN_EQ_THM] >>
  rw[] >> metis_tac[]
QED
