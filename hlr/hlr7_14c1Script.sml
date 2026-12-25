Theory hlr7_14c1

Ancestors hlr7_14c2 hlr7_12c1 hlr7_11 hlr7_6 hlr7_2 graph3_20 agraph11_11 graph2_3 graph2_2 graph2_1 catA_1 pred_set

(* aux for 7.14-c1: a graph morphism given by vertex and edge maps on G *)
Definition e714_mor_def:
  e714_mor (G : (num,num) graph) fv fe =
    <| fV := restrict G.V fv ; fE := restrict G.E fe |>
End

(* aux for 7.14-c1: a morphism of Graphs as a morphism of the tagged category *)
Definition e714_tg_def:
  e714_tg (A : (num,num) graph) (B : (num,num) graph) (f : (num,num,num,num) gmor) =
    (A,(f,B))
End

(* aux for 7.14-c1: S1 = R + P, the node v of P is 0 *)
Definition e714_S1_def:
  e714_S1 = <| V := {0n;1;2}; E := {0n}; s := (\e. 1n); t := (\e. 2n) |>
End

(* aux for 7.14-c1: S4 = ({u,v},{e}) with u = 4 and e a loop at u *)
Definition e714_S4_def:
  e714_S4 = <| V := {0n;4}; E := {0n}; s := (\e. 4n); t := (\e. 4n) |>
End

(* aux for 7.14-c1: S5 = ({u},{e}) with e a loop at u *)
Definition e714_S5_def:
  e714_S5 = <| V := {4n}; E := {0n}; s := (\e. 4n); t := (\e. 4n) |>
End

(* aux for 7.14-c1: the graph S_j of the j-th gluing *)
Definition e714_S_def:
  e714_S (j : num) =
    if j = 1 then e714_S1 else if j = 2 \/ j = 3 then c714_R
    else if j = 4 then e714_S4 else e714_S5
End

(* aux for 7.14-c1: the morphism s_j : R -> S_j *)
Definition e714_s_def:
  e714_s (j : num) =
    if j <= 3 then e714_mor c714_R (\x. x) (\x. x)
    else e714_mor c714_R (\x. 4) (\x. x)
End

(* aux for 7.14-c1: p_j(v), the image of the node of P in S_j *)
Definition e714_pv_def:
  e714_pv (j : num) =
    if j = 1 then 0n else if j = 2 then 1 else if j = 3 then 2
    else if j = 4 then 0 else 4
End

(* aux for 7.14-c1: the morphism p_j : P -> S_j *)
Definition e714_p_def:
  e714_p (j : num) = e714_mor c714_P (\x. e714_pv j) (\x. x)
End

(* aux for 7.14-c1: T_j, the graph S_j with a new loop 1 at p_j(v) *)
Definition e714_T_def:
  e714_T (j : num) =
    <| V := (e714_S j).V; E := (e714_S j).E UNION {1};
       s := (\e. if e = 1 then e714_pv j else (e714_S j).s e);
       t := (\e. if e = 1 then e714_pv j else (e714_S j).t e) |>
End

(* aux for 7.14-c1: the inclusion t_j : S_j -> T_j *)
Definition e714_t_def:
  e714_t (j : num) = e714_mor (e714_S j) (\x. x) (\x. x)
End

(* aux for 7.14-c1: q_j : C -> T_j, the loop of C onto the new loop *)
Definition e714_q_def:
  e714_q (j : num) = e714_mor c714_C (\x. e714_pv j) (\x. 1)
End

(* aux for 7.14-c1: t_52 : T_5 -> C, identifying the two loops of T_5 *)
Definition e714_t52_def:
  e714_t52 = e714_mor (e714_T 5) (\x. 0) (\x. 0)
End

(* aux for 7.14-c1: the index of the j-th gluing *)
Definition e714_ix_def:
  e714_ix (j : num) =
    INR (e714_S j, e714_tg c714_R (e714_S j) (e714_s j),
         e714_tg c714_P (e714_S j) (e714_p j)) : num + ((num,num) graph # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph) # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph))
End

(* aux for 7.14-c1: the index of the quotient id : T_j -> T_j *)
Definition e714_jx_def:
  e714_jx (j : num) =
    INR (e714_T j, e714_tg (e714_T j) (e714_T j) (gmor_id (e714_T j)),
         e714_tg (e714_T j) (e714_T j) (gmor_id (e714_T j))) : num + ((num,num) graph # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph) # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph))
End

(* aux for 7.14-c1: the index of the quotient t_52 : T_5 -> C *)
Definition e714_jx52_def:
  e714_jx52 =
    INR (c714_C, e714_tg (e714_T 5) c714_C e714_t52, e714_tg (e714_T 5) c714_C e714_t52) : num + ((num,num) graph # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph) # ((num,num) graph # (num,num,num,num) gmor # (num,num) graph))
End

(* aux for 7.14-c1: the index set of the j-th atom *)
Definition e714_I_def:
  e714_I (j : num) = if j <= 4 then {e714_jx j} else {e714_jx 5; e714_jx52}
End

(* aux for 7.14-c1: the target graph of the i-th morphism of the j-th atom *)
Definition e714_cf_def:
  e714_cf (j : num) i = if j = 5 /\ i = e714_jx52 then c714_C else e714_T j
End

(* aux for 7.14-c1: the i-th morphism of the j-th atom, t_j or t_52 o t_5 *)
Definition e714_xf_def:
  e714_xf (j : num) i =
    if j = 5 /\ i = e714_jx52 then gmor_comp e714_S5 e714_t52 (e714_t 5) else e714_t j
End

(* aux for 7.14-c1: the atom P(s_j, t_j), for j = 5 the atom P(s_5, t_5 \/ t_52 o t_5) *)
Definition e714_atom_def:
  e714_atom (j : num) =
    acon_atom (e714_I j) (e714_S j) (e714_tg c714_R (e714_S j) (e714_s j))
      (e714_cf j) (\i. e714_tg (e714_S j) (e714_cf j i) (e714_xf j i))
End

(* aux for 7.14-c1: the condition /\_{j<=4} P(s_j,t_j) /\ P(s_5, t_5 \/ t_52 o t_5) *)
Definition e714_acc_def:
  e714_acc =
    acon_conj {e714_ix 1; e714_ix 2; e714_ix 3; e714_ix 4; e714_ix 5}
      (\x. if x = e714_ix 1 then e714_atom 1 else if x = e714_ix 2 then e714_atom 2
           else if x = e714_ix 3 then e714_atom 3 else if x = e714_ix 4 then e714_atom 4
           else e714_atom 5)
End

(* aux for 7.14-c1: the five gluings are graphs, s_j and p_j morphisms, p_j injective, jointly surjective *)
Theorem e714_aux_1:
  !j. 1 <= j /\ j <= 5 ==>
      wf_graph (e714_S j) /\ is_gmor c714_R (e714_S j) (e714_s j) /\
      gmor_inj c714_P (e714_S j) (e714_p j) /\
      IMAGE (e714_s j).fV c714_R.V UNION IMAGE (e714_p j).fV c714_P.V = (e714_S j).V /\
      IMAGE (e714_s j).fE c714_R.E UNION IMAGE (e714_p j).fE c714_P.E = (e714_S j).E
Proof
  rpt strip_tac >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >> gvs[] >>
  rw[e714_S_def, e714_s_def, e714_p_def, e714_pv_def, fagt_2_1_def, fagt_2_4_inj_def,
     fagt_2_4_def, e714_mor_def, restrict_def, c714_R_def, c714_P_def, e714_S1_def,
     e714_S4_def, e714_S5_def, EXTENSION] >>
  metis_tac[]
QED

(* aux for 7.14-c1: T_j is a graph, t_j and q_j are injective *)
Theorem e714_aux_2:
  !j. 1 <= j /\ j <= 5 ==>
      wf_graph (e714_T j) /\ gmor_inj (e714_S j) (e714_T j) (e714_t j) /\
      gmor_inj c714_C (e714_T j) (e714_q j)
Proof
  gen_tac >> strip_tac >>
  `wf_graph (e714_S j)` by metis_tac[e714_aux_1] >>
  `e714_pv j IN (e714_S j).V /\ 1 NOTIN (e714_S j).E` by
    (`j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >> gvs[] >>
     EVAL_TAC) >>
  qpat_x_assum `1 <= j` kall_tac >> qpat_x_assum `j <= 5` kall_tac >>
  rpt conj_tac >>
  simp[fagt_2_1_def, fagt_2_4_inj_def, fagt_2_4_def, e714_T_def, e714_t_def, e714_q_def,
       e714_mor_def, restrict_def, c714_C_def] >>
  fs[fagt_2_1_def] >> rw[] >> fs[] >> metis_tac[]
QED

(* aux for 7.14-c1: t_52 is a morphism, t_52 o t_5 and t_52 o q_5 are injective *)
Theorem e714_aux_2b:
  is_gmor (e714_T 5) c714_C e714_t52 /\
  gmor_inj e714_S5 c714_C (gmor_comp e714_S5 e714_t52 (e714_t 5)) /\
  gmor_inj c714_C c714_C (gmor_comp c714_C e714_t52 (e714_q 5))
Proof
  `e714_T 5 = <| V := {4}; E := {0;1}; s := (\e. 4); t := (\e. 4) |>` by
    (rw[e714_T_def, e714_S_def, e714_pv_def, e714_S5_def, FUN_EQ_THM, EXTENSION] >>
     rw[] >> decide_tac) >>
  `e714_S 5 = e714_S5` by rw[e714_S_def] >>
  simp[fagt_2_4_inj_def, fagt_2_4_def, e714_t52_def, e714_t_def, e714_q_def, gmor_comp_def,
       e714_mor_def, restrict_def, c714_C_def, e714_S5_def, e714_pv_def] >>
  rw[] >> fs[]
QED

(* aux for 7.14-c1: a tagged atom of Graphs in terms of graph morphisms *)
Theorem e714_aux_3:
  !(L : (num,num) graph) G m I X x (cf : 'i -> (num,num) graph) xf.
    acon_sat (tag_cat Graphs) (tag_mono Graphs) L G (L,(m,G))
      (acon_atom I X (L,(x,X)) cf (\i. (X,(xf i,cf i)))) <=>
    wf_graph L /\ wf_graph G /\ is_gmor L G m /\ wf_graph X /\ is_gmor L X x /\
    (!i. i IN I ==> wf_graph (cf i) /\ is_gmor X (cf i) (xf i)) /\
    (!p. gmor_inj X G p /\ gmor_comp L p x = m ==>
         ?i q. i IN I /\ gmor_inj (cf i) G q /\ gmor_comp X q (xf i) = p)
Proof
  rpt gen_tac >>
  `(!G : (num,num) graph. G IN Graphs.obj <=> wf_graph G) /\
   (!(A : (num,num) graph) B f. f IN Graphs.hom A B <=> is_gmor A B f) /\
   (!(A : (num,num) graph) B Cc g f. Graphs.comp A B Cc g f = gmor_comp A g f)` by
    simp[Graphs_def] >>
  `!(G1 : (num,num) graph) G2 f. wf_graph G1 /\ wf_graph G2 ==>
      (is_gmor G1 G2 f /\ mono Graphs G1 G2 f <=> gmor_inj G1 G2 f)` by
    (rpt strip_tac >> simp[c714_aux_4] >> metis_tac[fagt_2_4_inj_def]) >>
  simp[fagt_7_6_def, fagt_11_11_aux_1, tag_mono_def, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac >> fs[]
  >- (`is_gmor X G p /\ mono Graphs X G p` by metis_tac[] >>
      first_x_assum drule_all >> strip_tac >> metis_tac[])
  >> `gmor_inj X G f` by metis_tac[] >>
  first_x_assum drule_all >> strip_tac >> metis_tac[fagt_2_4_inj_def]
QED

(* aux for 7.14-c1: the five gluing indices are pairwise different *)
Theorem e714_aux_4:
  !j k. 1 <= j /\ j <= 5 /\ 1 <= k /\ k <= 5 ==> (e714_ix j = e714_ix k <=> j = k)
Proof
  rpt strip_tac >> eq_tac >> simp[] >> strip_tac >>
  pop_assum (mp_tac o Q.AP_TERM `\x. ((FST (SND (SND (SND (OUTR x))))).fV 0,
                                      4 IN (FST (OUTR x)).V)`) >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
  `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
  gvs[e714_ix_def, e714_tg_def, e714_p_def, e714_mor_def, restrict_def, c714_P_def,
      e714_pv_def, e714_S_def, e714_S1_def, e714_S4_def, e714_S5_def, c714_R_def]
QED

(* aux for 7.14-c1: the explicit condition holds iff each of its five atoms holds *)
Theorem e714_aux_5:
  !H n.
    acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H)) e714_acc <=>
    wf_graph H /\ is_gmor c714_R H n /\
    !j. 1 <= j /\ j <= 5 ==>
        acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H)) (e714_atom j)
Proof
  rpt gen_tac >>
  `!k. 1 <= k /\ k <= 5 ==>
       (if e714_ix k = e714_ix 1 then e714_atom 1 else if e714_ix k = e714_ix 2 then e714_atom 2
        else if e714_ix k = e714_ix 3 then e714_atom 3 else if e714_ix k = e714_ix 4 then e714_atom 4
        else e714_atom 5) = e714_atom k` by
    (rpt strip_tac >> `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
     gvs[e714_aux_4]) >>
  `wf_graph c714_R` by simp[c714_aux_1] >>
  `!P. (!x. x IN {e714_ix 1; e714_ix 2; e714_ix 3; e714_ix 4; e714_ix 5} ==> P x) <=>
       (!k. 1 <= k /\ k <= 5 ==> P (e714_ix k))` by
    (rw[] >> eq_tac >> rw[]
     >- (`k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >> gvs[])
     >> metis_tac[DECIDE ``1 <= 1n /\ 1 <= 2n /\ 1 <= 3n /\ 1 <= 4n /\ 1 <= 5n /\
                           1n <= 5 /\ 2n <= 5 /\ 3n <= 5 /\ 4n <= 5 /\ 5n <= 5``]) >>
  `(!G : (num,num) graph. G IN Graphs.obj <=> wf_graph G) /\
   (!(A : (num,num) graph) B f. f IN Graphs.hom A B <=> is_gmor A B f)` by
    simp[Graphs_def] >>
  simp[e714_acc_def, fagt_7_6_def, fagt_11_11_aux_1] >>
  eq_tac >> rw[] >>
  TRY (qpat_x_assum `!j. _ ==> acon_sat _ _ _ _ _ _` (qspec_then `k` mp_tac) >>
       `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
       rpt (qpat_x_assum `!P. _` kall_tac) >> gvs[e714_aux_4] >> NO_TAC) >>
  qpat_x_assum `!k. _ ==> acon_sat _ _ _ _ _ _` (qspec_then `j` mp_tac) >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
  rpt (qpat_x_assum `!P. _` kall_tac) >> gvs[e714_aux_4]
QED

(* aux for 7.14-c1: a composite equals a morphism when it does on the items of the source *)
Theorem e714_aux_6:
  !(G : (num,num) graph) (H : (num,num) graph) p q f.
    is_gmor G H p ==>
    (gmor_comp G q f = p <=>
     (!v. v IN G.V ==> q.fV (f.fV v) = p.fV v) /\
     (!e. e IN G.E ==> q.fE (f.fE e) = p.fE e))
Proof
  rpt strip_tac >> eq_tac >> strip_tac
  >- (pop_assum (SUBST1_TAC o SYM) >> simp[gmor_comp_def, restrict_def])
  >> rw[gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def] >>
  rw[] >> fs[fagt_2_4_def]
QED

(* aux for 7.14-c1: G0 with a new loop d at w *)
Definition e714_addloop_def:
  e714_addloop (G0 : (num,num) graph) w d =
    <| V := G0.V; E := G0.E UNION {d};
       s := (\e. if e = d then w else G0.s e); t := (\e. if e = d then w else G0.t e) |>
End

(* aux for 7.14-c1: T_j is S_j with the loop 1 at p_j(v) *)
Theorem e714_aux_T:
  !j. e714_T j = e714_addloop (e714_S j) (e714_pv j) 1
Proof
  rw[e714_T_def, e714_addloop_def]
QED

(* aux for 7.14-c1: an injective G0 -> H extends to G0 plus a loop when the image point has a fresh loop *)
Theorem e714_aux_7a:
  !(G0 : (num,num) graph) (H : (num,num) graph) w d p e.
    wf_graph G0 /\ w IN G0.V /\ d NOTIN G0.E /\ gmor_inj G0 H p /\
    e IN H.E /\ H.s e = p.fV w /\ H.t e = p.fV w /\
    (!e0. e0 IN G0.E ==> p.fE e0 <> e) ==>
    gmor_inj (e714_addloop G0 w d) H
      <| fV := restrict G0.V p.fV;
         fE := restrict (G0.E UNION {d}) (\x. if x = d then e else p.fE x) |> /\
    gmor_comp G0 <| fV := restrict G0.V p.fV;
                   fE := restrict (G0.E UNION {d}) (\x. if x = d then e else p.fE x) |>
      (e714_mor G0 (\x. x) (\x. x)) = p
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor G0 H p` by fs[fagt_2_4_inj_def] >>
  `(!v. v IN G0.V ==> p.fV v IN H.V) /\ (!x. x IN G0.E ==> p.fE x IN H.E) /\
   (!x. x IN G0.E ==> p.fV (G0.s x) = H.s (p.fE x)) /\
   (!x. x IN G0.E ==> p.fV (G0.t x) = H.t (p.fE x)) /\
   (!v1 v2. v1 IN G0.V /\ v2 IN G0.V /\ p.fV v1 = p.fV v2 ==> v1 = v2) /\
   (!e1 e2. e1 IN G0.E /\ e2 IN G0.E /\ p.fE e1 = p.fE e2 ==> e1 = e2) /\
   (!x. x IN G0.E ==> G0.s x IN G0.V /\ G0.t x IN G0.V)` by
    fs[fagt_2_4_inj_def, fagt_2_4_def, fagt_2_1_def] >>
  qpat_x_assum `gmor_inj _ _ _` kall_tac >> qpat_x_assum `wf_graph _` kall_tac >>
  qpat_x_assum `is_gmor _ _ _` mp_tac >> strip_tac >>
  conj_tac
  >- (simp_tac (srw_ss()) [e714_addloop_def, fagt_2_4_inj_def, fagt_2_4_def, restrict_def] >>
      rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
      rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >> metis_tac[])
  >> simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def, e714_mor_def] >>
  fs[fagt_2_4_def] >> conj_tac >> gen_tac >> rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >> metis_tac[]
QED

(* aux for 7.14-c1: an injective S_j -> H extends to T_j when p_j(v) has a loop outside the image *)
Theorem e714_aux_7:
  !j (H : (num,num) graph) p e.
    1 <= j /\ j <= 5 /\ gmor_inj (e714_S j) H p /\
    e IN H.E /\ H.s e = p.fV (e714_pv j) /\ H.t e = p.fV (e714_pv j) /\
    (!e0. e0 IN (e714_S j).E ==> p.fE e0 <> e) ==>
    ?q. gmor_inj (e714_T j) H q /\ gmor_comp (e714_S j) q (e714_t j) = p
Proof
  rpt strip_tac >>
  `wf_graph (e714_S j)` by metis_tac[e714_aux_1] >>
  `e714_pv j IN (e714_S j).V /\ 1 NOTIN (e714_S j).E` by
    (`j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >> gvs[] >> EVAL_TAC) >>
  rewrite_tac[e714_aux_T, e714_t_def] >> metis_tac[e714_aux_7a]
QED

(* aux for 7.14-c1: an injective T_j -> H gives a loop at the image of p_j(v) *)
Theorem e714_aux_8:
  !j (H : (num,num) graph) q.
    gmor_inj (e714_T j) H q ==>
    q.fE 1 IN H.E /\ H.s (q.fE 1) = q.fV (e714_pv j) /\ H.t (q.fE 1) = q.fV (e714_pv j)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >> strip_tac >>
  `1 IN (e714_T j).E /\ (e714_T j).s 1 = e714_pv j /\ (e714_T j).t 1 = e714_pv j` by
    simp_tac (srw_ss()) [e714_T_def] >>
  metis_tac[]
QED

(* aux for 7.14-c1: the positive facts of an injective morphism *)
Theorem e714_aux_9:
  !(G : (num,num) graph) (H : (num,num) graph) p.
    gmor_inj G H p ==>
    (!v. v IN G.V ==> p.fV v IN H.V) /\ (!x. x IN G.E ==> p.fE x IN H.E) /\
    (!x. x IN G.E ==> p.fV (G.s x) = H.s (p.fE x)) /\
    (!x. x IN G.E ==> p.fV (G.t x) = H.t (p.fE x)) /\
    (!v1 v2. v1 IN G.V /\ v2 IN G.V /\ p.fV v1 = p.fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN G.E /\ e2 IN G.E /\ p.fE e1 = p.fE e2 ==> e1 = e2)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >> metis_tac[]
QED

(* aux for 7.14-c1: the edge of S_j and its ends; for j <= 4 it is no loop at p_j(v) *)
Theorem e714_aux_10:
  !j. 1 <= j /\ j <= 5 ==>
      (e714_S j).E = {0} /\ e714_pv j IN (e714_S j).V /\
      (j <= 4 ==> ~((e714_S j).s 0 = e714_pv j /\ (e714_S j).t 0 = e714_pv j))
Proof
  gen_tac >> strip_tac >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >> gvs[] >> EVAL_TAC
QED

(* aux for 7.14-c1: for j <= 4, if every node of H has a loop, injective S_j -> H extend to T_j *)
Theorem e714_aux_11:
  !j (H : (num,num) graph) p.
    1 <= j /\ j <= 4 /\ (!v. v IN H.V ==> ?e. e IN H.E /\ H.s e = v /\ H.t e = v) /\
    gmor_inj (e714_S j) H p ==>
    ?q. gmor_inj (e714_T j) H q /\ gmor_comp (e714_S j) q (e714_t j) = p
Proof
  rpt strip_tac >>
  `(e714_S j).E = {0} /\ e714_pv j IN (e714_S j).V /\
   ~((e714_S j).s 0 = e714_pv j /\ (e714_S j).t 0 = e714_pv j)` by
    metis_tac[e714_aux_10, DECIDE ``j <= 4 ==> j <= 5n``] >>
  `wf_graph (e714_S j)` by metis_tac[e714_aux_1, DECIDE ``j <= 4 ==> j <= 5n``] >>
  `(e714_S j).s 0 IN (e714_S j).V /\ (e714_S j).t 0 IN (e714_S j).V` by
    (fs[fagt_2_1_def] >> metis_tac[IN_SING]) >>
  drule e714_aux_9 >> strip_tac >>
  `?e. e IN H.E /\ H.s e = p.fV (e714_pv j) /\ H.t e = p.fV (e714_pv j)` by metis_tac[] >>
  `!e0. e0 IN (e714_S j).E ==> p.fE e0 <> e` by
    (rpt strip_tac >> `e0 = 0` by metis_tac[IN_SING] >>
     qpat_x_assum `~(_ /\ _)` mp_tac >> rewrite_tac[] >> metis_tac[IN_SING]) >>
  irule e714_aux_7 >> rpt conj_tac >> TRY decide_tac >>
  TRY (first_assum ACCEPT_TAC) >> qexists_tac `e` >> asm_rewrite_tac[] >> first_assum ACCEPT_TAC
QED

(* aux for 7.14-c1: every injective S_5 -> H factors injectively through t_52 o t_5 *)
Theorem e714_aux_12:
  !(H : (num,num) graph) p.
    gmor_inj e714_S5 H p ==>
    ?q. gmor_inj c714_C H q /\ gmor_comp e714_S5 q (gmor_comp e714_S5 e714_t52 (e714_t 5)) = p
Proof
  rpt strip_tac >>
  `is_gmor e714_S5 H p` by fs[fagt_2_4_inj_def] >>
  drule e714_aux_9 >> strip_tac >>
  qexists_tac `e714_mor c714_C (\x. p.fV 4) (\x. p.fE 0)` >>
  `e714_S5.V = {4} /\ e714_S5.E = {0} /\ e714_S5.s 0 = 4 /\ e714_S5.t 0 = 4` by EVAL_TAC >>
  `p.fV 4 IN H.V /\ p.fE 0 IN H.E /\ H.s (p.fE 0) = p.fV 4 /\ H.t (p.fE 0) = p.fV 4` by
    metis_tac[IN_SING] >>
  conj_tac
  >- (simp_tac (srw_ss()) [fagt_2_4_inj_def, fagt_2_4_def, e714_mor_def, restrict_def, c714_C_def] >>
      asm_rewrite_tac[])
  >> drule e714_aux_6 >> disch_then (fn th => rewrite_tac[th]) >>
  asm_rewrite_tac[IN_SING] >>
  simp_tac (srw_ss()) [gmor_comp_def, e714_mor_def, restrict_def, e714_t52_def, e714_t_def,
                       e714_T_def, e714_S_def, c714_C_def] >>
  asm_rewrite_tac[IN_SING] >> simp_tac (srw_ss()) [e714_S5_def] >>
  `!v. v <> 4 ==> p.fV v = ARB` by (fs[fagt_2_4_def] >> metis_tac[IN_SING]) >>
  `!x. x <> 0 ==> p.fE x = ARB` by (fs[fagt_2_4_def] >> metis_tac[IN_SING]) >>
  simp_tac (srw_ss()) [gmor_component_equality, FUN_EQ_THM] >>
  conj_tac >> gen_tac >> COND_CASES_TAC >> asm_rewrite_tac[] >>
  metis_tac[]
QED

(* aux for 7.14-c1: a composite equal to p agrees with p on a node of the source *)
Theorem e714_aux_13:
  !(G : (num,num) graph) (q : (num,num,num,num) gmor) f p x.
    gmor_comp G q f = p /\ x IN G.V ==> q.fV (f.fV x) = p.fV x
Proof
  rpt strip_tac >> pop_assum mp_tac >> qpat_x_assum `_ = p` (SUBST1_TAC o SYM) >>
  simp_tac (srw_ss()) [gmor_comp_def, restrict_def]
QED

(* aux for 7.14-c1: the morphism S_j -> H sending v to w, u to n(1), and the rest as n *)
Definition e714_pm_def:
  e714_pm (j : num) (n : (num,num,num,num) gmor) (w : num) =
    e714_mor (e714_S j) (\x. if x = 0 then w else if x = 4 then n.fV 1 else n.fV x) n.fE
End

(* aux for 7.14-c1: a node w of H is the image of p_j(v) under an injective S_j -> H over n *)
Theorem e714_aux_14:
  !(H : (num,num) graph) n w.
    wf_graph H /\ is_gmor c714_R H n /\ w IN H.V ==>
    ?j. 1 <= j /\ j <= 5 /\ gmor_inj (e714_S j) H (e714_pm j n w) /\
        gmor_comp c714_R (e714_pm j n w) (e714_s j) = n /\
        (e714_pm j n w).fV (e714_pv j) = w
Proof
  rpt strip_tac >>
  `c714_R.V = {1;2} /\ c714_R.E = {0} /\ c714_R.s 0 = 1 /\ c714_R.t 0 = 2` by EVAL_TAC >>
  `n.fV 1 IN H.V /\ n.fV 2 IN H.V /\ n.fE 0 IN H.E /\
   H.s (n.fE 0) = n.fV 1 /\ H.t (n.fE 0) = n.fV 2 /\
   (!x. x NOTIN {1;2} ==> n.fV x = ARB) /\ (!x. x <> 0 ==> n.fE x = ARB)` by
    (qpat_x_assum `is_gmor _ _ _` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `?j. 1 <= j /\ j <= 5 /\
       (j = 1 ==> n.fV 1 <> n.fV 2 /\ w <> n.fV 1 /\ w <> n.fV 2) /\
       (j = 2 ==> n.fV 1 <> n.fV 2 /\ w = n.fV 1) /\
       (j = 3 ==> n.fV 1 <> n.fV 2 /\ w = n.fV 2) /\
       (j = 4 ==> n.fV 1 = n.fV 2 /\ w <> n.fV 1) /\
       (j = 5 ==> n.fV 1 = n.fV 2 /\ w = n.fV 1)` by
    (Cases_on `n.fV 1 = n.fV 2`
     >- (Cases_on `w = n.fV 1` >| [qexists_tac `5`, qexists_tac `4`] >> simp[])
     >> Cases_on `w = n.fV 1` >- (qexists_tac `2` >> simp[]) >>
     Cases_on `w = n.fV 2` >- (qexists_tac `3` >> simp[]) >>
     qexists_tac `1` >> simp[]) >>
  qexists_tac `j` >> asm_rewrite_tac[] >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by
    (qpat_x_assum `1 <= j` mp_tac >> qpat_x_assum `j <= 5` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_x_assum `1 <= j` kall_tac >> qpat_x_assum `j <= 5` kall_tac >>
  gvs[] >>
  simp_tac (srw_ss()) [e714_pm_def, e714_S_def, e714_s_def, e714_pv_def, e714_mor_def,
                       restrict_def, fagt_2_4_inj_def, fagt_2_4_def, gmor_comp_def,
                       gmor_component_equality, FUN_EQ_THM, e714_S1_def, e714_S4_def,
                       e714_S5_def, c714_R_def] >>
  rpt conj_tac >> rpt gen_tac >> rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >>
  gvs[] >> metis_tac[]
QED

(* aux for 7.14-c1: the morphisms of the atoms are injective between graphs *)
Theorem e714_aux_16:
  !j i. 1 <= j /\ j <= 5 /\ i IN e714_I j ==>
        wf_graph (e714_cf j i) /\ gmor_inj (e714_S j) (e714_cf j i) (e714_xf j i)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `j = 5 /\ i = e714_jx52`
  >- (qpat_x_assum `j = 5 /\ _` strip_assume_tac >> rpt BasicProvers.VAR_EQ_TAC >>
      `e714_S 5 = e714_S5` by simp_tac (srw_ss()) [e714_S_def] >>
      asm_rewrite_tac[e714_cf_def, e714_xf_def, e714_aux_2b, c714_aux_1])
  >> `e714_cf j i = e714_T j /\ e714_xf j i = e714_t j` by
       asm_rewrite_tac[e714_cf_def, e714_xf_def] >>
  asm_rewrite_tac[] >> metis_tac[e714_aux_2]
QED

(* aux for 7.14-c1: t_52 o t_5 sends the node u of S_5 to the node of C *)
Theorem e714_aux_17:
  (gmor_comp e714_S5 e714_t52 (e714_t 5)).fV 4 = 0
Proof
  simp_tac (srw_ss()) [gmor_comp_def, restrict_def, e714_t52_def, e714_t_def, e714_mor_def,
                       e714_T_def, e714_S_def, e714_S5_def]
QED

(* aux for 7.14-c1: one atom in terms of injective graph morphisms *)
Theorem e714_aux_18:
  !j (H : (num,num) graph) n.
    1 <= j /\ j <= 5 /\ wf_graph H /\ is_gmor c714_R H n ==>
    (acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H)) (e714_atom j) <=>
     !p. gmor_inj (e714_S j) H p /\ gmor_comp c714_R p (e714_s j) = n ==>
         ?i q. i IN e714_I j /\ gmor_inj (e714_cf j i) H q /\
               gmor_comp (e714_S j) q (e714_xf j i) = p)
Proof
  rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[e714_atom_def, e714_tg_def] >> PURE_REWRITE_TAC[e714_aux_3] >>
  `wf_graph c714_R` by simp_tac bool_ss [c714_aux_1] >>
  `wf_graph (e714_S j) /\ is_gmor c714_R (e714_S j) (e714_s j)` by metis_tac[e714_aux_1] >>
  `!i. i IN e714_I j ==> wf_graph (e714_cf j i) /\ is_gmor (e714_S j) (e714_cf j i) (e714_xf j i)` by
    metis_tac[e714_aux_16, fagt_2_4_inj_def] >>
  eq_tac >- (strip_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* aux for 7.14-c1: the explicit condition holds for n exactly when every node of H has a loop *)
Theorem e714_aux_15:
  !(H : (num,num) graph) n.
    wf_graph H /\ is_gmor c714_R H n ==>
    (acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H)) e714_acc <=>
     !v. v IN H.V ==> ?e. e IN H.E /\ H.s e = v /\ H.t e = v)
Proof
  rpt strip_tac >> PURE_REWRITE_TAC[e714_aux_5] >> asm_rewrite_tac[] >> eq_tac
  >- (strip_tac >> qx_gen_tac `w` >> strip_tac >>
      qspecl_then [`H`,`n`,`w`] mp_tac e714_aux_14 >> impl_tac >- asm_rewrite_tac[] >>
      strip_tac >>
      `!p. gmor_inj (e714_S j) H p /\ gmor_comp c714_R p (e714_s j) = n ==>
           ?i q. i IN e714_I j /\ gmor_inj (e714_cf j i) H q /\
                 gmor_comp (e714_S j) q (e714_xf j i) = p` by metis_tac[e714_aux_18] >>
      pop_assum (qspec_then `e714_pm j n w` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
      strip_tac >>
      `e714_pv j IN (e714_S j).V` by metis_tac[e714_aux_10] >>
      Cases_on `j = 5 /\ i = e714_jx52`
      >- (qpat_x_assum `j = 5 /\ _` strip_assume_tac >> rpt BasicProvers.VAR_EQ_TAC >>
          `e714_S 5 = e714_S5 /\ e714_pv 5 = 4` by simp_tac (srw_ss()) [e714_S_def, e714_pv_def] >>
          `e714_cf 5 e714_jx52 = c714_C /\
           e714_xf 5 e714_jx52 = gmor_comp e714_S5 e714_t52 (e714_t 5)` by
            rewrite_tac[e714_cf_def, e714_xf_def] >>
          RULE_ASSUM_TAC (REWRITE_RULE [ASSUME ``e714_S 5 = e714_S5``, ASSUME ``e714_pv 5 = 4``,
             ASSUME ``e714_cf 5 e714_jx52 = c714_C``,
             ASSUME ``e714_xf 5 e714_jx52 = gmor_comp e714_S5 e714_t52 (e714_t 5)``]) >>
          `q.fV 0 = w` by metis_tac[e714_aux_13, e714_aux_17] >>
          `c714_C.E = {0} /\ c714_C.s 0 = 0 /\ c714_C.t 0 = 0` by EVAL_TAC >>
          drule e714_aux_9 >> strip_tac >> qexists_tac `q.fE 0` >> metis_tac[IN_SING])
      >> `e714_cf j i = e714_T j /\ e714_xf j i = e714_t j` by
           asm_rewrite_tac[e714_cf_def, e714_xf_def] >>
      RULE_ASSUM_TAC (REWRITE_RULE [ASSUME ``e714_cf j i = e714_T j``,
                                    ASSUME ``e714_xf j i = e714_t j``]) >>
      `(e714_t j).fV (e714_pv j) = e714_pv j` by
        (rewrite_tac[e714_t_def, e714_mor_def, restrict_def] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[]) >>
      `q.fV (e714_pv j) = w` by metis_tac[e714_aux_13] >>
      drule e714_aux_8 >> strip_tac >> qexists_tac `q.fE 1` >> metis_tac[])
  >> strip_tac >> qx_gen_tac `j` >> strip_tac >>
  qspecl_then [`j`,`H`,`n`] mp_tac e714_aux_18 >> impl_tac >- asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >> rpt strip_tac >>
  Cases_on `j <= 4`
  >- (qspecl_then [`j`,`H`,`p`] mp_tac e714_aux_11 >> impl_tac >- asm_rewrite_tac[] >>
      strip_tac >> qexistsl_tac [`e714_jx j`,`q`] >>
      `j <> 5` by decide_tac >>
      asm_rewrite_tac[e714_I_def, e714_cf_def, e714_xf_def, IN_SING])
  >> `j = 5` by decide_tac >> BasicProvers.VAR_EQ_TAC >>
  `e714_S 5 = e714_S5` by simp_tac (srw_ss()) [e714_S_def] >>
  pop_assum (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq]) >> REWRITE_TAC [eq]) >>
  qpat_x_assum `gmor_inj e714_S5 H p` assume_tac >>
  drule e714_aux_12 >> strip_tac >> qexistsl_tac [`e714_jx52`,`q`] >>
  simp_tac (srw_ss()) [e714_I_def, e714_cf_def, e714_xf_def] >> asm_rewrite_tac[]
QED

(* aux for 7.14-c1: Acc(PC(a)) is equivalent to the explicit condition *)
Theorem e714_aux_19:
  !(H : (num,num) graph) n.
    wf_graph H /\ is_gmor c714_R H n ==>
    (acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H))
       (acc_of_con (tag_cat Graphs) (tag_mono (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)) (tag_mono Graphs) c714_R
          (con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, num) constraint)) <=>
     acon_sat (tag_cat Graphs) (tag_mono Graphs) c714_R H (c714_R,(n,H)) e714_acc)
Proof
  rpt strip_tac >> drule_all e714_aux_15 >> disch_then SUBST1_TAC >>
  qspecl_then [`H`,`n`] mp_tac (INST_TYPE [``:'i`` |-> ``:num``] fagt_7_14_c2) >>
  impl_tac >- asm_rewrite_tac[] >> metis_tac[]
QED

(* aux for 7.14-c1: a composite equal to p agrees with p on an edge of the source *)
Theorem e714_aux_13e:
  !(G : (num,num) graph) (q : (num,num,num,num) gmor) f p x.
    gmor_comp G q f = p /\ x IN G.E ==> q.fE (f.fE x) = p.fE x
Proof
  rpt strip_tac >> pop_assum mp_tac >> qpat_x_assum `_ = p` (SUBST1_TAC o SYM) >>
  simp_tac (srw_ss()) [gmor_comp_def, restrict_def]
QED

(* aux for 7.14-c1: every jointly surjective (S, s, p) with p injective is isomorphic to one of the five *)
Theorem e714_aux_20:
  !(S0 : (num,num) graph) s p.
    wf_graph S0 /\ is_gmor c714_R S0 s /\ gmor_inj c714_P S0 p /\
    IMAGE s.fV c714_R.V UNION IMAGE p.fV c714_P.V = S0.V /\
    IMAGE s.fE c714_R.E UNION IMAGE p.fE c714_P.E = S0.E ==>
    ?j i. 1 <= j /\ j <= 5 /\ gmor_iso (e714_S j) S0 i /\
          gmor_comp c714_R i (e714_s j) = s /\ gmor_comp c714_P i (e714_p j) = p
Proof
  rpt strip_tac >>
  `c714_P.V = {0} /\ c714_P.E = {} /\ c714_R.V = {1;2} /\ c714_R.E = {0}` by EVAL_TAC >>
  `p.fV 0 IN S0.V /\ (!x. x <> 0 ==> p.fV x = ARB) /\ (!x. p.fE x = ARB)` by
    (qpat_x_assum `gmor_inj _ _ _` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_inj_def, fagt_2_4_def] >>
     asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  qspecl_then [`S0`,`s`,`p.fV 0`] mp_tac e714_aux_14 >> impl_tac >- asm_rewrite_tac[] >>
  strip_tac >> qexistsl_tac [`j`,`e714_pm j s (p.fV 0)`] >> asm_rewrite_tac[] >>
  `is_gmor c714_R (e714_S j) (e714_s j) /\ e714_pv j IN (e714_S j).V` by
    metis_tac[e714_aux_1, e714_aux_10] >>
  `(!x. x IN c714_R.V ==> (e714_s j).fV x IN (e714_S j).V) /\
   (!x. x IN c714_R.E ==> (e714_s j).fE x IN (e714_S j).E)` by
    (qpat_x_assum `is_gmor c714_R (e714_S j) _` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >>
     metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_iso_def, fagt_2_4_surj_def] >> asm_rewrite_tac[] >>
      conj_tac >- metis_tac[fagt_2_4_inj_def] >>
      conj_tac
      >- (rpt strip_tac >>
          `v2 IN IMAGE s.fV c714_R.V UNION IMAGE p.fV c714_P.V` by metis_tac[] >>
          pop_assum mp_tac >> asm_rewrite_tac[IN_UNION, IN_IMAGE] >> strip_tac
          >- (qexists_tac `(e714_s j).fV x` >> metis_tac[e714_aux_13])
          >> qexists_tac `e714_pv j` >> gvs[])
      >> rpt strip_tac >>
      `e2 IN IMAGE s.fE c714_R.E UNION IMAGE p.fE c714_P.E` by metis_tac[] >>
      pop_assum mp_tac >> asm_rewrite_tac[IN_UNION, IN_IMAGE, NOT_IN_EMPTY] >> strip_tac >>
      qexists_tac `(e714_s j).fE x` >> metis_tac[e714_aux_13e])
  >> simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def,
                          e714_p_def, e714_mor_def] >>
  asm_rewrite_tac[IN_SING, NOT_IN_EMPTY] >>
  TRY conj_tac >> TRY gen_tac >> TRY (COND_CASES_TAC >> asm_rewrite_tac[]) >> metis_tac[]
QED

(* aux for 7.14-c1: e714_mor at a point *)
Theorem e714_mor_app:
  !(G : (num,num) graph) fv fe x.
    (e714_mor G fv fe).fV x = (if x IN G.V then fv x else ARB) /\
    (e714_mor G fv fe).fE x = (if x IN G.E then fe x else ARB)
Proof
  simp_tac (srw_ss()) [e714_mor_def, restrict_def]
QED

(* aux for 7.14-c1: the graph G0 plus a loop d at w as a pushout of a : P -> C and v |-> w *)
Theorem e714_aux_po:
  !(G0 : (num,num) graph) w d.
    wf_graph G0 /\ w IN G0.V /\ d NOTIN G0.E ==>
    is_pushout Graphs (c714_P, G0, c714_C, e714_addloop G0 w d)
      (e714_mor c714_P (\x. w) (\x. x), c714_a)
      (e714_mor c714_C (\x. w) (\x. d), e714_mor G0 (\x. x) (\x. x))
Proof
  rpt strip_tac >>
  qabbrev_tac `L = e714_addloop G0 w d` >>
  `L.V = G0.V /\ L.E = d INSERT G0.E /\
   (!x. L.s x = if x = d then w else G0.s x) /\ (!x. L.t x = if x = d then w else G0.t x)` by
    simp[Abbr `L`, e714_addloop_def, EXTENSION, DISJ_COMM] >>
  qpat_x_assum `Abbrev _` kall_tac >>
  `c714_P.V = {0} /\ c714_P.E = {} /\ c714_C.V = {0} /\ c714_C.E = {0} /\
   c714_C.s 0 = 0 /\ c714_C.t 0 = 0` by EVAL_TAC >>
  `(!v. c714_a.fV v = if v = 0 then 0 else ARB) /\ (!x. c714_a.fE x = ARB)` by
    simp_tac (srw_ss()) [c714_a_def, restrict_def] >>
  `(!G : (num,num) graph. G IN Graphs.obj <=> wf_graph G) /\
   (!(A : (num,num) graph) B f. f IN Graphs.hom A B <=> is_gmor A B f) /\
   (!(A : (num,num) graph) B Cc g f. Graphs.comp A B Cc g f = gmor_comp A g f)` by
    simp[Graphs_def] >>
  `!x. x IN G0.E ==> G0.s x IN G0.V /\ G0.t x IN G0.V` by fs[fagt_2_1_def] >>
  PURE_REWRITE_TAC[fagt_2_16_def] >> asm_rewrite_tac[] >>
  RULE_ASSUM_TAC (REWRITE_RULE [e714_mor_app]) >> REWRITE_TAC [e714_mor_app] >>
  `wf_graph c714_P /\ wf_graph c714_C /\ is_gmor c714_P c714_C c714_a` by
    metis_tac[c714_aux_1, fagt_2_4_inj_def] >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_1_def] >> asm_rewrite_tac[IN_INSERT] >> rpt strip_tac >>
      rw[] >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_def] >> asm_rewrite_tac[IN_SING, NOT_IN_EMPTY, e714_mor_app] >>
      BETA_TAC >> rpt strip_tac >> asm_rewrite_tac[IN_SING, NOT_IN_EMPTY, e714_mor_app] >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_def] >> asm_rewrite_tac[IN_SING, IN_INSERT, e714_mor_app] >>
      BETA_TAC >> rpt strip_tac >> asm_rewrite_tac[IN_SING, IN_INSERT, e714_mor_app] >> metis_tac[]) >>
  conj_tac
  >- (PURE_REWRITE_TAC[fagt_2_4_def] >> asm_rewrite_tac[IN_INSERT, e714_mor_app] >>
      BETA_TAC >> rpt strip_tac >> asm_rewrite_tac[IN_INSERT, e714_mor_app] >> metis_tac[]) >>
  conj_tac
  >- (simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def,
                           e714_mor_app, c714_a_def] >>
      asm_rewrite_tac[IN_SING, NOT_IN_EMPTY] >> simp_tac (srw_ss()) [] >> gen_tac >>
      rpt (COND_CASES_TAC >> asm_rewrite_tac[IN_SING]) >> fs[]) >>
  rpt gen_tac >> strip_tac >>
  `k.fV 0 = h.fV w` by
    (qpat_x_assum `gmor_comp _ _ _ = gmor_comp _ _ _` (mp_tac o Q.AP_TERM `\g. g.fV 0`) >>
     simp_tac (srw_ss()) [gmor_comp_def, restrict_def, e714_mor_app, c714_a_def] >>
     asm_rewrite_tac[IN_SING]) >>
  `(!v. v IN G0.V ==> h.fV v IN X.V) /\ (!x. x IN G0.E ==> h.fE x IN X.E) /\
   (!x. x IN G0.E ==> h.fV (G0.s x) = X.s (h.fE x)) /\
   (!x. x IN G0.E ==> h.fV (G0.t x) = X.t (h.fE x)) /\
   (!v. v NOTIN G0.V ==> h.fV v = ARB) /\ (!x. x NOTIN G0.E ==> h.fE x = ARB)` by
    (qpat_x_assum `is_gmor G0 X h` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >> metis_tac[]) >>
  `k.fE 0 IN X.E /\ X.s (k.fE 0) = k.fV 0 /\ X.t (k.fE 0) = k.fV 0 /\
   (!v. v <> 0 ==> k.fV v = ARB) /\ (!x. x <> 0 ==> k.fE x = ARB)` by
    (qpat_x_assum `is_gmor c714_C X k` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >>
     asm_rewrite_tac[IN_SING] >> metis_tac[]) >>
  `!x1. is_gmor L X x1 /\ gmor_comp G0 x1 (e714_mor G0 (\x. x) (\x. x)) = h /\
        gmor_comp c714_C x1 (e714_mor c714_C (\x. w) (\x. d)) = k <=>
        x1 = <| fV := (\x. if x IN G0.V then h.fV x else ARB);
                fE := (\x. if x IN G0.E then h.fE x else if x = d then k.fE 0 else ARB) |>` by
    (gen_tac >> eq_tac
     >- (strip_tac >>
         `(!v. v NOTIN G0.V ==> x1.fV v = ARB) /\ (!x. x NOTIN d INSERT G0.E ==> x1.fE x = ARB)` by
           (qpat_x_assum `is_gmor L X x1` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >>
            asm_rewrite_tac[] >> metis_tac[]) >>
         `!v. v IN G0.V ==> x1.fV v = h.fV v` by
           (rpt strip_tac >> drule_all e714_aux_13 >> asm_rewrite_tac[e714_mor_app] >> BETA_TAC >>
            asm_rewrite_tac[]) >>
         `!x. x IN G0.E ==> x1.fE x = h.fE x` by
           (rpt strip_tac >> drule_all e714_aux_13e >> asm_rewrite_tac[e714_mor_app] >> BETA_TAC >>
            asm_rewrite_tac[]) >>
         `x1.fE d = k.fE 0` by
           (qspecl_then [`c714_C`,`x1`,`e714_mor c714_C (\x. w) (\x. d)`,`k`,`0`] mp_tac
              e714_aux_13e >> asm_rewrite_tac[IN_SING, e714_mor_app] >> BETA_TAC >> rewrite_tac[]) >>
         simp_tac (srw_ss()) [gmor_component_equality, FUN_EQ_THM] >>
         conj_tac >> gen_tac >> rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >>
         metis_tac[IN_INSERT])
     >> disch_then SUBST1_TAC >>
     conj_tac
     >- (PURE_REWRITE_TAC[fagt_2_4_def] >> asm_rewrite_tac[IN_INSERT] >>
         simp_tac (srw_ss()) [] >> rpt strip_tac >> rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >>
         metis_tac[]) >>
     conj_tac
     >- (simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def, e714_mor_app] >>
         asm_rewrite_tac[] >> BETA_TAC >> conj_tac >> gen_tac >>
         rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >> metis_tac[])
     >> simp_tac (srw_ss()) [gmor_comp_def, gmor_component_equality, FUN_EQ_THM, restrict_def, e714_mor_app] >>
     asm_rewrite_tac[IN_SING] >> BETA_TAC >> conj_tac >> gen_tac >>
     rpt (COND_CASES_TAC >> asm_rewrite_tac[]) >> metis_tac[]) >>
  asm_rewrite_tac[] >> simp_tac bool_ss [EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* aux for 7.14-c1: whether p_j(v) = s_j(1), p_j(v) = s_j(2) and s_j(1) = s_j(2) tells the five gluings apart *)
Theorem e714_aux_21:
  !j k. 1 <= j /\ j <= 5 /\ 1 <= k /\ k <= 5 /\
        (e714_pv j = (e714_s j).fV 1 <=> e714_pv k = (e714_s k).fV 1) /\
        (e714_pv j = (e714_s j).fV 2 <=> e714_pv k = (e714_s k).fV 2) /\
        ((e714_s j).fV 1 = (e714_s j).fV 2 <=> (e714_s k).fV 1 = (e714_s k).fV 2) ==>
        j = k
Proof
  rpt gen_tac >> strip_tac >>
  `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
  `k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
  rpt BasicProvers.VAR_EQ_TAC >> rpt (qpat_x_assum `_ <= _` kall_tac) >>
  rpt (pop_assum mp_tac) >> EVAL_TAC
QED

(* aux for 7.14-c1: two of the five gluings are isomorphic only if they are the same *)
Theorem e714_aux_22:
  !j k i.
    1 <= j /\ j <= 5 /\ 1 <= k /\ k <= 5 /\ gmor_iso (e714_S j) (e714_S k) i /\
    gmor_comp c714_R i (e714_s j) = e714_s k /\ gmor_comp c714_P i (e714_p j) = e714_p k ==>
    j = k
Proof
  rpt gen_tac >> strip_tac >> irule e714_aux_21 >> asm_rewrite_tac[] >>
  `is_gmor c714_R (e714_S j) (e714_s j) /\ e714_pv j IN (e714_S j).V` by
    metis_tac[e714_aux_1, e714_aux_10] >>
  `1 IN c714_R.V /\ 2 IN c714_R.V /\ 0 IN c714_P.V` by EVAL_TAC >>
  `(e714_s j).fV 1 IN (e714_S j).V /\ (e714_s j).fV 2 IN (e714_S j).V` by
    (qpat_x_assum `is_gmor c714_R _ _` mp_tac >> PURE_REWRITE_TAC[fagt_2_4_def] >> metis_tac[]) >>
  `(e714_p j).fV 0 = e714_pv j /\ (e714_p k).fV 0 = e714_pv k` by
    (rewrite_tac[e714_p_def, e714_mor_app] >> asm_rewrite_tac[] >> simp_tac bool_ss []) >>
  `i.fV ((e714_s j).fV 1) = (e714_s k).fV 1 /\ i.fV ((e714_s j).fV 2) = (e714_s k).fV 2 /\
   i.fV (e714_pv j) = e714_pv k` by metis_tac[e714_aux_13] >>
  `!x y. x IN (e714_S j).V /\ y IN (e714_S j).V /\ i.fV x = i.fV y ==> x = y` by
    metis_tac[fagt_2_4_iso_def, fagt_2_4_inj_def] >>
  metis_tac[]
QED

(* Claim 7.14-c1 p159 l10 | deps: Def 7.11, Def 7.6 | proof: book *)
Theorem fagt_7_14_c1:
  (!j. 1 <= j /\ j <= 5 ==>
       wf_graph (e714_S j) /\ is_gmor c714_R (e714_S j) (e714_s j) /\
       gmor_inj c714_P (e714_S j) (e714_p j) /\
       IMAGE (e714_s j).fV c714_R.V UNION IMAGE (e714_p j).fV c714_P.V = (e714_S j).V /\
       IMAGE (e714_s j).fE c714_R.E UNION IMAGE (e714_p j).fE c714_P.E = (e714_S j).E) /\
  (!(S0 : (num,num) graph) s p.
     wf_graph S0 /\ is_gmor c714_R S0 s /\ gmor_inj c714_P S0 p /\
     IMAGE s.fV c714_R.V UNION IMAGE p.fV c714_P.V = S0.V /\
     IMAGE s.fE c714_R.E UNION IMAGE p.fE c714_P.E = S0.E ==>
     ?j i. 1 <= j /\ j <= 5 /\ gmor_iso (e714_S j) S0 i /\
           gmor_comp c714_R i (e714_s j) = s /\ gmor_comp c714_P i (e714_p j) = p) /\
  (!j k i.
     1 <= j /\ j <= 5 /\ 1 <= k /\ k <= 5 /\ gmor_iso (e714_S j) (e714_S k) i /\
     gmor_comp c714_R i (e714_s j) = e714_s k /\ gmor_comp c714_P i (e714_p j) = e714_p k ==>
     j = k) /\
  (!j. 1 <= j /\ j <= 5 ==>
       is_pushout Graphs (c714_P, e714_S j, c714_C, e714_T j)
         (e714_p j, c714_a) (e714_q j, e714_t j)) /\
  acon_equiv (tag_cat Graphs) (tag_mono Graphs) c714_R
    (acc_of_con (tag_cat Graphs) (tag_mono (Graphs : ((num,num,num,num) gmor, (num,num) graph) cat)) (tag_mono Graphs) c714_R
       (con_atom c714_P c714_C (c714_P,(c714_a,c714_C)) : ((num,num) graph, (num,num) graph # (num,num,num,num) gmor # (num,num) graph, num) constraint))
    e714_acc
Proof
  rpt conj_tac
  >- metis_tac[e714_aux_1]
  >- metis_tac[e714_aux_20]
  >- metis_tac[e714_aux_22]
  >- (rpt strip_tac >>
      `wf_graph (e714_S j) /\ e714_pv j IN (e714_S j).V /\ 1 NOTIN (e714_S j).E` by
        (`wf_graph (e714_S j) /\ (e714_S j).E = {0} /\ e714_pv j IN (e714_S j).V` by
           metis_tac[e714_aux_1, e714_aux_10] >> asm_rewrite_tac[IN_SING] >> decide_tac) >>
      rewrite_tac[e714_aux_T, e714_p_def, e714_q_def, e714_t_def] >>
      irule e714_aux_po >> asm_rewrite_tac[])
  >> rewrite_tac[acon_equiv_def, fagt_11_11_aux_1] >> rpt gen_tac >> strip_tac >>
  `wf_graph G /\ is_gmor c714_R G f` by fs[Graphs_def] >>
  rpt BasicProvers.VAR_EQ_TAC >> irule e714_aux_19 >> asm_rewrite_tac[]
QED
