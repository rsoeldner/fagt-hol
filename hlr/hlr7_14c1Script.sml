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
