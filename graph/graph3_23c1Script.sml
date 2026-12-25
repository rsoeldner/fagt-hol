Theory graph3_23c1

Ancestors graph3_22 graph3_21c1 graph3_6c6 graph3_6c5 graph3_6c4 graph3_6c3 graph3_8c1 graph3_6u1 graph3_2 graph3_1 graph2_3 graph2_2 graph2_1 hlr7_1c5 hlr5_16 hlr5_2 hlr5_1 catA_1 pred_set arithmetic

(* aux for 3.23-c1: tags of the disjoint union, left even, right odd *)
Definition c323_pc_def:
  c323_pc (x : num + num) = case x of INL a => 2 * a | INR b => 2 * b + 1
End

(* aux for 3.23-c1: the tagging is injective *)
Theorem c323_pc_inj:
  !x y. c323_pc x = c323_pc y ==> x = y
Proof
  Cases >> Cases >> rw[c323_pc_def] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: decoding a tag *)
Theorem c323_pc_sel:
  !v. (@x. c323_pc x = v) = if EVEN v then INL (v DIV 2) else INR (v DIV 2)
Proof
  gen_tac >> SELECT_ELIM_TAC >> conj_tac
  >- (Cases_on `EVEN v`
      >- (qexists_tac `INL (v DIV 2)` >> simp[c323_pc_def] >>
          fs[EVEN_EXISTS] >> simp[MULT_DIV |> ONCE_REWRITE_RULE [MULT_COMM]])
      >- (qexists_tac `INR (v DIV 2)` >> simp[c323_pc_def] >>
          fs[GSYM ODD_EVEN, ODD_EXISTS, ADD1] >>
          `(2 * m + 1) DIV 2 = m` by (irule DIV_UNIQUE >> qexists_tac `1` >> simp[]) >>
          simp[]))
  >- (Cases >> rw[c323_pc_def] >> fs[EVEN_ADD, EVEN_DOUBLE] >>
      TRY (simp[MULT_DIV |> ONCE_REWRITE_RULE [MULT_COMM]] >> NO_TAC) >>
      irule DIV_UNIQUE >> qexists_tac `1` >> simp[])
QED

(* aux for 3.23-c1: copairing evaluated through the tags *)
Theorem c323_usum:
  !P Q ff gg v.
    c71_usum c323_pc P Q ff gg v =
      if EVEN v then (if P (v DIV 2) /\ c323_pc (INL (v DIV 2)) = v then ff (v DIV 2) else ARB)
      else (if Q (v DIV 2) /\ c323_pc (INR (v DIV 2)) = v then gg (v DIV 2) else ARB)
Proof
  rw[c71_usum_def, c323_pc_sel]
QED

(* aux for 3.23-c1: halving an even or odd number *)
Theorem c323_div:
  !e. (EVEN e ==> 2 * (e DIV 2) = e) /\ (~EVEN e ==> 2 * (e DIV 2) + 1 = e)
Proof
  gen_tac >>
  `e = (e DIV 2) * 2 + e MOD 2 /\ e MOD 2 < 2` by simp[DIVISION] >>
  `e MOD 2 = 0 \/ e MOD 2 = 1` by simp[] >>
  fs[EVEN_MOD2] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: halving a tag *)
Theorem c323_half:
  !a. (2 * a) DIV 2 = a /\ (2 * a + 1) DIV 2 = a /\ EVEN (2 * a) /\ ~EVEN (2 * a + 1)
Proof
  gen_tac >> simp[EVEN_ADD, EVEN_DOUBLE, MULT_DIV |> ONCE_REWRITE_RULE [MULT_COMM]] >>
  irule DIV_UNIQUE >> qexists_tac `1` >> simp[]
QED

(* aux for 3.23-c1: the disjoint union of A and B, computed *)
Theorem c323_gsum:
  !(A : (num,num) graph) (B : (num,num) graph) e.
    (c71_gsum c323_pc c323_pc A B).V =
      IMAGE (\a. 2 * a) A.V UNION IMAGE (\b. 2 * b + 1) B.V /\
    (c71_gsum c323_pc c323_pc A B).E =
      IMAGE (\a. 2 * a) A.E UNION IMAGE (\b. 2 * b + 1) B.E /\
    (c71_gsum c323_pc c323_pc A B).s e =
      (if EVEN e then (if e DIV 2 IN A.E then 2 * A.s (e DIV 2) else ARB)
       else (if e DIV 2 IN B.E then 2 * B.s (e DIV 2) + 1 else ARB)) /\
    (c71_gsum c323_pc c323_pc A B).t e =
      (if EVEN e then (if e DIV 2 IN A.E then 2 * A.t (e DIV 2) else ARB)
       else (if e DIV 2 IN B.E then 2 * B.t (e DIV 2) + 1 else ARB))
Proof
  rpt gen_tac >> simp[c71_gsum_def, c323_usum, c323_pc_def] >>
  `(EVEN e ==> 2 * (e DIV 2) = e) /\ (~EVEN e ==> 2 * (e DIV 2) + 1 = e)` by
    simp[c323_div] >>
  rw[] >> fs[]
QED

(* aux for 3.23-c1: the copairing of f and g, computed *)
Theorem c323_med:
  !(A : (num,num) graph) (B : (num,num) graph) f g v.
    (c71_med c323_pc c323_pc A B f g).fV v =
      (if EVEN v then (if v DIV 2 IN A.V then f.fV (v DIV 2) else ARB)
       else (if v DIV 2 IN B.V then g.fV (v DIV 2) else ARB)) /\
    (c71_med c323_pc c323_pc A B f g).fE v =
      (if EVEN v then (if v DIV 2 IN A.E then f.fE (v DIV 2) else ARB)
       else (if v DIV 2 IN B.E then g.fE (v DIV 2) else ARB))
Proof
  rpt gen_tac >> simp[c71_med_def, c323_usum, c323_pc_def] >>
  `(EVEN v ==> 2 * (v DIV 2) = v) /\ (~EVEN v ==> 2 * (v DIV 2) + 1 = v)` by
    simp[c323_div] >>
  rw[] >> fs[]
QED

(* aux for 3.23-c1: the injections, computed *)
Theorem c323_inj:
  !(A : (num,num) graph) v.
    (c71_inj c323_pc c323_pc A).fV v = (if v IN A.V then 2 * v else ARB) /\
    (c71_inj c323_pc c323_pc A).fE v = (if v IN A.E then 2 * v else ARB) /\
    (c71_inj2 c323_pc c323_pc A).fV v = (if v IN A.V then 2 * v + 1 else ARB) /\
    (c71_inj2 c323_pc c323_pc A).fE v = (if v IN A.E then 2 * v + 1 else ARB)
Proof
  simp[c71_inj_def, c71_inj2_def, restrict_def, c323_pc_def]
QED


(* aux for 3.23-c1: copairing is ARB outside the disjoint union *)
Theorem c323_med_arb:
  !(A : (num,num) graph) (B : (num,num) graph) f g v.
    (v NOTIN (c71_gsum c323_pc c323_pc A B).V ==> (c71_med c323_pc c323_pc A B f g).fV v = ARB) /\
    (v NOTIN (c71_gsum c323_pc c323_pc A B).E ==> (c71_med c323_pc c323_pc A B f g).fE v = ARB)
Proof
  rpt gen_tac >> simp[c323_gsum, c323_med] >> rw[] >> fs[] >> metis_tac[c323_div]
QED

(* aux for 3.23-c1: copairing, by the summand a point comes from *)
Theorem c323_med_alt:
  !(A : (num,num) graph) (B : (num,num) graph) f g v.
    (c71_med c323_pc c323_pc A B f g).fV v =
      (if v IN IMAGE (\a. 2 * a) A.V then f.fV (v DIV 2)
       else if v IN IMAGE (\b. 2 * b + 1) B.V then g.fV (v DIV 2) else ARB) /\
    (c71_med c323_pc c323_pc A B f g).fE v =
      (if v IN IMAGE (\a. 2 * a) A.E then f.fE (v DIV 2)
       else if v IN IMAGE (\b. 2 * b + 1) B.E then g.fE (v DIV 2) else ARB)
Proof
  rpt gen_tac >> simp[c323_med] >> rw[] >> fs[c323_half] >> rfs[c323_half] >>
  metis_tac[c323_div, c323_half]
QED

(* aux for 3.23-c1: the disjoint union, by the summand an edge comes from *)
Theorem c323_gsum_alt:
  !(A : (num,num) graph) (B : (num,num) graph) e.
    (c71_gsum c323_pc c323_pc A B).s e =
      (if e IN IMAGE (\a. 2 * a) A.E then 2 * A.s (e DIV 2)
       else if e IN IMAGE (\b. 2 * b + 1) B.E then 2 * B.s (e DIV 2) + 1 else ARB) /\
    (c71_gsum c323_pc c323_pc A B).t e =
      (if e IN IMAGE (\a. 2 * a) A.E then 2 * A.t (e DIV 2)
       else if e IN IMAGE (\b. 2 * b + 1) B.E then 2 * B.t (e DIV 2) + 1 else ARB)
Proof
  rpt gen_tac >> simp[c323_gsum] >> rw[] >> fs[c323_half] >> rfs[c323_half] >>
  metis_tac[c323_div, c323_half]
QED

(* aux for 3.23-c1: left morphism of enter+setFlag *)
Definition c323_l_def:
  c323_l = (c71_med c323_pc c323_pc) en_K sf_K (gmor_comp en_K ((c71_inj c323_pc c323_pc) en_L) en_l)
                             (gmor_comp sf_K ((c71_inj2 c323_pc c323_pc) sf_L) sf_l)
End

(* aux for 3.23-c1: right morphism of enter+setFlag *)
Definition c323_r_def:
  c323_r = (c71_med c323_pc c323_pc) en_K sf_K (gmor_comp en_K ((c71_inj c323_pc c323_pc) en_R) en_r)
                             (gmor_comp sf_K ((c71_inj2 c323_pc c323_pc) sf_R) sf_r)
End

(* aux for 3.23-c1: the match [m2, m3'] into G2 *)
Definition c323_m_def:
  c323_m = (c71_med c323_pc c323_pc) en_L sf_L e5_m e6_m
End

(* aux for 3.23-c1: context graph, G2 without what enter and setFlag delete *)
Definition c323_D_def:
  c323_D = <| V := {0n; 1n; 2n; 3n}; E := {2n; 4n; 5n}; s := t1_H.s; t := t1_H.t |>
End

Definition c323_tD_def:
  c323_tD = <| fV := restrict c323_D.V t1_tH.fV; fE := restrict c323_D.E t1_tH.fE |>
End

Definition c323_k_def:
  c323_k = (c71_med c323_pc c323_pc) en_K sf_K e5_k e6_k
End

Definition c323_f_def:
  c323_f = gmor_id c323_D
End

Definition c323_n_def:
  c323_n = (c71_med c323_pc c323_pc) en_R sf_R e5_n e6_n
End

(* aux for 3.23-c1: the coproduct objects of enter+setFlag *)
Definition c323_L_def:
  c323_L = c71_gsum c323_pc c323_pc en_L sf_L
End

Definition c323_K_def:
  c323_K = c71_gsum c323_pc c323_pc en_K sf_K
End

Definition c323_R_def:
  c323_R = c71_gsum c323_pc c323_pc en_R sf_R
End

Definition c323_tL_def:
  c323_tL = c71_med c323_pc c323_pc en_L sf_L en_tL sf_tL
End

Definition c323_tK_def:
  c323_tK = c71_med c323_pc c323_pc en_K sf_K en_tK sf_tK
End

Definition c323_tR_def:
  c323_tR = c71_med c323_pc c323_pc en_R sf_R en_tR sf_tR
End

(* aux for 3.23-c1: the inclusion of D into G4 *)
Definition c323_g_def:
  c323_g = gmor_id c323_D
End

(* aux for 3.23-c1: c323_l, computed *)
Theorem c323_l_num:
  c323_l = <| fV := \v. if v IN {0n;1;2;3;4} then v else ARB;
             fE := \e. if e IN {12n;14} then e else ARB |>
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def, c323_tR_def, c323_l_def, c323_r_def, c323_m_def, c323_k_def, c323_n_def, en_K_def, sf_K_def, en_L_def, sf_L_def, en_R_def, sf_R_def, en_l_def, sf_l_def, en_r_def, sf_r_def, en_tL_def, sf_tL_def, en_tK_def, sf_tK_def, en_tR_def, sf_tR_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def, graph_component_equality, gmor_component_equality, FUN_EQ_THM, EXTENSION,
       c323_med_alt, c323_gsum_alt, c323_gsum, c323_inj, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> rw[] >> fs[] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: c323_r, computed *)
Theorem c323_r_num:
  c323_r = <| fV := \v. if v IN {0n;1;2;4} then v else if v = 3 then 5 else ARB;
             fE := \e. if e IN {12n;14} then e else ARB |>
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def, c323_tR_def, c323_l_def, c323_r_def, c323_m_def, c323_k_def, c323_n_def, en_K_def, sf_K_def, en_L_def, sf_L_def, en_R_def, sf_R_def, en_l_def, sf_l_def, en_r_def, sf_r_def, en_tL_def, sf_tL_def, en_tK_def, sf_tK_def, en_tR_def, sf_tR_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def, graph_component_equality, gmor_component_equality, FUN_EQ_THM, EXTENSION,
       c323_med_alt, c323_gsum_alt, c323_gsum, c323_inj, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> rw[] >> fs[] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: c323_L, computed *)
Theorem c323_L_num:
  c323_L.V = {0n;1;2;3;4;6} /\ c323_L.E = {1n;3;8;10;12;14;18}
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def, c323_tR_def, c323_l_def, c323_r_def, c323_m_def, c323_k_def, c323_n_def, en_K_def, sf_K_def, en_L_def, sf_L_def, en_R_def, sf_R_def, en_l_def, sf_l_def, en_r_def, sf_r_def, en_tL_def, sf_tL_def, en_tK_def, sf_tK_def, en_tR_def, sf_tR_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def, graph_component_equality, gmor_component_equality, FUN_EQ_THM, EXTENSION,
       c323_med_alt, c323_gsum_alt, c323_gsum, c323_inj, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> rw[] >> fs[] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: c323_K, computed *)
Theorem c323_K_num:
  c323_K.V = {0n;1;2;3;4} /\ c323_K.E = {12n;14}
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def, c323_tR_def, c323_l_def, c323_r_def, c323_m_def, c323_k_def, c323_n_def, en_K_def, sf_K_def, en_L_def, sf_L_def, en_R_def, sf_R_def, en_l_def, sf_l_def, en_r_def, sf_r_def, en_tL_def, sf_tL_def, en_tK_def, sf_tK_def, en_tR_def, sf_tR_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def, graph_component_equality, gmor_component_equality, FUN_EQ_THM, EXTENSION,
       c323_med_alt, c323_gsum_alt, c323_gsum, c323_inj, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> rw[] >> fs[] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: c323_R, computed *)
Theorem c323_R_num:
  c323_R.V = {0n;1;2;3;4;5;8} /\ c323_R.E = {1n;3;5;7;12;14;16;20;22}
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def, c323_tR_def, c323_l_def, c323_r_def, c323_m_def, c323_k_def, c323_n_def, en_K_def, sf_K_def, en_L_def, sf_L_def, en_R_def, sf_R_def, en_l_def, sf_l_def, en_r_def, sf_r_def, en_tL_def, sf_tL_def, en_tK_def, sf_tK_def, en_tR_def, sf_tR_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def, graph_component_equality, gmor_component_equality, FUN_EQ_THM, EXTENSION,
       c323_med_alt, c323_gsum_alt, c323_gsum, c323_inj, gmor_comp_def, restrict_def] >>
  rw[] >> fs[] >> rw[] >> fs[] >> intLib.ARITH_TAC
QED

(* aux for 3.23-c1: the match maps are ARB outside their domains *)
Theorem c323_arb:
  (!v. v NOTIN c323_L.V ==> c323_m.fV v = ARB) /\
  (!v. v NOTIN c323_L.E ==> c323_m.fE v = ARB) /\
  (!v. v NOTIN c323_K.V ==> c323_k.fV v = ARB) /\
  (!v. v NOTIN c323_K.E ==> c323_k.fE v = ARB) /\
  (!v. v NOTIN c323_R.V ==> c323_n.fV v = ARB) /\
  (!v. v NOTIN c323_R.E ==> c323_n.fE v = ARB)
Proof
  simp[c323_L_def, c323_K_def, c323_R_def, c323_m_def, c323_k_def, c323_n_def,
       c323_med_arb]
QED

(* aux for 3.23-c1: value table of the match, context and comatch maps *)
Theorem c323_tab:
  c323_m.fV 0 = 1 /\ c323_m.fV 2 = 2 /\ c323_m.fV 4 = 3 /\ c323_m.fV 6 = 4 /\
  c323_m.fV 1 = 0 /\ c323_m.fV 3 = 3 /\
  c323_m.fE 8 = 6 /\ c323_m.fE 10 = 7 /\ c323_m.fE 12 = 4 /\ c323_m.fE 14 = 5 /\
  c323_m.fE 18 = 3 /\ c323_m.fE 1 = 0 /\ c323_m.fE 3 = 1 /\
  c323_k.fV 0 = 1 /\ c323_k.fV 2 = 2 /\ c323_k.fV 4 = 3 /\ c323_k.fV 1 = 0 /\
  c323_k.fV 3 = 3 /\ c323_k.fE 12 = 4 /\ c323_k.fE 14 = 5 /\
  c323_n.fV 0 = 1 /\ c323_n.fV 2 = 2 /\ c323_n.fV 4 = 3 /\ c323_n.fV 8 = 4 /\
  c323_n.fV 1 = 0 /\ c323_n.fV 3 = 5 /\ c323_n.fV 5 = 3 /\
  c323_n.fE 12 = 4 /\ c323_n.fE 14 = 5 /\ c323_n.fE 16 = 3 /\ c323_n.fE 20 = 6 /\
  c323_n.fE 22 = 7 /\ c323_n.fE 1 = 0 /\ c323_n.fE 3 = 1 /\ c323_n.fE 5 = 8 /\
  c323_n.fE 7 = 9
Proof
  simp[c323_m_def, c323_k_def, c323_n_def, c323_med, en_L_def, sf_L_def, en_K_def, sf_K_def, en_R_def, sf_R_def, e5_m_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def, e6_n_def]
QED

(* aux for 3.23-c1: value table of l, r, f and g *)
Theorem c323_tab2:
  c323_l.fV 0 = 0 /\ c323_l.fV 1 = 1 /\ c323_l.fV 2 = 2 /\ c323_l.fV 3 = 3 /\
  c323_l.fV 4 = 4 /\ c323_l.fE 12 = 12 /\ c323_l.fE 14 = 14 /\
  c323_r.fV 0 = 0 /\ c323_r.fV 1 = 1 /\ c323_r.fV 2 = 2 /\ c323_r.fV 3 = 5 /\
  c323_r.fV 4 = 4 /\ c323_r.fE 12 = 12 /\ c323_r.fE 14 = 14 /\
  (!v. c323_f.fV v = if v <= 3 then v else ARB) /\
  (!e. c323_f.fE e = if e = 2 \/ e = 4 \/ e = 5 then e else ARB) /\
  (!v. c323_g.fV v = if v <= 3 then v else ARB) /\
  (!e. c323_g.fE e = if e = 2 \/ e = 4 \/ e = 5 then e else ARB)
Proof
  simp[c323_l_num, c323_r_num, c323_f_def, c323_g_def, gmor_id_def, restrict_def,
       c323_D_def] >> rw[] >> fs[] >> rw[] >> fs[]
QED

(* aux for 3.23-c1: try small numeral witnesses for an existential goal *)
fun c323_ex_tac ths =
  FIRST (List.concat (map (fn n =>
    let val t = numSyntax.term_of_int n in
      [exists_tac t >> simp ths >> NO_TAC,
       disj1_tac >> exists_tac t >> simp ths >> NO_TAC,
       disj2_tac >> exists_tac t >> simp ths >> NO_TAC]
    end) (List.tabulate (24, fn i => i))));

(* aux for 3.23-c1: left square, nodes *)
Theorem c323_LV:
  spo c323_K.V c323_L.V c323_D.V c323_l.fV c323_k.fV t1_H.V c323_f.fV c323_m.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  PURE_REWRITE_TAC[c323_K_num, c323_L_num, c323_D_def, t1_H_def] >>
  simp[c323_arb, c323_tab, c323_tab2] >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  simp[c323_tab, c323_tab2, LEFT_AND_OVER_OR, EXISTS_OR_THM, EXISTS_UNIQUE_THM] >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  TRY (c323_ex_tac [c323_tab, c323_tab2]) >>
  TRY (irule (CONJUNCT1 c323_arb) >> simp[c323_L_num])
QED

(* aux for 3.23-c1: left square, edges *)
Theorem c323_LE:
  spo c323_K.E c323_L.E c323_D.E c323_l.fE c323_k.fE t1_H.E c323_f.fE c323_m.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  PURE_REWRITE_TAC[c323_K_num, c323_L_num, c323_D_def, t1_H_def] >>
  simp[c323_arb, c323_tab, c323_tab2] >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  simp[c323_tab, c323_tab2, LEFT_AND_OVER_OR, EXISTS_OR_THM, EXISTS_UNIQUE_THM] >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  TRY (c323_ex_tac [c323_tab, c323_tab2]) >>
  TRY (FIRST (map (fn th => irule th >> simp[c323_L_num, c323_K_num, c323_R_num] >> NO_TAC)
                  (CONJUNCTS c323_arb)))
QED

(* aux for 3.23-c1: right square, nodes *)
Theorem c323_RV:
  spo c323_K.V c323_R.V c323_D.V c323_r.fV c323_k.fV e6_H.V c323_g.fV c323_n.fV
Proof
  irule fagt_2_25_c2_aux_spo >>
  PURE_REWRITE_TAC[c323_K_num, c323_R_num, c323_D_def, e6_H_def] >>
  simp[c323_arb, c323_tab, c323_tab2] >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  simp[c323_tab, c323_tab2, LEFT_AND_OVER_OR, EXISTS_OR_THM, EXISTS_UNIQUE_THM] >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  TRY (c323_ex_tac [c323_tab, c323_tab2]) >>
  TRY (FIRST (map (fn th => irule th >> simp[c323_L_num, c323_K_num, c323_R_num] >> NO_TAC)
                  (CONJUNCTS c323_arb)))
QED

(* aux for 3.23-c1: right square, edges *)
Theorem c323_RE:
  spo c323_K.E c323_R.E c323_D.E c323_r.fE c323_k.fE e6_H.E c323_g.fE c323_n.fE
Proof
  irule fagt_2_25_c2_aux_spo >>
  PURE_REWRITE_TAC[c323_K_num, c323_R_num, c323_D_def, e6_H_def] >>
  simp[c323_arb, c323_tab, c323_tab2] >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  simp[c323_tab, c323_tab2, LEFT_AND_OVER_OR, EXISTS_OR_THM, EXISTS_UNIQUE_THM] >>
  rpt strip_tac >> gvs[c323_tab, c323_tab2] >>
  TRY (c323_ex_tac [c323_tab, c323_tab2]) >>
  TRY (FIRST (map (fn th => irule th >> simp[c323_L_num, c323_K_num, c323_R_num] >> NO_TAC)
                  (CONJUNCTS c323_arb)))
QED

(* aux for 3.23-c1: concrete typing facts of the parallel step *)
Theorem c323_T:
  wf_graph c323_D /\
  is_typed_graph ME_TG c323_D c323_tD /\
  is_typed_gmor ME_TG sf_L sf_tL t1_H t1_tH e6_m /\
  is_typed_gmor ME_TG en_K en_tK c323_D c323_tD e5_k /\
  is_typed_gmor ME_TG (sf_K : (num,num) graph) (sf_tK : (num,num,num,num) gmor) c323_D c323_tD (e6_k : (num,num,num,num) gmor) /\
  is_typed_gmor ME_TG en_R en_tR e6_H e6_tH e5_n /\
  is_typed_gmor ME_TG c323_D c323_tD t1_H t1_tH c323_f /\
  is_typed_gmor ME_TG c323_D c323_tD e6_H e6_tH c323_g
Proof
  PURE_REWRITE_TAC[fagt_2_6_mor_def, fagt_2_6_def, fagt_2_4_def, fagt_2_1_def,
    ME_TG_def, c323_D_def, c323_tD_def, c323_f_def, c323_g_def, gmor_id_def,
    restrict_def, sf_L_def, sf_tL_def, sf_K_def, sf_tK_def, en_K_def, en_tK_def,
    en_R_def, en_tR_def, t1_H_def, t1_tH_def, sf_H_def, sf_tH_def, e6_H_def,
    e6_tH_def, e6_m_def, e5_k_def, e6_k_def, e5_n_def] >>
  SIMP_TAC (srw_ss()) [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  rpt strip_tac >> rw[]
QED

(* aux for 3.23-c1: the typings of G2 and G4 are ARB off the graph *)
Theorem c323_tarb:
  (!d. d NOTIN t1_H.V ==> t1_tH.fV d = ARB) /\
  (!d. d NOTIN t1_H.E ==> t1_tH.fE d = ARB) /\
  (!d. d NOTIN e6_H.V ==> e6_tH.fV d = ARB) /\
  (!d. d NOTIN e6_H.E ==> e6_tH.fE d = ARB)
Proof
  simp[t1_H_def, t1_tH_def, sf_tH_def, e6_H_def, e6_tH_def] >> rw[]
QED

(* aux for 3.23-c1: composition of typed graph morphisms *)
Theorem c323_tcomp:
  !TG (A : ('v,'e) graph) tA (B : ('v,'e) graph) tB (Cc : ('v,'e) graph) tC f g.
    wf_graph A /\ wf_graph B /\ wf_graph Cc /\
    is_typed_gmor TG A tA B tB f /\ is_typed_gmor TG B tB Cc tC g ==>
    is_typed_gmor TG A tA Cc tC (gmor_comp A g f)
Proof
  rw[fagt_2_6_mor_def, fagt_2_6_def, gmor_comp_def, restrict_def,
     fagt_2_4_def, fagt_2_1_def] >>
  fs[]
QED

(* aux for 3.23-c1: a concrete graph pushout with compatible typings is a typed pushout *)
Theorem c323_po:
  !(TG : ('a,'b) graph) (Kg : ('a,'b) graph) tK L tL Dg tD G tG l k f m.
    wf_graph TG /\ wf_graph Kg /\ wf_graph L /\ wf_graph Dg /\
    gpo Kg L Dg l k G f m /\
    is_typed_gmor TG Kg tK L tL l /\ is_typed_gmor TG Kg tK Dg tD k /\
    is_typed_gmor TG L tL G tG m /\ is_typed_gmor TG Dg tD G tG f /\
    (!d. d NOTIN G.V ==> tG.fV d = ARB) /\ (!d. d NOTIN G.E ==> tG.fE d = ARB) ==>
    is_pushout (GraphsTG TG) ((Kg,tK),(L,tL),(Dg,tD),(G,tG)) (l,k) (f,m)
Proof
  rpt strip_tac >>
  `gmed L Dg G f m tD tL = tG` by
    (irule fagt_3_6_c5_aux_medgen >> rpt conj_tac >>
     TRY (qexistsl_tac [`Kg`, `l`, `k`] >> fs[gcompat_def, fagt_2_6_mor_def] >> NO_TAC) >>
     fs[fagt_2_6_mor_def]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule fagt_3_8_c1_aux_TPO >> fs[fagt_2_6_mor_def]
QED

(* aux for 3.23-c1: the tagged sum is a coproduct of typed graphs *)
Theorem c323_cop:
  !(TG : (num,num) graph) A tA B tB.
    wf_graph A /\ wf_graph B /\ is_gmor A TG tA /\ is_gmor B TG tB ==>
    is_coproduct (GraphsTG TG)
      ((A,tA),(B,tB),((c71_gsum c323_pc c323_pc) A B, (c71_med c323_pc c323_pc) A B tA tB)) ((c71_inj c323_pc c323_pc) A, (c71_inj2 c323_pc c323_pc) B)
Proof
  rpt strip_tac >> irule fagt_7_1_c5_aux_8 >> simp[c323_pc_inj]
QED

(* aux for 3.23-c1: copairing of graph morphisms *)
Theorem c323_cp_ok:
  !(A : (num,num) graph) (B : (num,num) graph) (X : (num,num) graph) f g.
    wf_graph A /\ wf_graph B /\ is_gmor A X f /\ is_gmor B X g ==>
    is_gmor (c71_gsum c323_pc c323_pc A B) X (c71_med c323_pc c323_pc A B f g) /\
    gmor_comp A (c71_med c323_pc c323_pc A B f g) (c71_inj c323_pc c323_pc A) = f /\
    gmor_comp B (c71_med c323_pc c323_pc A B f g) (c71_inj2 c323_pc c323_pc B) = g
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`c323_pc`,`c323_pc`,`A`,`B`] mp_tac
    (INST_TYPE [``:'e`` |-> ``:num``, ``:'v`` |-> ``:num``] fagt_7_1_c5_aux_2) >>
  impl_tac >- simp[c323_pc_inj] >>
  strip_tac >> first_x_assum kall_tac >>
  first_x_assum (qspecl_then [`X`,`f`,`g`] mp_tac) >> simp[]
QED

(* aux for 3.23-c1: copairing of typed morphisms is typed and splits *)
Theorem c323_med_typed:
  !(TG : (num,num) graph) (A : (num,num) graph) tA (B : (num,num) graph) tB (X : (num,num) graph) tX f g.
    wf_graph A /\ wf_graph B /\ wf_graph X /\
    is_typed_gmor TG A tA X tX f /\ is_typed_gmor TG B tB X tX g ==>
    is_typed_gmor TG (c71_gsum c323_pc c323_pc A B) (c71_med c323_pc c323_pc A B tA tB) X tX (c71_med c323_pc c323_pc A B f g) /\
    gmor_comp A (c71_med c323_pc c323_pc A B f g) (c71_inj c323_pc c323_pc A) = f /\
    gmor_comp B (c71_med c323_pc c323_pc A B f g) (c71_inj2 c323_pc c323_pc B) = g
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor A TG tA /\ is_gmor B TG tB /\ is_gmor A X f /\ is_gmor B X g /\
   is_gmor X TG tX` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  `is_gmor (c71_gsum c323_pc c323_pc A B) TG (c71_med c323_pc c323_pc A B tA tB)` by
    (qspecl_then [`A`,`B`,`TG`,`tA`,`tB`] mp_tac c323_cp_ok >> simp[]) >>
  `is_gmor (c71_gsum c323_pc c323_pc A B) X (c71_med c323_pc c323_pc A B f g) /\
   gmor_comp A (c71_med c323_pc c323_pc A B f g) (c71_inj c323_pc c323_pc A) = f /\
   gmor_comp B (c71_med c323_pc c323_pc A B f g) (c71_inj2 c323_pc c323_pc B) = g` by
    (qspecl_then [`A`,`B`,`X`,`f`,`g`] mp_tac c323_cp_ok >> simp[]) >>
  fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  simp[c323_gsum, c323_med, PULL_EXISTS, c323_half] >> rw[] >> fs[c323_half]
QED

(* aux for 3.23-c1: the disjoint union of well-formed graphs is well formed *)
Theorem c323_wf:
  !(A : (num,num) graph) (B : (num,num) graph).
    wf_graph A /\ wf_graph B ==> wf_graph (c71_gsum c323_pc c323_pc A B)
Proof
  rpt strip_tac >>
  qspecl_then [`c323_pc`,`c323_pc`,`A`,`B`] mp_tac
    (INST_TYPE [``:'e`` |-> ``:num``, ``:'v`` |-> ``:num``] fagt_7_1_c5_aux_2) >>
  impl_tac >- simp[c323_pc_inj] >> simp[]
QED

(* aux for 3.23-c1: a typed production gives a production of GraphsTG over gr322_M *)
Theorem c323_prod_ok:
  !(TG : (num,num) graph) (L : (num,num) graph) tL K tK R tR l r.
    is_tprod TG L tL K tK R tR l r ==>
    is_production (GraphsTG TG) gr322_M (L,tL) (K,tK) (R,tR) l r
Proof
  rw[is_tprod_def, fagt_5_1_def, GraphsTG_def, gr322_M_def] >> metis_tac[]
QED

(* aux for 3.23-c1: the induced left (or right) morphism of a parallel production *)
Theorem c323_par_gen:
  !(TG : (num,num) graph) (L1 : (num,num) graph) tL1 (K1 : (num,num) graph) tK1 l1
    (L2 : (num,num) graph) tL2 (K2 : (num,num) graph) tK2 l2.
    wf_graph L1 /\ wf_graph K1 /\ wf_graph L2 /\ wf_graph K2 /\
    is_typed_gmor TG K1 tK1 L1 tL1 l1 /\ is_typed_gmor TG K2 tK2 L2 tL2 l2 ==>
    is_typed_gmor TG (c71_gsum c323_pc c323_pc K1 K2) (c71_med c323_pc c323_pc K1 K2 tK1 tK2)
      (c71_gsum c323_pc c323_pc L1 L2) (c71_med c323_pc c323_pc L1 L2 tL1 tL2)
      (c71_med c323_pc c323_pc K1 K2 (gmor_comp K1 (c71_inj c323_pc c323_pc L1) l1) (gmor_comp K2 (c71_inj2 c323_pc c323_pc L2) l2)) /\
    gmor_comp K1 (c71_med c323_pc c323_pc K1 K2 (gmor_comp K1 (c71_inj c323_pc c323_pc L1) l1) (gmor_comp K2 (c71_inj2 c323_pc c323_pc L2) l2))
      (c71_inj c323_pc c323_pc K1) = gmor_comp K1 (c71_inj c323_pc c323_pc L1) l1 /\
    gmor_comp K2 (c71_med c323_pc c323_pc K1 K2 (gmor_comp K1 (c71_inj c323_pc c323_pc L1) l1) (gmor_comp K2 (c71_inj2 c323_pc c323_pc L2) l2))
      (c71_inj2 c323_pc c323_pc K2) = gmor_comp K2 (c71_inj2 c323_pc c323_pc L2) l2
Proof
  rpt gen_tac >> strip_tac >>
  `is_gmor L1 TG tL1 /\ is_gmor L2 TG tL2` by fs[fagt_2_6_mor_def, fagt_2_6_def] >>
  qspecl_then [`TG`,`L1`,`tL1`,`L2`,`tL2`] mp_tac c323_cop >>
  simp[fagt_A_26_def, GraphsTG_def] >> strip_tac >>
  irule c323_med_typed >> simp[] >> metis_tac[c323_tcomp]
QED

(* aux for 3.23-c1: enter+setFlag is a typed production *)
Theorem c323_tprod:
  is_tprod ME_TG c323_L c323_tL c323_K c323_tK c323_R c323_tR c323_l c323_r /\
  gmor_comp en_K c323_l (c71_inj c323_pc c323_pc en_K) = gmor_comp en_K (c71_inj c323_pc c323_pc en_L) en_l /\
  gmor_comp sf_K c323_l (c71_inj2 c323_pc c323_pc sf_K) = gmor_comp sf_K (c71_inj2 c323_pc c323_pc sf_L) sf_l /\
  gmor_comp en_K c323_r (c71_inj c323_pc c323_pc en_K) = gmor_comp en_K (c71_inj c323_pc c323_pc en_R) en_r /\
  gmor_comp sf_K c323_r (c71_inj2 c323_pc c323_pc sf_K) = gmor_comp sf_K (c71_inj2 c323_pc c323_pc sf_R) sf_r
Proof
  assume_tac fagt_3_6_u1_aux_enter_tprod >> assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  fs[is_tprod_def] >>
  qspecl_then [`ME_TG`,`en_L`,`en_tL`,`en_K`,`en_tK`,`en_l`,`sf_L`,`sf_tL`,`sf_K`,`sf_tK`,`sf_l`]
    mp_tac c323_par_gen >>
  qspecl_then [`ME_TG`,`en_R`,`en_tR`,`en_K`,`en_tK`,`en_r`,`sf_R`,`sf_tR`,`sf_K`,`sf_tK`,`sf_r`]
    mp_tac c323_par_gen >>
  simp[GSYM c323_L_def, GSYM c323_K_def, GSYM c323_R_def, GSYM c323_tL_def,
       GSYM c323_tK_def, GSYM c323_tR_def, GSYM c323_l_def, GSYM c323_r_def] >>
  rpt strip_tac >> fs[fagt_2_6_mor_def] >>
  `wf_graph c323_L /\ wf_graph c323_K /\ wf_graph c323_R` by
    (PURE_REWRITE_TAC[c323_L_def, c323_K_def, c323_R_def] >>
     rpt conj_tac >> irule c323_wf >> simp[]) >>
  simp[fagt_2_4_inj_def, c323_l_num, c323_r_num, c323_K_num] >> rw[] >> fs[]
QED

(* aux for 3.23-c1: copairing of typed morphisms is typed *)
Theorem c323_med_typed1:
  !(TG : (num,num) graph) (A : (num,num) graph) tA (B : (num,num) graph) tB (X : (num,num) graph) tX f g.
    wf_graph A /\ wf_graph B /\ wf_graph X /\
    is_typed_gmor TG A tA X tX f /\ is_typed_gmor TG B tB X tX g ==>
    is_typed_gmor TG (c71_gsum c323_pc c323_pc A B) (c71_med c323_pc c323_pc A B tA tB) X tX (c71_med c323_pc c323_pc A B f g)
Proof
  metis_tac[c323_med_typed]
QED

(* aux for 3.23-c1: match, context morphism and comatch are typed *)
Theorem c323_typed:
  is_typed_gmor ME_TG c323_L c323_tL t1_H t1_tH c323_m /\
  is_typed_gmor ME_TG c323_K c323_tK c323_D c323_tD c323_k /\
  is_typed_gmor ME_TG c323_R c323_tR e6_H e6_tH c323_n
Proof
  assume_tac fagt_3_6_u1_aux_enter_tprod >> assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  assume_tac c323_T >> assume_tac fagt_3_6_c5_aux_T2 >> assume_tac fagt_3_6_c6_aux_T3 >>
  assume_tac fagt_3_6_c4_aux_wf >> assume_tac fagt_3_6_c6_aux_wf >>
  fs[is_tprod_def] >>
  PURE_REWRITE_TAC[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def,
                   c323_tR_def, c323_m_def, c323_k_def, c323_n_def] >>
  rpt conj_tac >> irule c323_med_typed1 >> simp[]
QED

(* aux for 3.23-c1: both squares are typed pushouts *)
Theorem c323_pos:
  is_pushout (GraphsTG ME_TG) ((c323_K,c323_tK),(c323_L,c323_tL),(c323_D,c323_tD),(t1_H,t1_tH))
    (c323_l,c323_k) (c323_f,c323_m) /\
  is_pushout (GraphsTG ME_TG) ((c323_K,c323_tK),(c323_R,c323_tR),(c323_D,c323_tD),(e6_H,e6_tH))
    (c323_r,c323_k) (c323_g,c323_n)
Proof
  assume_tac c323_tprod >> assume_tac c323_typed >> assume_tac c323_T >>
  assume_tac fagt_3_6_c4_aux_wf >> assume_tac fagt_3_6_c6_aux_wf >>
  assume_tac fagt_3_6_c5_aux_wfTG >> assume_tac c323_tarb >>
  fs[is_tprod_def] >> conj_tac >> irule c323_po >>
  fs[gpo_def, c323_LV, c323_LE, c323_RV, c323_RE, fagt_2_6_mor_def]
QED

(* Claim 3.23-c1 p52 l50 | deps: Def 3.22, Constr 3.6-u1, Constr 3.21-u1, Claim 3.6-c5, Claim 3.6-c6 | proof: own *)
Theorem fagt_3_23_c1:
  is_parallel_direct_typed_graph_trans ME_TG
    ((en_L,en_tL),(en_K,en_tK),(en_R,en_tR),en_l,en_r)
    ((sf_L,sf_tL),(sf_K,sf_tK),(sf_R,sf_tR),sf_l,sf_r)
    ((c323_L,c323_tL),(c323_K,c323_tK),(c323_R,c323_tR),c323_l,c323_r)
    (c71_inj c323_pc c323_pc en_L, c71_inj2 c323_pc c323_pc sf_L) (c71_inj c323_pc c323_pc en_K, c71_inj2 c323_pc c323_pc sf_K) (c71_inj c323_pc c323_pc en_R, c71_inj2 c323_pc c323_pc sf_R)
    (t1_H,t1_tH) (c323_D,c323_tD) (e6_H,e6_tH)
    (c71_med c323_pc c323_pc en_L sf_L e5_m e6_m, c323_k, c323_n, c323_f, c323_g)
Proof
  REWRITE_TAC[GSYM c323_m_def] >>
  assume_tac fagt_3_6_u1_aux_enter_tprod >> assume_tac fagt_3_6_u1_aux_setFlag_tprod >>
  assume_tac c323_tprod >> assume_tac c323_typed >> assume_tac c323_T >>
  assume_tac c323_pos >> assume_tac fagt_3_6_c4_aux_wf >> assume_tac fagt_3_6_c6_aux_wf >>
  assume_tac fagt_3_6_c6_aux_T1 >>
  imp_res_tac c323_prod_ok >>
  assume_tac (MATCH_MP c323_prod_ok (CONJUNCT1 c323_tprod)) >>
  fs[is_tprod_def] >>
  `is_coproduct (GraphsTG ME_TG) ((en_L,en_tL),(sf_L,sf_tL),(c323_L,c323_tL))
     (c71_inj c323_pc c323_pc en_L, c71_inj2 c323_pc c323_pc sf_L) /\
   is_coproduct (GraphsTG ME_TG) ((en_K,en_tK),(sf_K,sf_tK),(c323_K,c323_tK))
     (c71_inj c323_pc c323_pc en_K, c71_inj2 c323_pc c323_pc sf_K) /\
   is_coproduct (GraphsTG ME_TG) ((en_R,en_tR),(sf_R,sf_tR),(c323_R,c323_tR))
     (c71_inj c323_pc c323_pc en_R, c71_inj2 c323_pc c323_pc sf_R)` by
    (PURE_REWRITE_TAC[c323_L_def, c323_K_def, c323_R_def, c323_tL_def, c323_tK_def,
                      c323_tR_def] >>
     rpt conj_tac >> irule c323_cop >> fs[fagt_2_6_def]) >>
  simp[fagt_3_22_typed_trans_def, fagt_5_16_trans_def, fagt_5_16_def, fagt_5_2_def] >>
  simp[GraphsTG_def] >> fs[fagt_2_6_mor_def]
QED
