Theory graph2_19u1

Ancestors graph2_3 graph2_2 graph2_1 pred_set relation

(* aux for 2.19-u1: a, b, c, d are 10, 11, 12, 13 *)
Definition e219_A_def:
  e219_A = {10n; 11; 12; 13}
End

(* aux for 2.19-u1 *)
Definition e219_B_def:
  e219_B = {1n; 2; 3; 4}
End

(* aux for 2.19-u1 *)
Definition e219_C_def:
  e219_C = {5n; 6; 7; 8}
End

(* aux for 2.19-u1: the class [x] is its representative x *)
Definition e219_D_def:
  e219_D = {1n; 3; 4; 8}
End

(* aux for 2.19-u1 *)
Definition e219_f_def:
  e219_f = \x:num. if x = 10 then 1n else if x = 11 \/ x = 12 then 2
                   else if x = 13 then 3 else ARB
End

(* aux for 2.19-u1 *)
Definition e219_g_def:
  e219_g = \x:num. if x = 10 \/ x = 11 then 5n else if x = 12 then 6
                   else if x = 13 then 7 else ARB
End

(* aux for 2.19-u1 *)
Definition e219_f'_def:
  e219_f' = \x:num. if x = 5 \/ x = 6 then 1n else if x = 7 then 3
                    else if x = 8 then 8 else ARB
End

(* aux for 2.19-u1 *)
Definition e219_g'_def:
  e219_g' = \x:num. if x = 1 \/ x = 2 then 1n else if x = 3 then 3
                    else if x = 4 then 4 else ARB
End

(* aux for 2.19-u1: G_A has nodes a1, a2, a3 = 1, 2, 3 and edges a1->a3 = 1, a1->a2 = 2 *)
Definition e219_GA_def:
  e219_GA = <| V := {1n; 2; 3} ; E := {1n; 2} ;
               s := \e. if e = 1 \/ e = 2 then 1n else ARB ;
               t := \e. if e = 1 then 3n else if e = 2 then 2 else ARB |>
End

(* aux for 2.19-u1: G_B has nodes b1..b4 = 1..4 and edges b1->b3 = 1, b2->b4 = 2 *)
Definition e219_GB_def:
  e219_GB = <| V := {1n; 2; 3; 4} ; E := {1n; 2} ;
               s := \e. if e = 1 then 1n else if e = 2 then 2 else ARB ;
               t := \e. if e = 1 then 3n else if e = 2 then 4 else ARB |>
End

(* aux for 2.19-u1: G_C has nodes c1, c2 = 1, 2 and edges c1->c2 = 1, the loop at c1 = 2 *)
Definition e219_GC_def:
  e219_GC = <| V := {1n; 2} ; E := {1n; 2} ;
               s := \e. if e = 1 \/ e = 2 then 1n else ARB ;
               t := \e. if e = 1 then 2n else if e = 2 then 1 else ARB |>
End

(* aux for 2.19-u1: G_D has nodes d1, d2, d3 = 1, 2, 3 and edges the loop at d1 = 1, d2->d3 = 2 *)
Definition e219_GD_def:
  e219_GD = <| V := {1n; 2; 3} ; E := {1n; 2} ;
               s := \e. if e = 1 then 1n else if e = 2 then 2 else ARB ;
               t := \e. if e = 1 then 1n else if e = 2 then 3 else ARB |>
End

(* aux for 2.19-u1: G_A -> G_B *)
Definition e219_gf_def:
  e219_gf = <| fV := \v. if v = 1 then 1n else if v = 2 \/ v = 3 then 3 else ARB ;
               fE := \e. if e = 1 \/ e = 2 then 1n else ARB |>
End

(* aux for 2.19-u1: G_A -> G_C *)
Definition e219_gg_def:
  e219_gg = <| fV := \v. if v = 1 \/ v = 3 then 1n else if v = 2 then 2 else ARB ;
               fE := \e. if e = 1 then 2n else if e = 2 then 1 else ARB |>
End

(* aux for 2.19-u1: G_C -> G_D *)
Definition e219_gf'_def:
  e219_gf' = <| fV := \v. if v = 1 \/ v = 2 then 1n else ARB ;
                fE := \e. if e = 1 \/ e = 2 then 1n else ARB |>
End

(* aux for 2.19-u1: G_B -> G_D *)
Definition e219_gg'_def:
  e219_gg' = <| fV := \v. if v = 1 \/ v = 3 then 1n else if v = 2 then 2
                          else if v = 4 then 3 else ARB ;
                fE := \e. if e = 1 then 1n else if e = 2 then 2 else ARB |>
End

(* Constr 2.19-u1 p30 l47 | deps: Def 2.16, Fact 2.17, Constr 2.18-u1 | proof: book *)
Definition fagt_2_19_u1_def:
  fagt_2_19_u1 =
    ((e219_A, e219_B, e219_C, e219_D, e219_f, e219_g, e219_f', e219_g'),
     (e219_GA, e219_GB, e219_GC, e219_GD, e219_gf, e219_gg, e219_gf', e219_gg'))
End

(* aux for 2.19-u1: spo from its parts, the equivalence only one way *)
Theorem fagt_2_19_u1_aux_spo:
  (!c. c IN C ==> f' c IN D) /\ (!b. b IN B ==> g' b IN D) /\
  (!c. c NOTIN C ==> f' c = ARB) /\ (!b. b NOTIN B ==> g' b = ARB) /\
  (!z. z IN D ==> (?b. b IN B /\ g' b = z) \/ (?c. c IN C /\ f' c = z)) /\
  (!a. a IN A ==> g' (f a) = f' (g a)) /\
  (!u v. po_ok B C u /\ po_ok B C v /\ po_val f' g' u = po_val f' g' v ==>
         EQC (po_rel A f g) u v) ==>
  spo A B C f g D f' g'
Proof
  rw[spo_def] >> eq_tac >- metis_tac[] >>
  metis_tac[spo_aux_1]
QED

(* aux for 2.19-u1 *)
Theorem fagt_2_19_u1_aux_rel:
  a IN A ==> EQC (po_rel A f g) (INL (f a)) (INR (g a))
Proof
  strip_tac >> irule EQC_R >> rw[po_rel_def] >> metis_tac[]
QED

(* aux for 2.19-u1: the quotient of Rem 2.18 for the sets *)
Theorem fagt_2_19_u1_aux_sets:
  spo e219_A e219_B e219_C e219_f e219_g e219_D e219_f' e219_g'
Proof
  irule fagt_2_19_u1_aux_spo >>
  `!x y. EQC (po_rel e219_A e219_f e219_g) x y ==> EQC (po_rel e219_A e219_f e219_g) y x`
    by metis_tac[EQC_SYM] >>
  `EQC (po_rel e219_A e219_f e219_g) (INL 1) (INR 5) /\
   EQC (po_rel e219_A e219_f e219_g) (INL 2) (INR 5) /\
   EQC (po_rel e219_A e219_f e219_g) (INL 2) (INR 6) /\
   EQC (po_rel e219_A e219_f e219_g) (INL 3) (INR 7)` by
    (rpt conj_tac >> irule EQC_R >>
     simp[po_rel_def, e219_A_def, e219_f_def, e219_g_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt conj_tac >>
  TRY (simp[e219_A_def, e219_B_def, e219_C_def, e219_D_def, e219_f_def,
          e219_g_def, e219_f'_def, e219_g'_def,
            RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  rpt Cases >> simp[po_ok_def, po_val_def, e219_B_def, e219_C_def, e219_f'_def, e219_g'_def] >>
  rw[] >> fs[] >> metis_tac[EQC_SYM, EQC_TRANS, EQC_REFL]
QED

(* aux for 2.19-u1: the quotient of Rem 2.18 for the nodes *)
Theorem fagt_2_19_u1_aux_V:
  spo e219_GA.V e219_GB.V e219_GC.V e219_gf.fV e219_gg.fV e219_GD.V
      e219_gf'.fV e219_gg'.fV
Proof
  irule fagt_2_19_u1_aux_spo >>
  qmatch_goalsub_abbrev_tac `EQC R` >>
  `EQC R (INL 1) (INR 1) /\ EQC R (INL 3) (INR 2) /\ EQC R (INL 3) (INR 1)` by
    (rpt conj_tac >> irule EQC_R >>
     simp[Abbr`R`, po_rel_def, e219_GA_def, e219_gf_def, e219_gg_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt conj_tac >>
  TRY (simp[e219_GA_def, e219_GB_def, e219_GC_def, e219_GD_def, e219_gf_def,
          e219_gg_def, e219_gf'_def, e219_gg'_def,
            RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  rpt Cases >> simp[po_ok_def, po_val_def, e219_GB_def, e219_GC_def, e219_gf'_def, e219_gg'_def] >>
  rw[] >> fs[] >> metis_tac[EQC_SYM, EQC_TRANS, EQC_REFL]
QED

(* aux for 2.19-u1: the quotient of Rem 2.18 for the edges *)
Theorem fagt_2_19_u1_aux_E:
  spo e219_GA.E e219_GB.E e219_GC.E e219_gf.fE e219_gg.fE e219_GD.E
      e219_gf'.fE e219_gg'.fE
Proof
  irule fagt_2_19_u1_aux_spo >>
  qmatch_goalsub_abbrev_tac `EQC R` >>
  `EQC R (INL 1) (INR 2) /\ EQC R (INL 1) (INR 1)` by
    (rpt conj_tac >> irule EQC_R >>
     simp[Abbr`R`, po_rel_def, e219_GA_def, e219_gf_def, e219_gg_def, RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt conj_tac >>
  TRY (simp[e219_GA_def, e219_GB_def, e219_GC_def, e219_GD_def, e219_gf_def,
          e219_gg_def, e219_gf'_def, e219_gg'_def,
            RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
       rw[] >> fs[] >> NO_TAC) >>
  rpt Cases >> simp[po_ok_def, po_val_def, e219_GB_def, e219_GC_def, e219_gf'_def, e219_gg'_def] >>
  rw[] >> fs[] >> metis_tac[EQC_SYM, EQC_TRANS, EQC_REFL]
QED

(* aux for 2.19-u1: the four graphs and four morphisms *)
Theorem fagt_2_19_u1_aux_G:
  wf_graph e219_GA /\ wf_graph e219_GB /\ wf_graph e219_GC /\ wf_graph e219_GD /\
  is_gmor e219_GA e219_GB e219_gf /\ is_gmor e219_GA e219_GC e219_gg /\
  is_gmor e219_GC e219_GD e219_gf' /\ is_gmor e219_GB e219_GD e219_gg'
Proof
  rw[fagt_2_1_def, fagt_2_4_def, e219_GA_def, e219_GB_def, e219_GC_def,
     e219_GD_def, e219_gf_def, e219_gg_def, e219_gf'_def, e219_gg'_def] >>
  rw[] >> fs[]
QED

(* Constr 2.19-u1 p30 l47 | deps: Def 2.16, Fact 2.17, Constr 2.18-u1 | proof: book *)
Theorem fagt_2_19_u1:
  fagt_2_19_u1 = ((A,B,C,D,f,g,f',g'), (GA,GB,GC,GD,gf,gg,gf',gg')) ==>
  (* the classes [1], [3], [4], [8] of B + C *)
  {u | po_ok B C u /\ po_val f' g' u = 1} = {INL 1; INL 2; INR 5; INR 6} /\
  {u | po_ok B C u /\ po_val f' g' u = 3} = {INL 3; INR 7} /\
  {u | po_ok B C u /\ po_val f' g' u = 4} = {INL 4} /\
  {u | po_ok B C u /\ po_val f' g' u = 8} = {INR 8} /\
  spo A B C f g D f' g' /\
  is_pushout Sets (A,B,C,D) (f,g) (f',g') /\
  gpo GA GB GC gf gg GD gf' gg' /\
  is_pushout Graphs (GA,GB,GC,GD) (gf,gg) (gf',gg')
Proof
  simp[fagt_2_19_u1_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  `gpo e219_GA e219_GB e219_GC e219_gf e219_gg e219_GD e219_gf' e219_gg'` by
    simp[gpo_def, fagt_2_19_u1_aux_G, fagt_2_19_u1_aux_V, fagt_2_19_u1_aux_E] >>
  `e219_f IN Sets.hom e219_A e219_B /\ e219_g IN Sets.hom e219_A e219_C` by
    (simp[Sets_def, e219_A_def, e219_B_def, e219_C_def, e219_f_def,
          e219_g_def] >> rw[] >> fs[]) >>
  `is_pushout Sets (e219_A,e219_B,e219_C,e219_D) (e219_f,e219_g) (e219_f',e219_g')`
    by metis_tac[fagt_2_17_aux_sets, fagt_2_19_u1_aux_sets] >>
  `is_pushout Graphs (e219_GA,e219_GB,e219_GC,e219_GD) (e219_gf,e219_gg) (e219_gf',e219_gg')`
    by metis_tac[fagt_2_17, fagt_2_19_u1_aux_G] >>
  simp[fagt_2_19_u1_aux_sets] >> simp[EXTENSION] >> rpt conj_tac >> Cases >>
  simp[po_ok_def, po_val_def, e219_B_def, e219_C_def, e219_f'_def,
       e219_g'_def] >> rw[] >> fs[]
QED
