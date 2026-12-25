Theory graph2_26u1

Ancestors graph2_2b graph2_2 graph2_1 pred_set

(* aux for 2.26-u1 *)
Definition e226_B_def:
  e226_B = {1n; 2; 3; 4}
End

(* aux for 2.26-u1 *)
Definition e226_C_def:
  e226_C = {5n; 6; 7}
End

(* aux for 2.26-u1: a, b, c, d are 10, 11, 12, 13 *)
Definition e226_D_def:
  e226_D = {10n; 11; 12; 13}
End

(* aux for 2.26-u1: the pair (x,y) is 10 * x + y *)
Definition e226_A_def:
  e226_A = {51n; 52; 63}
End

(* aux for 2.26-u1 *)
Definition e226_g_def:
  e226_g = \x:num. if x = 1 \/ x = 2 then 10n else if x = 3 then 11
                   else if x = 4 then 12 else ARB
End

(* aux for 2.26-u1 *)
Definition e226_f_def:
  e226_f = \x:num. if x = 5 then 10n else if x = 6 then 11
                   else if x = 7 then 13 else ARB
End

(* aux for 2.26-u1: f'(x,y) = y *)
Definition e226_f'_def:
  e226_f' = \x:num. if x = 51 then 1n else if x = 52 then 2
                    else if x = 63 then 3 else ARB
End

(* aux for 2.26-u1: g'(x,y) = x *)
Definition e226_g'_def:
  e226_g' = \x:num. if x = 51 \/ x = 52 then 5n else if x = 63 then 6 else ARB
End

(* aux for 2.26-u1: G_D has nodes d1, d2, d3 = 1, 2, 3 and edges d1->d2 = 1, d1->d3 = 2, d2->d3 = 3 *)
Definition e226_GD_def:
  e226_GD = <| V := {1n; 2; 3} ; E := {1n; 2; 3} ;
               s := \e. if e = 1 \/ e = 2 then 1n else if e = 3 then 2 else ARB ;
               t := \e. if e = 1 then 2n else if e = 2 \/ e = 3 then 3 else ARB |>
End

(* aux for 2.26-u1: G_B has nodes b1, b2, b3 = 1, 2, 3 and edges b1->b2 = 1, b1->b3 = 2 *)
Definition e226_GB_def:
  e226_GB = <| V := {1n; 2; 3} ; E := {1n; 2} ;
               s := \e. if e = 1 \/ e = 2 then 1n else ARB ;
               t := \e. if e = 1 then 2n else if e = 2 then 3 else ARB |>
End

(* aux for 2.26-u1: G_C has nodes c1, c2, c3 = 1, 2, 3 and edges c1->c2 = 1, c2->c3 = 3 *)
Definition e226_GC_def:
  e226_GC = <| V := {1n; 2; 3} ; E := {1n; 3} ;
               s := \e. if e = 1 then 1n else if e = 3 then 2 else ARB ;
               t := \e. if e = 1 then 2n else if e = 3 then 3 else ARB |>
End

(* aux for 2.26-u1: G_A has nodes a1, a2, a3 = 1, 2, 3 and edge a1->a2 = 1 *)
Definition e226_GA_def:
  e226_GA = <| V := {1n; 2; 3} ; E := {1n} ;
               s := \e. if e = 1 then 1n else ARB ;
               t := \e. if e = 1 then 2n else ARB |>
End

(* Constr 2.26-u1 p34 l45 | deps: Def 2.22, Fact 2.23 | proof: book *)
Definition fagt_2_26_u1_def:
  fagt_2_26_u1 =
    ((e226_A, e226_B, e226_C, e226_D, e226_f, e226_g, e226_f', e226_g'),
     (e226_GA, e226_GB, e226_GC, e226_GD,
      gmor_id e226_GC, gmor_id e226_GB, gmor_id e226_GA, gmor_id e226_GA))
End

(* aux for 2.26-u1: G_A is the intersection of G_B and G_C in G_D *)
Theorem fagt_2_26_u1_aux_inter:
  graph_inter e226_GB e226_GC = e226_GA /\
  subgraph e226_GB e226_GD /\ subgraph e226_GC e226_GD
Proof
  rw[graph_inter_def, subgraph_def, fagt_2_1_def, restrict_def, e226_GA_def,
     e226_GB_def, e226_GC_def, e226_GD_def, EXTENSION, FUN_EQ_THM] >>
  rw[] >> fs[]
QED

(* Constr 2.26-u1 p34 l45 | deps: Def 2.22, Fact 2.23 | proof: book *)
Theorem fagt_2_26_u1:
  fagt_2_26_u1 = ((A,B,C,D,f,g,f',g'), (GA,GB,GC,GD,gf,gg,gf',gg')) ==>
  is_pullback Sets (A,B,C,D) (f,g) (f',g') /\
  is_pullback Graphs (GA,GB,GC,GD) (gf,gg) (gf',gg')
Proof
  simp[fagt_2_26_u1_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  conj_tac
  >- (`e226_f IN Sets.hom e226_C e226_D /\ e226_g IN Sets.hom e226_B e226_D /\
       e226_f' IN Sets.hom e226_A e226_B /\ e226_g' IN Sets.hom e226_A e226_C /\
       (!a. a IN e226_A ==> e226_g (e226_f' a) = e226_f (e226_g' a))` by
        (simp[Sets_def, e226_A_def, e226_B_def, e226_C_def, e226_D_def,
              e226_f_def, e226_g_def, e226_f'_def, e226_g'_def] >> rw[] >> fs[]) >>
      drule_all (el 3 (CONJUNCTS fagt_2_23)) >> disch_then (fn th => PURE_REWRITE_TAC[th]) >>
      rpt (pop_assum kall_tac) >>
      rpt strip_tac >> fs[e226_B_def, e226_C_def] >> rw[] >>
      fs[e226_f_def, e226_g_def] >>
      simp[EXISTS_UNIQUE_THM, e226_A_def, e226_f'_def, e226_g'_def,
           RIGHT_AND_OVER_OR, LEFT_AND_OVER_OR, EXISTS_OR_THM] >>
      rw[] >> fs[])
  >> assume_tac fagt_2_26_u1_aux_inter >>
  `is_pullback Graphs (graph_inter e226_GB e226_GC, e226_GB, e226_GC, e226_GD)
     (graph_incl e226_GC e226_GD, graph_incl e226_GB e226_GD)
     (graph_incl (graph_inter e226_GB e226_GC) e226_GB,
      graph_incl (graph_inter e226_GB e226_GC) e226_GC)` by
    metis_tac[fagt_2_24_c1] >>
  rfs[graph_incl_def]
QED
