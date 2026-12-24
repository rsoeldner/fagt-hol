Theory hlr5_8u1

Ancestors hlr4_6 hlr5_4 pred_set list

(* aux for 5.8-u1: type hypergraph, one node; edge types 0 = C (arity 2),
   1 = S_pub, 2 = S_prv, 3 = P_int, 4 = P_ext (arity 1); an edge's list is
   its attachment (source) list, target list empty *)
Definition hgg_TG_def:
  hgg_TG = (<| V := {0n} ; E := {0n; 1n; 2n; 3n; 4n} ;
               s := (\e. if e = 0n then [0n; 0n] else [0n]) ;
               t := (\e. []) |> : (num, num) hgraph)
End

(* aux for 5.8-u1: a hypergraph from node count and attachment lists *)
Definition hgg_mk_def:
  hgg_mk n (atts : num list list) =
    (<| V := {v | v < n} ; E := {e | e < LENGTH atts} ;
        s := (\e. if e < LENGTH atts then EL e atts else []) ;
        t := (\e. []) |> : (num, num) hgraph)
End

(* aux for 5.8-u1: typing morphism to hgg_TG from the list of edge types *)
Definition hgg_ty_def:
  hgg_ty n (tys : num list) =
    (<| fV := (\v. if v < n then 0n else ARB) ;
        fE := (\e. if e < LENGTH tys then EL e tys else ARB) |>
     : (num, num, num, num) hmor)
End

(* aux for 5.8-u1: a morphism from node and edge maps, given as lists *)
Definition hgg_mor_def:
  hgg_mor (vs : num list) (es : num list) =
    (<| fV := (\v. if v < LENGTH vs then EL v vs else ARB) ;
        fE := (\e. if e < LENGTH es then EL e es else ARB) |>
     : (num, num, num, num) hmor)
End

(* aux for 5.8-u1: start graph; nodes a = 0, b = 1; edges S_prv(a), P_int(a),
   C(a,b), S_pub(b), P_ext(b) *)
Definition hgg_S_def:
  hgg_S = hgg_mk 2 [[0]; [0]; [0; 1]; [1]; [1]]
End

Definition hgg_tS_def:
  hgg_tS = hgg_ty 2 [2; 3; 0; 1; 4]
End

(* aux for 5.8-u1: production useCon; P_int moves along C from node 1 to 2 *)
Definition hgg_useCon_def:
  hgg_useCon =
    (hgg_mk 2 [[0]; [0; 1]], hgg_ty 2 [3; 0],
     hgg_mk 2 [[0; 1]], hgg_ty 2 [0],
     hgg_mk 2 [[1]; [0; 1]], hgg_ty 2 [3; 0],
     hgg_mor [0; 1] [1], hgg_mor [0; 1] [1])
End

(* aux for 5.8-u1: production createCon; S_pub at node 1 gets a C to a new
   node carrying S_pub *)
Definition hgg_createCon_def:
  hgg_createCon =
    (hgg_mk 1 [[0]], hgg_ty 1 [1],
     hgg_mk 1 [], hgg_ty 1 [],
     hgg_mk 2 [[0; 1]; [1]], hgg_ty 2 [0; 1],
     hgg_mor [0] [], hgg_mor [0] [])
End

(* Constr 5.8-u1 p106 l25 | deps: Def 5.1, Def 5.4, Fact 4.17, Thm 4.15 | proof: own *)
Definition fagt_5_8_u1_def:
  fagt_5_8_u1 =
    (hgg_TG, {hgg_useCon; hgg_createCon}, hgg_S, hgg_tS)
End
