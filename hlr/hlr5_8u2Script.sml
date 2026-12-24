Theory hlr5_8u2

Ancestors hlr5_4 hlr5_2 hlr5_1 hlr4_21u1 hlr4_20 agraph11_11 hlr4_6 pred_set list

(* aux for 5.8-u2: places 0..n-1 are p_1..p_n, places n..n+m-1 are q_1..q_m; no transitions *)
Definition engg_net_def:
  engg_net (n : num) (m : num) =
    (<| places := {p | p < n + m} ; trans := {} ;
        pre := (\t. {}) ; post := (\t. {}) |> : (num, num) enet)
End

(* aux for 5.8-u2: the same places plus transition t = 0 with arcs p_i -> t and t -> q_j *)
Definition engg_netT_def:
  engg_netT (n : num) (m : num) =
    (<| places := {p | p < n + m} ; trans := {0} ;
        pre := (\t. if t = 0 then {p | p < n} else {}) ;
        post := (\t. if t = 0 then {p | n <= p /\ p < n + m} else {}) |> : (num, num) enet)
End

(* aux for 5.8-u2: a production L <- K -> R of tag_cat ElemNets whose two morphisms are inclusions *)
Definition engg_prod_def:
  engg_prod (L : (num, num) enet) K R =
    (L, K, R, (K, (enmor_id K, L)), (K, (enmor_id K, R)))
End

(* aux for 5.8-u2: addPlace, empty left side and interface, one place p on the right *)
Definition engg_addPlace_def:
  engg_addPlace = engg_prod (engg_net 0 0) (engg_net 0 0) (engg_net 1 0)
End

(* aux for 5.8-u2: addTrans(n,m) *)
Definition engg_addTrans_def:
  engg_addTrans n m = engg_prod (engg_net n m) (engg_net n m) (engg_netT n m)
End

(* aux for 5.8-u2: productions of ENGG, addPlace and addTrans(n,m) for all n, m *)
Definition engg_P_def:
  engg_P = engg_addPlace INSERT {engg_addTrans n m | T}
End

(* aux for 5.8-u2: the P/T net with places p_1..p_n, q_1..q_m and no transitions *)
Definition ptgg_net_def:
  ptgg_net (n : num) (m : num) =
    (<| places := {p | p < n + m} ; trans := {} ;
        pre := (\t p. 0) ; post := (\t p. 0) |> : (num, num) ptnet)
End

(* aux for 5.8-u2: plus transition t = 0, arc weights ws = [i_1..i_n] from p_i, os = [o_1..o_m] to q_j *)
Definition ptgg_netT_def:
  ptgg_netT (ws : num list) (os : num list) =
    (<| places := {p | p < LENGTH ws + LENGTH os} ; trans := {0} ;
        pre := (\t p. if t = 0 /\ p < LENGTH ws then EL p ws else 0) ;
        post := (\t p. if t = 0 /\ LENGTH ws <= p /\ p < LENGTH ws + LENGTH os
                       then EL (p - LENGTH ws) os else 0) |> : (num, num) ptnet)
End

(* aux for 5.8-u2: a production of tag_cat PTNets whose two morphisms are inclusions *)
Definition ptgg_prod_def:
  ptgg_prod (L : (num, num) ptnet) K R =
    (L, K, R, (K, (ptmor_id K, L)), (K, (ptmor_id K, R)))
End

(* aux for 5.8-u2: addPlace over P/T nets *)
Definition ptgg_addPlace_def:
  ptgg_addPlace = ptgg_prod (ptgg_net 0 0) (ptgg_net 0 0) (ptgg_net 1 0)
End

(* aux for 5.8-u2: addTrans(n,m)(i_1,...,i_n,o_1,...,o_m), n = LENGTH ws, m = LENGTH os *)
Definition ptgg_addTrans_def:
  ptgg_addTrans ws os =
    ptgg_prod (ptgg_net (LENGTH ws) (LENGTH os)) (ptgg_net (LENGTH ws) (LENGTH os))
      (ptgg_netT ws os)
End

(* aux for 5.8-u2: productions of PTGG; arc weights are positive *)
Definition ptgg_P_def:
  ptgg_P = ptgg_addPlace INSERT
    {ptgg_addTrans ws os | EVERY (\w. 0 < w) ws /\ EVERY (\w. 0 < w) os}
End

(* aux for 5.8-u2: transformations over P with matches restricted to M (Def 5.2, Def 5.4) *)
Inductive inj_match_trans:
  (!C M P G G'. G IN C.obj /\ G' IN C.obj /\ objs_iso C G G' ==>
     inj_match_trans C M P G G') /\
  (!C M P G H H' p D m k n f g.
     p IN P /\ is_direct_trans C M p (G,D,H) (m,k,n,f,g) /\ m IN M /\
     inj_match_trans C M P H H' ==> inj_match_trans C M P G H')
End

(* aux for 5.8-u2: the language of a grammar (C,M,P,S) with injective matches *)
Definition inj_match_lang_def:
  inj_match_lang (C,M,P,S) = {G | inj_match_trans C M P S G}
End

(* Constr 5.8-u2 p107 l22 | deps: Def 5.1, Def 5.4, Fact 4.20, Fact 4.21 | proof: book *)
Definition fagt_5_8_u2_def:
  fagt_5_8_u2 =
    ((tag_cat (ElemNets : ((num,num,num,num) enmor, (num,num) enet) cat),
      enets_M, engg_P, engg_net 0 0),
     (tag_cat (PTNets : ((num,num,num,num) ptmor, (num,num) ptnet) cat),
      ptnets_M, ptgg_P, ptgg_net 0 0))
End
