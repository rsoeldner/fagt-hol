Theory algB_1

Ancestors pred_set list

Datatype:
  alg_sig = <| sorts : 's set ;
               ops   : ('s list # 's) -> 'o set |>
End

(* Def B.1 p353 l21 | deps: - | proof: book *)
Definition fagt_B_1_def:
  wf_sig (SIG : ('s, 'o) alg_sig) <=>
    (!w s. ~(set w SUBSET SIG.sorts /\ s IN SIG.sorts) ==> SIG.ops (w, s) = EMPTY) /\
    (!w s w' s'. (w, s) <> (w', s') ==>
       DISJOINT (SIG.ops (w, s)) (SIG.ops (w', s')))
End

Definition fagt_B_1_ops_def:
  sig_ops (SIG : ('s, 'o) alg_sig) =
    BIGUNION (IMAGE SIG.ops UNIV)
End

(* Def B.2-u1 p353 l25 | deps: Def B.1 | proof: book *)
Definition fagt_B_2_u1_def:
  is_const_sym SIG op <=> (?s. op IN SIG.ops ([], s))
End

(* Def B.4 p354 l34 | deps: Def B.1, Def B.2-u1 | proof: book *)
Definition fagt_B_4_def:
  is_sig_morph SIG1 SIG2 hS hOP <=>
    (!s. s IN SIG1.sorts ==> hS s IN SIG2.sorts) /\
    (!s. s NOTIN SIG1.sorts ==> hS s = ARB) /\
    (!w s op. op IN SIG1.ops (w, s) ==>
       hOP op IN SIG2.ops (MAP hS w, hS s)) /\
    (!op. op NOTIN sig_ops SIG1 ==> hOP op = ARB)
End

Datatype:
  nat_sort = NAT_sort_nat
End

Datatype:
  nat_opn = NAT_zero | NAT_succ | NAT_add | NAT_mult
End

(* Def B.3-u1 p353 l35 | deps: Def B.1, Def B.2-u1 | proof: book *)
Definition fagt_B_3_u1_def:
  fagt_B_3_u1 =
    <| sorts := {NAT_sort_nat};
       ops := \(w,s).
         if s = NAT_sort_nat then
           if w = [] then {NAT_zero}
           else if w = [NAT_sort_nat] then {NAT_succ}
           else if w = [NAT_sort_nat; NAT_sort_nat] then {NAT_add; NAT_mult}
           else EMPTY
         else EMPTY |>
End

Datatype:
  sigma_alg = <| alg_carrier : 's -> 'a set ;
                 alg_opfun   : 'o -> ('a list -> 'a) |>
End

(* Def B.7 p355 l9 | deps: Def B.1, Def B.2-u1 | proof: book *)
Definition fagt_B_7_def:
  is_sigma_alg SIG A <=>
    (!s. s NOTIN SIG.sorts ==> A.alg_carrier s = EMPTY) /\
    (!w s op args.
       op IN SIG.ops (w, s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN A.alg_carrier (EL i w)) ==>
       A.alg_opfun op args IN A.alg_carrier s)
End
