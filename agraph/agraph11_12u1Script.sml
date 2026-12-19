Theory agraph11_12u1

Ancestors graph2_2 agraph8_1 agraph8_4 agraph8_6 catA_4 algB_9 algB_8 algB_1 algB_7 pred_set

(* Constr 11.12-u1 p231 l7 | deps: Def A.41, Def 8.1, Def 8.3, Def B.9, Def 8.4 | proof: book *)
Definition fagt_11_12_u1_V1_def:
  V1_functor =
    <| fobj := (\G. G.VD);
       fmor := (\G1 G2 f. f.fVD) |>
End

Definition fagt_11_12_u1_V2_def:
  V2_functor Sd =
    <| fobj := (\(D : ('a,'o,'s) algB_7$alg). {(s,x) | s IN Sd /\ x IN D.carrier s});
       fmor := (\(D1 : ('a,'o,'s) algB_7$alg) (D2 : ('a,'o,'s) algB_7$alg) (h : 's -> 'a -> 'a).
         \p. if FST p IN Sd /\ SND p IN D1.carrier (FST p)
             then (FST p, h (FST p) (SND p)) else ARB) |>
End

(* aux for 11.12-u1 *)
Definition fagt_11_12_u1_comma_def:
  V_comma SIG Sd =
    fagt_A_41 EGraphs (Alg SIG) Sets V1_functor (V2_functor Sd) {1}
End

Definition fagt_11_12_u1_obj_def:
  ComCat_Id_obj SIG Sd X <=>
    X IN (V_comma SIG Sd).obj /\
    (FST X).VD = {(s,x) | s IN Sd /\ x IN (FST (SND X)).carrier s} /\
    (SND (SND X)) 1 = (\x. if x IN (FST X).VD then x else ARB)
End

(* Constr 11.12-u1 p231 l17 | deps: Def A.41, Def 8.1, Def 8.3, Def B.9, Def 8.4 | proof: book *)
Definition fagt_11_12_u1_def:
  ComCat_Id SIG Sd =
    (V_comma SIG Sd) with obj := {X | ComCat_Id_obj SIG Sd X}
End
