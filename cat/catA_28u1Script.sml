Theory catA_28u1

Ancestors catA_28u3 catA_28u2 algB_16 algB_15 algB_14 algB_8 algB_7 algB_1 pred_set list

(* aux for A.28-u1: an algebra over Sigma(A+B) seen through the inclusion INL of OP *)
Definition inl_alg_def:
  inl_alg (Q : ('c, 'o + 'p, 's) alg) =
    <| carrier := Q.carrier ; opfn := (\op args. Q.opfn (INL op) args) |>
End

(* aux for A.28-u1: X over Sigma(A+B), with x^A read as f(x) and x^B as g(x) *)
Definition ext_cop_def:
  ext_cop (X : ('x,'o,'s) alg) (f : 's -> 'a -> 'x) (g : 's -> 'b -> 'x) =
    <| carrier := X.carrier ;
       opfn := \(op : 'o + ('s # 'a + 's # 'b)) args.
         case op of
           INL op0 => X.opfn op0 args
         | INR (INL p) => if args = [] then f (FST p) (SND p) else ARB
         | INR (INR p) => if args = [] then g (FST p) (SND p) else ARB |>
End

(* A+B = T_SPEC restricted to Sigma, with SPEC = (Sigma(A+B), E) of A.28-u2 *)
(* Constr A.28-u1 p341 l43 | deps: Def A.26, Def B.1, Def B.7, Def B.8, Def B.9, Def B.13, Def B.14, Def B.15, Constr A.28-u2, Constr A.28-u3 | proof: book *)
Definition fagt_A_28_u1_def:
  fagt_A_28_u1 SIG A B =
    let SPEC = fagt_A_28_u2 SIG A B in
    (reduct SIG (inl_alg (fagt_A_28_u3 (FST SPEC) (SND SPEC))),
     (\s x. if x IN A.carrier s
            then tclass (FST SPEC) (SND SPEC) s (TConst s (INR (INL (s,x))))
            else ARB),
     (\s x. if x IN B.carrier s
            then tclass (FST SPEC) (SND SPEC) s (TConst s (INR (INR (s,x))))
            else ARB))
End

(* [f,g]([t]) evaluates a representing term t, interpreting x^A by f(x) and x^B by g(x) *)
(* Constr A.28-u1 p342 l5 | deps: Def B.8, Def B.14, Constr A.28-u2, Constr A.28-u3 | proof: book *)
Definition fagt_A_28_u1_copair_def:
  fagt_A_28_u1_copair SIG A B X f g =
    (\s c. if c IN (FST (fagt_A_28_u1 SIG A B)).carrier s
           then eval_term (ext_cop X f g) (CHOICE c)
           else ARB)
End

(* aux for A.28-u1: the new constants evaluate to f(x) and g(x), the case split of [f,g] *)
Theorem fagt_A_28_u1_aux_const:
  !X f g s x y.
    eval_term (ext_cop X f g) (TConst s (INR (INL (s,x)))) = f s x /\
    eval_term (ext_cop X f g) (TConst s (INR (INR (s,y)))) = g s y
Proof
  simp[fagt_B_14_eval_def, fagt_B_14_def, ext_cop_def]
QED

(* aux for A.28-u1: an operation of Sigma is evaluated by X *)
Theorem fagt_A_28_u1_aux_op:
  !X f g s op ts.
    eval_term (ext_cop X f g) (TOp s (INL op) ts) =
      X.opfn op (MAP (eval_term (ext_cop X f g)) ts)
Proof
  simp[fagt_B_14_eval_def, fagt_B_14_def, ext_cop_def] >> rpt gen_tac >>
  AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, fagt_B_14_eval_def]
QED
