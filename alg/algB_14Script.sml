Theory algB_14

Ancestors algB_7 algB_1 pred_set list

(* Def B.14 p358 l3 | deps: Def B.13, Def B.1, Def B.7 | proof: book *)
Definition fagt_B_14_def:
  (ext_asg A asg (TVar s v) = asg s v) /\
  (ext_asg A asg (TConst s op) = A.opfn op []) /\
  (ext_asg A asg (TOp s op args) =
     A.opfn op (MAP (ext_asg A asg) args))
End

Definition fagt_B_14_eval_def:
  eval_term A t = ext_asg A (\s v. ARB) t
End
