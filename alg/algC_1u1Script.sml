Theory algC_1u1

Ancestors pred_set

(* Def C.1-u1 p361 l9 | deps: - | proof: book *)
Definition fagt_C_1_u1_def:
  terminating (R : 'a -> 'a -> bool) <=>
    ~?m. !i. R (m i) (m (SUC i))
End
