Theory algB_11_2

Ancestors algB_11_1 algB_9 algB_1 pred_set

(* Def 11.2 p222 l42 | deps: Def 11.1, Def B.9 | proof: book *)
Definition fagt_11_2_def:
  agsig_union (GSIG : ('s, 'o) alg_sig) (DSIG : ('s, 'o) alg_sig) =
    <| sorts := GSIG.sorts UNION DSIG.sorts;
       ops := (\ws. GSIG.ops ws UNION DSIG.ops ws) |>
End

Definition fagt_11_2_cat_def:
  AGSIG_Alg GSIG DSIG = Alg (agsig_union GSIG DSIG)
End
