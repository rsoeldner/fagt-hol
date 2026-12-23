Theory agraph11_5

Ancestors agraph9_19u1 agraph8_10 algB_11_2 algB_11_1 algB_9 algB_8 algB_7 algB_1 pred_set

(* Def 11.5 p225 l43 | deps: Def 11.1, Def 11.2, Def 8.10 | proof: book *)
Definition fagt_11_5_def:
  agsig_M GSIG DSIG =
    {h | ?A f B. h = (A,(f,B)) /\
         f IN (AGSIG_Alg GSIG DSIG).hom A B /\
         (!s. s IN GSIG.sorts ==> INJ (f s) (A.carrier s) (B.carrier s)) /\
         (!s. s IN DSIG.sorts ==> BIJ (f s) (A.carrier s) (B.carrier s))}
End

(* Def 11.5 p225 l50 | deps: Def 11.5, Def 8.10 | proof: book *)
Definition fagt_11_5_ag_def:
  agraphs_atg_M SIG Sd zc TG = ag919_M SIG Sd zc TG
End
