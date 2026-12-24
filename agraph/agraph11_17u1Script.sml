Theory agraph11_17u1

Ancestors agraph11_17 agraph11_5 algB_11_1 algB_7 pred_set

(* Constr 11.17-u1 p235 l40 | deps: Lem 11.17, Thm 11.3, Def 10.5, Fact 10.7, Def 11.1, Def 11.5, Def 6.1 | proof: book *)
Definition fagt_11_17_u1_def:
  (* (B, C, b, g, c) for f : A -> A' over a well-structured AGSIG = (GSIG, DSIG) *)
  agsig_ipo_constr GSIG DSIG A A' f =
    let Bc = f1117_Bc GSIG DSIG A A' f;
        Cc = f1117_Cc GSIG DSIG A A' f
    in (f1117_sub (agsig_union GSIG DSIG) A Bc,
        f1117_sub (agsig_union GSIG DSIG) A' Cc,
        f1117_incl Bc,
        (\s x. if x IN Bc s then f s x else ARB),
        f1117_incl Cc)
End
