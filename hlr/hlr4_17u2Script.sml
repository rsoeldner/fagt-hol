Theory hlr4_17u2

Ancestors catA_4 graph2_2 catA_1

(* aux for 4.17-u2: schema category S_3 = (0 <- 1 -> 2); arrow (a,b) goes a to b *)
Definition S3_def:
  S3 =
    <| obj := {0n; 1; 2} ;
       hom := \A B. if A IN {0;1;2} /\ B IN {0;1;2} /\
                       (A = B \/ (A = 1 /\ B <> 1))
                    then {(A,B)} else {} ;
       id := \A. (A,A) ;
       comp := \A B Cc g f. (A,Cc) |>
End

(* Def 4.17-u2 p90 l31 | deps: Def 2.1, Def 2.4, Def 2.6, Def 4.17-u1, Def A.36, Fact 4.18 | proof: book *)
Definition fagt_4_17_u2_def:
  TripleGraphs = functor_cat S3 Graphs
End
