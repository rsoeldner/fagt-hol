Theory agraph9_22u1

Ancestors agraph9_21c3 agraph9_21u1 agraph9_20 hlr5_26u1

(* Constr 9.22-u1 p196 l22 | deps: Constr 9.21-u1, Def 9.20, Def A.15, Def A.26, Lem 11.15, Fact B.16, Def 8.7, Assum 9.19-u1 | proof: book *)
Definition fagt_9_22_u1_def:
  fagt_9_22_u1 SIG Sd zc TG A1 A2 Cc f1 f2 K e1 e2 m <=>
    fagt_9_21_u1 SIG Sd zc TG (agE0 SIG Sd zc TG) (agM0 SIG Sd zc TG) A1 A2 Cc f1 f2 K e1 e2 m
End
