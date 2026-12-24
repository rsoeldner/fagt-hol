Theory case13_1

Ancestors case13_1u1 agraph8_7 agraph8_4 agraph8_1 algB_11 graph2_1 relation pred_set

(* Def 13.1 p260 l55 | deps: Def 8.7, Def 8.1, Def 8.4, Def 13.1-u1, Def B.11, Def 2.1 | proof: book *)
Definition fagt_13_1_def:
  is_atgi SIG Sd zc TG (I : ('vg, 'ei) graph) A <=>
    is_attr_type_graph SIG Sd zc TG /\ wf_graph I /\ I.V = TG.VG /\ A SUBSET I.V
End

(* Def 13.1 p261 l3 | deps: Def 13.1 | proof: book *)
Definition fagt_13_1_clan_def:
  clan (I : ('vg, 'ei) graph) n =
    {n' | n' IN I.V /\ n IN I.V /\
          RTC (\a b. ?e. e IN I.E /\ I.s e = a /\ I.t e = b) n' n}
End
