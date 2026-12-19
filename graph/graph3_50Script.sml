Theory graph3_50

Ancestors graph2_1 graph2_2 graph3_2 graph3_4

(* Def 3.50 p69 l47 | deps: Def 3.1, Def 3.2, Fact 3.3, Def 3.45, Def 2.6 | proof: book *)
Definition fagt_3_50_def:
  app_cond_sat AL AR
    L K R l r G m D k f H n g <=>
    dpo_step L K R l r G m D k f H n g /\
    acon_sat L G m AL /\ acon_sat R H n AR
End

(* Def 3.50 p69 l47 | deps: Def 3.1, Def 3.2, Fact 3.3, Def 3.45, Def 2.6 | proof: book *)
Definition fagt_3_50_typed_def:
  tapp_cond_sat TG AL AR
    L tL K tK R tR l r G tG m D tD k f H tH n g <=>
    tdpo_step TG L tL K tK R tR l r G tG m D tD k f H tH n g /\
    tacon_sat TG L tL G tG m AL /\ tacon_sat TG R tR H tH n AR
End
