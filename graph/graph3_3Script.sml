Theory graph3_3

Ancestors graph2_1 graph2_2 graph3_1 graph3_2

(* Fact 3.3 p38 l33 | deps: Def 3.1, Def 3.2 | proof: book *)
Theorem fagt_3_3:
  (!L K R l r G m D k f H n g.
    dpo_step L K R l r G m D k f H n g ==>
    dpo_step R K L r l H n D k g G m f) /\
  (!TG L tL K tK R tR l r G tG m D tD k f H tH n g.
    tdpo_step TG L tL K tK R tR l r G tG m D tD k f H tH n g ==>
    tdpo_step TG R tR K tK L tL r l H tH n D tD k g G tG m f)
Proof
rpt conj_tac
>- (rpt strip_tac >> fs[fagt_3_2_def, fagt_2_16_def] >> metis_tac[fagt_3_1_aux_1])
>- (rpt strip_tac >> fs[tdpo_step_def, fagt_2_16_def] >> metis_tac[fagt_3_1_aux_1])
QED
