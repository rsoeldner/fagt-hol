Theory graph3_4d

Ancestors graph2_1 graph2_2 graph3_2 graph3_4 graph3_4b relation

(* Claim 3.49-c4 p69 l25 | deps: Def 3.45, Def 3.47 | proof: own *)
Theorem fagt_3_49_c4:
  !(G : (num,num) graph) (m : (num,num,num,num) gmor).
    wf_graph G /\ is_gmor g349_D1 G m ==>
    ((fagt_3_47_nac g349_D1 G m g349_Xto g349_xto /\
      fagt_3_47_nac g349_D1 G m g349_Xfrom g349_xfrom) <=>
     ~(?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
           ((G.s e = m.fV 1 /\ G.t e = w) \/
            (G.s e = w /\ G.t e = m.fV 1))))
Proof
  rpt strip_tac >>
  strip_assume_tac fagt_3_49_c3_aux_0 >>
  strip_assume_tac fagt_3_49_c3_aux_1 >>
  `fagt_3_47_nac g349_D1 G m g349_Xto g349_xto <=>
     ~fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto` by
    (rw[fagt_3_47_nac_def, fagt_3_48_u1_def] >> metis_tac[]) >>
  `fagt_3_47_nac g349_D1 G m g349_Xfrom g349_xfrom <=>
     ~fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom` by
    (rw[fagt_3_47_nac_def, fagt_3_48_u1_def] >> metis_tac[]) >>
  `(fagt_3_48_u1 g349_D1 G m g349_Xto g349_xto \/
    fagt_3_48_u1 g349_D1 G m g349_Xfrom g349_xfrom) <=>
     ?e w. e IN G.E /\ w IN G.V /\ w <> m.fV 1 /\
           ((G.s e = m.fV 1 /\ G.t e = w) \/
            (G.s e = w /\ G.t e = m.fV 1))` by
    (qspecl_then [`G`,`m`] mp_tac fagt_3_49_c3 >>
     impl_tac >- metis_tac[] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED
