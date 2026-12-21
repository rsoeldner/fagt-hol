Theory agraph10_6c2

Ancestors agraph10_6c4 agraph10_6c5 agraph10_6c6 agraph10_5u2 agraph10_5 agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* Claim 10.6-c2 p212 l20 | deps: Def 10.5, Constr 10.5-u2, Claim 10.6-c4, Claim 10.6-c5, Claim 10.6-c6 | proof: book *)
Theorem fagt_10_6_c2:
  G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
  f IN (AGraphs SIG Sd).hom G H ==>
  let B = bnd_graph SIG Sd G H f in
    (* bounds; D^B = D^G: B is an attributed graph over the algebra of G *)
    bnd_star_vg G H f SUBSET B.VG /\ B.VG SUBSET (FST G).VG /\
    B.VD = (FST G).VD /\
    bnd_star_eg G H f SUBSET B.EG /\ B.EG SUBSET (FST G).EG /\
    ip_ena G f SUBSET B.ENA /\ B.ENA SUBSET (FST G).ENA /\
    ip_eea G f SUBSET B.EEA /\ B.EEA SUBSET (FST G).EEA /\
    is_attr_graph SIG Sd B (SND G) /\
    (* closure formulas *)
    B.VG = bnd_star_vg G H f UNION IMAGE (FST G).sourceG B.EG UNION
           IMAGE (FST G).targetG B.EG UNION
           IMAGE (FST G).sourceNA (ip_ena G f) /\
    B.EG = bnd_star_eg G H f UNION IMAGE (FST G).sourceEA (ip_eea G f) /\
    B.ENA = ip_ena G f /\
    B.EEA = ip_eea G f /\
    (bnd_star_vg G H f PSUBSET B.VG <=>
       ~(IMAGE (FST G).sourceG B.EG SUBSET bnd_star_vg G H f) \/
       ~(IMAGE (FST G).targetG B.EG SUBSET bnd_star_vg G H f) \/
       ~(IMAGE (FST G).sourceNA (ip_ena G f) SUBSET bnd_star_vg G H f)) /\
    (bnd_star_eg G H f PSUBSET B.EG <=>
       ~(IMAGE (FST G).sourceEA (ip_eea G f) SUBSET bnd_star_eg G H f)) /\
    (* attribute targets *)
    IMAGE (FST G).targetNA (ip_ena G f) SUBSET B.VD /\
    IMAGE (FST G).targetEA (ip_eea G f) SUBSET B.VD
Proof
  strip_tac >>
  drule_all fagt_10_6_c4 >> strip_tac >>
  drule_all fagt_10_6_c5 >> simp_tac bool_ss [LET_THM] >> BETA_TAC >> strip_tac >>
  drule_all fagt_10_6_c6 >> strip_tac >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED
