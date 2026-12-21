Theory agraph10_6c4

Ancestors agraph10_5u2 agraph10_5 agraph9_8 agraph8_8 agraph8_6 agraph8_4 agraph8_1 pred_set

(* Claim 10.6-c4 p212 l20 | deps: Def 10.5, Constr 10.5-u2 | proof: own *)
Theorem fagt_10_6_c4:
  G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
  f IN (AGraphs SIG Sd).hom G H ==>
  bnd_star_vg G H f SUBSET (bnd_graph SIG Sd G H f).VG /\
  (bnd_graph SIG Sd G H f).VG SUBSET (FST G).VG /\
  (bnd_graph SIG Sd G H f).VD = (FST G).VD /\
  bnd_star_eg G H f SUBSET (bnd_graph SIG Sd G H f).EG /\
  (bnd_graph SIG Sd G H f).EG SUBSET (FST G).EG /\
  ip_ena G f SUBSET (bnd_graph SIG Sd G H f).ENA /\
  (bnd_graph SIG Sd G H f).ENA SUBSET (FST G).ENA /\
  ip_eea G f SUBSET (bnd_graph SIG Sd G H f).EEA /\
  (bnd_graph SIG Sd G H f).EEA SUBSET (FST G).EEA /\
  is_attr_graph SIG Sd (bnd_graph SIG Sd G H f) (SND G)
Proof
  strip_tac >>
  drule_all fagt_10_5_u2 >> strip_tac >>
  qpat_x_assum `bnd_member _ _ _ _ _ _` mp_tac >>
  simp[bnd_member_def] >> strip_tac >> simp[]
QED
