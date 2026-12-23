Theory case13_20

Ancestors case13_18 case13_17 case13_16 case13_14 case13_11 case13_8 case13_1 agraph8_6 agraph8_4 agraph8_1 pred_set

(* aux for 13.20: t_L = type_G o m is a concrete clan morphism *)
Theorem fagt_13_20_aux_tL:
  !SIG Sd TG Ig A L K G m tyG.
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd TG Ig A (FST L) (SND L)
      (egmor_comp (FST L) tyG (FST m))
Proof
  rpt strip_tac >>
  Cases_on `L` >> Cases_on `G` >> fs[] >>
  mp_tac (Q.SPECL [`SIG`,`Sd`,`TG`,`Ig`,`A`,`q`,`r`,`q'`,`r'`,`m`,`tyG`] fagt_13_11) >>
  simp[] >> strip_tac >> pop_assum mp_tac >> simp[] >>
  fs[fagt_13_8_concrete_def] >> metis_tac[]
QED

(* aux for 13.20: t_K = t_L o l is a concrete clan morphism *)
Theorem fagt_13_20_aux_tK:
  !SIG Sd TG Ig A L K G l m tyG.
    l IN (AGraphs SIG Sd).hom K L /\
    m IN (AGraphs SIG Sd).hom L G /\
    is_concrete_clan_morphism SIG Sd TG Ig A (FST G) (SND G) tyG ==>
    is_concrete_clan_morphism SIG Sd TG Ig A (FST K) (SND K)
      (egmor_comp (FST K) (egmor_comp (FST L) tyG (FST m)) (FST l))
Proof
  rpt strip_tac >>
  `is_concrete_clan_morphism SIG Sd TG Ig A (FST L) (SND L)
      (egmor_comp (FST L) tyG (FST m))` by metis_tac[fagt_13_20_aux_tL] >>
  metis_tac[fagt_13_20_aux_tL]
QED
