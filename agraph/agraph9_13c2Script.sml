Theory agraph9_13c2

Ancestors agraph9_12 agraph9_2 agraph9_1 agraph10_7 case13_13 agraph4_11c10b agraph4_11c8 agraph8_12 agraph8_11c4 agraph8_11c1 agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 agraph8_1 graph2_3 graph2_2 catA_1b catA_1 algB_8 algB_7 pred_set

(* aux for 9.13-c2: in a pushout of sets along an injection, the image of the opposite map *)
Theorem fagt_9_13_c2_aux_1:
  !A B C (f : 'a -> 'a) g D f' g'.
    spo A B C f g D f' g' /\ f IN Sets.hom A B /\ g IN Sets.hom A C /\
    (!a1 a2. a1 IN A /\ a2 IN A /\ f a1 = f a2 ==> a1 = a2) ==>
    IMAGE f' C = {z | z IN D /\ (z NOTIN IMAGE g' B \/ z IN IMAGE g' (IMAGE f A))}
Proof
  rpt gen_tac >> strip_tac >>
  `!b c. b IN B /\ c IN C /\ g' b = f' c ==> ?a. a IN A /\ f a = b /\ g a = c` by
    (rpt strip_tac >>
     drule_all spo_props_3 >> simp[EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `!a. a IN A ==> f a IN B /\ g a IN C` by fs[Sets_def] >>
  `!a. a IN A ==> f' (g a) = g' (f a)` by
    (rpt strip_tac >> irule spo_comm >> metis_tac[]) >>
  qpat_x_assum `spo _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [spo_def]) >>
  qpat_x_assum `!u v. _` kall_tac >>
  simp[EXTENSION] >> gen_tac >> eq_tac >> rpt strip_tac >> metis_tac[]
QED

(* aux for 9.13-c2: containment in such an image, as a condition on the overlap *)
Theorem fagt_9_13_c2_aux_2:
  !(X : 'a set) G F0 M N.
    X SUBSET G /\ F0 = {z | z IN G /\ (z NOTIN M \/ z IN N)} ==>
    (X SUBSET F0 <=> X INTER M SUBSET N)
Proof
  rw[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 9.13-c2: a preimage of m x under f, on L *)
Definition fac_fn_def:
  fac_fn (L : 'a set) (D : 'b set) (f : 'b -> 'c) (m : 'a -> 'c) =
    (\x. if x IN L then (@d. d IN D /\ f d = m x) else ARB)
End

(* aux for 9.13-c2 *)
Theorem fagt_9_13_c2_aux_3:
  !(L : 'a set) (D : 'b set) (f : 'b -> 'c) m.
    IMAGE m L SUBSET IMAGE f D ==>
    !x. x IN L ==> fac_fn L D f m x IN D /\ f (fac_fn L D f m x) = m x
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  simp[fac_fn_def] >> SELECT_ELIM_TAC >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* aux for 9.13-c2 *)
Theorem fagt_9_13_c2_aux_4:
  !(L : 'a set) (D : 'b set) (f : 'b -> 'c) m x. x NOTIN L ==> fac_fn L D f m x = ARB
Proof
  simp[fac_fn_def]
QED

(* aux for 9.13-c2: the E-graph part of the factorisation of m through f *)
Definition fac_eg_def:
  fac_eg L D f m =
    <| fVG := fac_fn L.VG D.VG f.fVG m.fVG;
       fVD := fac_fn L.VD D.VD f.fVD m.fVD;
       fEG := fac_fn L.EG D.EG f.fEG m.fEG;
       fENA := fac_fn L.ENA D.ENA f.fENA m.fENA;
       fEEA := fac_fn L.EEA D.EEA f.fEEA m.fEEA |>
End

(* aux for 9.13-c2: m factors through an injective f when its images lie in those of f *)
Theorem fagt_9_13_c2_aux_5:
  !L D G f m.
    wf_egraph L /\ wf_egraph D /\ is_egmor D G f /\ is_egmor L G m /\
    INJ f.fVG D.VG G.VG /\ INJ f.fVD D.VD G.VD /\ INJ f.fEG D.EG G.EG /\
    INJ f.fENA D.ENA G.ENA /\ INJ f.fEEA D.EEA G.EEA /\
    IMAGE m.fVG L.VG SUBSET IMAGE f.fVG D.VG /\
    IMAGE m.fVD L.VD SUBSET IMAGE f.fVD D.VD /\
    IMAGE m.fEG L.EG SUBSET IMAGE f.fEG D.EG /\
    IMAGE m.fENA L.ENA SUBSET IMAGE f.fENA D.ENA /\
    IMAGE m.fEEA L.EEA SUBSET IMAGE f.fEEA D.EEA ==>
    is_egmor L D (fac_eg L D f m) /\
    (!x. x IN L.VG ==> f.fVG ((fac_eg L D f m).fVG x) = m.fVG x) /\
    (!x. x IN L.VD ==> (fac_eg L D f m).fVD x IN D.VD /\
                       f.fVD ((fac_eg L D f m).fVD x) = m.fVD x) /\
    (!x. x IN L.EG ==> f.fEG ((fac_eg L D f m).fEG x) = m.fEG x) /\
    (!x. x IN L.ENA ==> f.fENA ((fac_eg L D f m).fENA x) = m.fENA x) /\
    (!x. x IN L.EEA ==> f.fEEA ((fac_eg L D f m).fEEA x) = m.fEEA x)
Proof
  rpt gen_tac >> strip_tac >>
  rpt (qpat_x_assum `IMAGE _ _ SUBSET _`
         (assume_tac o MATCH_MP fagt_9_13_c2_aux_3)) >>
  rpt (qpat_x_assum `INJ _ _ _` (strip_assume_tac o REWRITE_RULE [INJ_DEF])) >>
  rpt (qpat_x_assum `is_egmor _ _ _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_egmor_def])) >>
  rpt (qpat_x_assum `wf_egraph _` (strip_assume_tac o REWRITE_RULE [fagt_8_1_def])) >>
  simp[fagt_8_1_egmor_def, fac_eg_def, fagt_9_13_c2_aux_4] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED
