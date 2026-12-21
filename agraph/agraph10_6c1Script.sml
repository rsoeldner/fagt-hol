Theory agraph10_6c1

Ancestors agraph10_5u2 agraph9_8 agraph8_6 agraph8_4 agraph8_1 algB_8 algB_7 algB_1 pred_set

(* V_G*, E_G*, ... : the graph B* of dangling and identification points of f : G -> H *)
Definition bnd_star_graph_def:
  bnd_star_graph G H f =
    <| VG := bnd_star_vg G H f; EG := bnd_star_eg G H f; VD := (FST G).VD;
       ENA := ip_ena G f; EEA := ip_eea G f;
       sourceG := (FST G).sourceG; targetG := (FST G).targetG;
       sourceNA := (FST G).sourceNA; targetNA := (FST G).targetNA;
       sourceEA := (FST G).sourceEA; targetEA := (FST G).targetEA |>
End

(* aux for 10.6-c1: G itself belongs to the family being intersected *)
Theorem fagt_10_6_c1_aux_self:
  is_attr_graph SIG Sd (FST G) (SND G) ==> bnd_member SIG Sd G H f (FST G)
Proof
  simp[bnd_member_def, SUBSET_DEF, bnd_star_vg_def, bnd_star_eg_def,
       dp_vg_def, ip_vg_def, dp_eg_def, ip_eg_def, ip_ena_def, ip_eea_def] >>
  rpt strip_tac >> gvs[]
QED

(* Claim 10.6-c1 p212 l13 | deps: Def 10.5, Def 8.1, Def 9.8, Constr 10.5-u2 | proof: own *)
Theorem fagt_10_6_c1:
  (?(SIG : (num, num) alg_sig) Sd
    (G : (num, num, num, num, num) egraph # (num, num, num) alg)
    (H : (num, num, num, num, num) egraph # (num, num, num) alg) f.
     f IN (AGraphs SIG Sd).hom G H /\
     ~is_attr_graph SIG Sd (bnd_star_graph G H f) (SND G)) /\
  (!SIG Sd G H f.
     f IN (AGraphs SIG Sd).hom G H ==>
     let F = {B' | bnd_member SIG Sd G H f B'};
         B = bnd_graph SIG Sd G H f
     in
       F <> EMPTY /\
       B.VG = BIGINTER (IMAGE (\B'. B'.VG) F) /\
       B.EG = BIGINTER (IMAGE (\B'. B'.EG) F) /\
       B.ENA = BIGINTER (IMAGE (\B'. B'.ENA) F) /\
       B.EEA = BIGINTER (IMAGE (\B'. B'.EEA) F) /\
       B.VD = (FST G).VD)
Proof
  conj_tac
  >- (
    qexistsl_tac
      [`<| sorts := EMPTY; ops := \p. EMPTY |>`, `EMPTY`,
       `(<| VG := {0}; EG := {0; 1}; VD := EMPTY; ENA := EMPTY; EEA := EMPTY;
            sourceG := (\e. 0); targetG := (\e. 0);
            sourceNA := (\e. 0); targetNA := (\e. 0);
            sourceEA := (\e. 0); targetEA := (\e. 0) |>,
         <| carrier := (\s. EMPTY); opfn := (\op args. ARB) |>)`,
       `(<| VG := {0}; EG := {0}; VD := EMPTY; ENA := EMPTY; EEA := EMPTY;
            sourceG := (\e. 0); targetG := (\e. 0);
            sourceNA := (\e. 0); targetNA := (\e. 0);
            sourceEA := (\e. 0); targetEA := (\e. 0) |>,
         <| carrier := (\s. EMPTY); opfn := (\op args. ARB) |>)`,
       `(<| fVG := (\v. if v = 0 then 0 else ARB); fVD := (\x. ARB);
            fEG := (\e. if e = 0 \/ e = 1 then 0 else ARB);
            fENA := (\e. ARB); fEEA := (\e. ARB) |>,
         (\s x. ARB))`] >>
    conj_tac
    >- (simp[fagt_8_6_def, fagt_8_4_mor_def, fagt_8_4_def, fagt_8_1_def,
             fagt_8_1_egmor_def, fagt_B_8_def, fagt_B_7_def] >>
        rw[]) >>
    qmatch_goalsub_abbrev_tac `bnd_star_graph GG HH ff` >>
    `0 IN (bnd_star_graph GG HH ff).EG /\
     (bnd_star_graph GG HH ff).sourceG 0 NOTIN (bnd_star_graph GG HH ff).VG`
      suffices_by (rpt strip_tac >> fs[fagt_8_4_def] >> fs[fagt_8_1_def] >>
                   metis_tac[]) >>
    conj_tac
    >- (simp[bnd_star_graph_def, bnd_star_eg_def, ip_eg_def] >> disj2_tac >>
        simp[Abbr `GG`, Abbr `ff`] >> qexists_tac `1` >> simp[]) >>
    simp[bnd_star_graph_def, bnd_star_vg_def, dp_vg_def, ip_vg_def,
         Abbr `GG`, Abbr `HH`, Abbr `ff`]) >>
  rpt strip_tac >> simp[] >>
  `bnd_member SIG Sd G H f (FST G)` by
    (irule fagt_10_6_c1_aux_self >> fs[fagt_8_6_def, fagt_8_4_mor_def]) >>
  `!B'. bnd_member SIG Sd G H f B' ==>
        B'.VG SUBSET (FST G).VG /\ B'.EG SUBSET (FST G).EG /\
        B'.ENA SUBSET (FST G).ENA /\ B'.EEA SUBSET (FST G).EEA` by
    simp[bnd_member_def] >>
  conj_tac >- (simp[EXTENSION] >> metis_tac[]) >>
  simp[bnd_graph_def, EXTENSION, IN_BIGINTER, PULL_EXISTS] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
