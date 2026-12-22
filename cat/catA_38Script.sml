Theory catA_38

Ancestors graph2_2b graph2_2 catA_1 pred_set list

(* aux for A.38: the free monoid A^* as the lists over A *)
Definition star_set_def:
  star_set (A : 'a set) = {l | EVERY (\x. x IN A) l}
End

(* aux for A.38: f^* on A^*, extensional *)
Definition star_map_def:
  star_map (A : 'a set) (f : 'a -> 'a) =
    \l. if l IN star_set A then MAP f l else ARB
End

(* aux for A.38 *)
Theorem fagt_A_38_aux_1:
  !A B (f : 'a -> 'a). f IN Sets.hom A B ==>
    star_map A f IN Sets.hom (star_set A) (star_set B)
Proof
  rw[Sets_def, star_map_def, star_set_def, EVERY_MAP] >>
  fs[EVERY_MEM, EXISTS_MEM] >> metis_tac[]
QED

(* aux for A.38: f^* on a word of A^* *)
Theorem fagt_A_38_aux_map:
  !A (f : 'a -> 'a) B l. f IN Sets.hom A B /\ l IN star_set A ==>
    star_map A f l = MAP f l /\ MAP f l IN star_set B
Proof
  rw[star_map_def] >> fs[star_set_def, Sets_def, EVERY_MAP, EVERY_MEM, MEM_MAP] >>
  metis_tac[]
QED

(* aux for A.38: existence of the lifted list *)
Theorem fagt_A_38_aux_2:
  !b c (A : 'a set) B C f g f' g'.
    (!x y. x IN B /\ y IN C /\ g x = f y ==>
           ?a. a IN A /\ f' a = x /\ g' a = y) /\
    EVERY (\x. x IN B) b /\ EVERY (\x. x IN C) c /\ MAP g b = MAP f c ==>
    ?l. EVERY (\x. x IN A) l /\ MAP f' l = b /\ MAP g' l = c
Proof
  Induct >> rpt gen_tac >> Cases_on `c` >> simp[] >>
  strip_tac >>
  first_x_assum (qspecl_then [`t`,`A`,`B`,`C`,`f`,`g`,`f'`,`g'`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `?a. a IN A /\ f' a = h /\ g' a = h'` by metis_tac[] >>
  qexists_tac `a::l` >> simp[]
QED

(* aux for A.38: uniqueness of the lifted list *)
Theorem fagt_A_38_aux_3:
  !l1 l2 (A : 'a set) f' g'.
    (!a1 a2. a1 IN A /\ a2 IN A /\ f' a1 = f' a2 /\ g' a1 = g' a2 ==> a1 = a2) /\
    EVERY (\x. x IN A) l1 /\ EVERY (\x. x IN A) l2 /\
    MAP f' l1 = MAP f' l2 /\ MAP g' l1 = MAP g' l2 ==> l1 = l2
Proof
  Induct >> rpt gen_tac >> Cases_on `l2` >> simp[] >>
  strip_tac >> first_x_assum irule >> metis_tac[]
QED

(* Lem A.38 p346 l16 | deps: Def A.22, Fact A.23, Def A.33 | proof: book *)
Theorem fagt_A_38:
  !(A : 'a set) B C D f g f' g'.
    is_pullback Sets (A,B,C,D) (f,g) (f',g') ==>
    is_pullback Sets (star_set A, star_set B, star_set C, star_set D)
      (star_map C f, star_map B g) (star_map A f', star_map A g')
Proof
  rpt strip_tac >>
  `f IN Sets.hom C D /\ g IN Sets.hom B D /\
   f' IN Sets.hom A B /\ g' IN Sets.hom A C` by fs[fagt_2_22_def] >>
  (* 1 *)
  `!a. a IN A ==> g (f' a) = f (g' a)` by
    (fs[fagt_2_22_def, Sets_def, FUN_EQ_THM] >> metis_tac[]) >>
  `!b c. b IN B /\ c IN C /\ g b = f c ==>
         ?!a. a IN A /\ f' a = b /\ g' a = c` by
    (mp_tac pb_sets_sq >> simp[]) >>
  (* 2 *)
  irule (DISCH_ALL (iffRL (UNDISCH_ALL pb_sets_sq))) >>
  simp[fagt_A_38_aux_1] >> rpt conj_tac
  (* 3-7 *)
  >- (rpt strip_tac >>
      `star_map B g b = MAP g b /\ star_map C f c = MAP f c` by
        metis_tac[fagt_A_38_aux_map] >>
      `!l. l IN star_set A ==> star_map A f' l = MAP f' l /\
                               star_map A g' l = MAP g' l` by
        metis_tac[fagt_A_38_aux_map] >>
      fs[] >> rw[EXISTS_UNIQUE_THM]
      >- (`?l. EVERY (\x. x IN A) l /\ MAP f' l = b /\ MAP g' l = c` by
            (qspecl_then [`b`,`c`,`A`,`B`,`C`,`f`,`g`,`f'`,`g'`] mp_tac
               fagt_A_38_aux_2 >> fs[star_set_def] >>
             metis_tac[EXISTS_UNIQUE_THM]) >>
          qexists_tac `l` >> fs[star_set_def])
      >- (rfs[star_set_def] >>
          qspecl_then [`a`,`a'`,`A`,`f'`,`g'`] mp_tac fagt_A_38_aux_3 >>
          impl_tac >> simp[] >> rpt strip_tac >>
          `f' a1 IN B /\ g' a1 IN C` by fs[Sets_def] >>
          metis_tac[EXISTS_UNIQUE_THM]))
  (* square commutes *)
  >- (rpt strip_tac >>
      `star_map A f' a = MAP f' a /\ MAP f' a IN star_set B /\
       star_map A g' a = MAP g' a /\ MAP g' a IN star_set C` by
        metis_tac[fagt_A_38_aux_map] >>
      `star_map B g (MAP f' a) = MAP g (MAP f' a) /\
       star_map C f (MAP g' a) = MAP f (MAP g' a)` by
        metis_tac[fagt_A_38_aux_map] >>
      fs[MAP_MAP_o, MAP_EQ_f, star_set_def, EVERY_MEM])
QED
