Theory catA_48c3

Ancestors catA_4 catA_1 pred_set

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_rcancel:
  !(C : ('o,'m) cat) X A B a f g.
    is_category C /\ iso C X A a /\ B IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A B /\
    C.comp X A B f a = C.comp X A B g a ==> f = g
Proof
  rpt strip_tac >> fs[fagt_A_9_def] >>
  `C.comp A X B (C.comp X A B f a) j = C.comp A A B f (C.comp A X A a j)` by
    metis_tac[fagt_2_10_def] >>
  `C.comp A X B (C.comp X A B g a) j = C.comp A A B g (C.comp A X A a j)` by
    metis_tac[fagt_2_10_def] >>
  `C.comp A A B f (C.id A) = f /\ C.comp A A B g (C.id A) = g` by
    metis_tac[fagt_2_10_def] >>
  metis_tac[]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_lcancel:
  !(C : ('o,'m) cat) X Y B a u v.
    is_category C /\ iso C Y B a /\ X IN C.obj /\
    u IN C.hom X Y /\ v IN C.hom X Y /\
    C.comp X Y B a u = C.comp X Y B a v ==> u = v
Proof
  rpt strip_tac >> fs[fagt_A_9_def] >>
  `C.comp X B Y j (C.comp X Y B a u) = C.comp X Y Y (C.comp Y B Y j a) u` by
    metis_tac[fagt_2_10_def] >>
  `C.comp X B Y j (C.comp X Y B a v) = C.comp X Y Y (C.comp Y B Y j a) v` by
    metis_tac[fagt_2_10_def] >>
  `C.comp X Y Y (C.id Y) u = u /\ C.comp X Y Y (C.id Y) v = v` by
    metis_tac[fagt_2_10_def] >>
  metis_tac[]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_nat:
  !(C : ('m1,'o1) cat) (Fun1 : ('m1,'m2,'o1,'o2) functor) (Fun2 : ('m2,'m1,'o2,'o1) functor) alpha A B f.
    is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B ==>
    C.comp (Fun2.fobj (Fun1.fobj A)) (Fun2.fobj (Fun1.fobj B)) B (alpha B)
      (Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B f)) =
    C.comp (Fun2.fobj (Fun1.fobj A)) A B f (alpha A)
Proof
  rpt strip_tac >> fs[fagt_A_35_def] >>
  first_x_assum (qspecl_then [`A`,`B`,`f`] mp_tac) >>
  simp[fun_comp_def, id_functor_def]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_faith:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Fun1 Fun2 alpha A B f g.
    is_category C /\
    is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
    (!A. A IN C.obj ==> iso C (Fun2.fobj (Fun1.fobj A)) A (alpha A)) /\
    A IN C.obj /\ B IN C.obj /\ f IN C.hom A B /\ g IN C.hom A B /\
    Fun1.fmor A B f = Fun1.fmor A B g ==> f = g
Proof
  rpt strip_tac >>
  `C.comp (Fun2.fobj (Fun1.fobj A)) A B f (alpha A) =
   C.comp (Fun2.fobj (Fun1.fobj A)) A B g (alpha A)` by
    metis_tac[fagt_A_48_c3_aux_nat] >>
  metis_tac[fagt_A_48_c3_aux_rcancel]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_full:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Fun1 Fun2 alpha A B h.
    is_category C /\ is_category D /\
    is_functor C D Fun1 /\ is_functor D C Fun2 /\
    is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
    (!A. A IN C.obj ==> iso C (Fun2.fobj (Fun1.fobj A)) A (alpha A)) /\
    A IN C.obj /\ B IN C.obj /\ h IN D.hom (Fun1.fobj A) (Fun1.fobj B) ==>
    ?g. g IN C.hom A B /\
        Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B g) =
        Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) h
Proof
  rpt strip_tac >>
  qabbrev_tac `X = Fun2.fobj (Fun1.fobj A)` >>
  qabbrev_tac `Y = Fun2.fobj (Fun1.fobj B)` >>
  `Fun1.fobj A IN D.obj /\ Fun1.fobj B IN D.obj` by fs[fagt_A_33_def] >>
  `X IN C.obj /\ Y IN C.obj` by fs[fagt_A_33_def, Abbr`X`, Abbr`Y`] >>
  `Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) h IN C.hom X Y` by
    fs[fagt_A_33_def, Abbr`X`, Abbr`Y`] >>
  `iso C X A (alpha A) /\ iso C Y B (alpha B)` by simp[Abbr`X`,Abbr`Y`] >>
  qpat_x_assum `iso C X A _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  qpat_x_assum `iso C Y B _` (strip_assume_tac o REWRITE_RULE [fagt_A_9_def]) >>
  qabbrev_tac `Gh = Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) h` >>
  qexists_tac `C.comp A Y B (alpha B) (C.comp A X Y Gh j)` >>
  `C.comp A X Y Gh j IN C.hom A Y` by metis_tac[fagt_2_10_def] >>
  `C.comp A Y B (alpha B) (C.comp A X Y Gh j) IN C.hom A B` by
    metis_tac[fagt_2_10_def] >>
  simp[] >>
  qabbrev_tac `g = C.comp A Y B (alpha B) (C.comp A X Y Gh j)` >>
  `Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B g) IN C.hom X Y` by
    (fs[fagt_A_33_def, Abbr`X`, Abbr`Y`] >> metis_tac[]) >>
  `iso C Y B (alpha B)` by simp[Abbr`Y`] >>
  `C.comp X Y B (alpha B) (Fun2.fmor (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B g)) =
   C.comp X A B g (alpha A)` by
    (mp_tac (Q.SPECL [`C`,`Fun1`,`Fun2`,`alpha`,`A`,`B`,`g`]
              fagt_A_48_c3_aux_nat) >> simp[Abbr`X`,Abbr`Y`]) >>
  `C.comp X A B g (alpha A) = C.comp X Y B (alpha B) Gh` by
    (simp[Abbr`g`] >>
     `C.comp X A Y (C.comp A X Y Gh j) (alpha A) = Gh` by
       (`C.comp X A Y (C.comp A X Y Gh j) (alpha A) =
         C.comp X X Y Gh (C.comp X A X j (alpha A))` by metis_tac[fagt_2_10_def] >>
        metis_tac[fagt_2_10_def]) >>
     `C.comp X A B (C.comp A Y B (alpha B) (C.comp A X Y Gh j)) (alpha A) =
      C.comp X Y B (alpha B) (C.comp X A Y (C.comp A X Y Gh j) (alpha A))` by
       metis_tac[fagt_2_10_def] >>
     metis_tac[]) >>
  metis_tac[fagt_A_48_c3_aux_lcancel]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_fcomp:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Fun1 A B Cc f g.
    is_functor C D Fun1 /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ f IN C.hom A B /\ g IN C.hom B Cc ==>
    Fun1.fmor A Cc (C.comp A B Cc g f) =
    D.comp (Fun1.fobj A) (Fun1.fobj B) (Fun1.fobj Cc)
           (Fun1.fmor B Cc g) (Fun1.fmor A B f)
Proof
  rw[fagt_A_33_def] >> metis_tac[]
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_ff:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Fun1 Fun2 alpha beta.
    is_category C /\ is_category D /\
    is_functor C D Fun1 /\ is_functor D C Fun2 /\
    is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
    is_nat_trans D D (fun_comp D Fun2 Fun1) (id_functor D) beta /\
    (!A. A IN C.obj ==> iso C (Fun2.fobj (Fun1.fobj A)) A (alpha A)) /\
    (!B. B IN D.obj ==> iso D (Fun1.fobj (Fun2.fobj B)) B (beta B)) ==>
    !A B. A IN C.obj /\ B IN C.obj ==>
      BIJ (Fun1.fmor A B) (C.hom A B) (D.hom (Fun1.fobj A) (Fun1.fobj B))
Proof
  rpt strip_tac >> rw[BIJ_DEF, INJ_DEF, SURJ_DEF]
  >- (fs[fagt_A_33_def])
  >- (metis_tac[fagt_A_48_c3_aux_faith])
  >- (fs[fagt_A_33_def])
  >- (rename1 `h IN D.hom _ _` >>
      `Fun1.fobj A IN D.obj /\ Fun1.fobj B IN D.obj` by fs[fagt_A_33_def] >>
      mp_tac (Q.SPECL [`C`,`D`,`Fun1`,`Fun2`,`alpha`,`A`,`B`,`h`]
                fagt_A_48_c3_aux_full) >>
      simp[] >> strip_tac >>
      qexists_tac `g` >> simp[] >>
      `Fun1.fmor A B g IN D.hom (Fun1.fobj A) (Fun1.fobj B)` by fs[fagt_A_33_def] >>
      metis_tac[fagt_A_48_c3_aux_faith])
QED

(* aux for A.48-c3 *)
Theorem fagt_A_48_c3_aux_isopres:
  !(C : ('m1,'o1) cat) (D : ('m2,'o2) cat) Fun1 A B i.
    is_functor C D Fun1 /\ iso C A B i ==>
    iso D (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B i)
Proof
  rpt strip_tac >> fs[fagt_A_9_def, fagt_A_33_def] >>
  `Fun1.fmor B A j IN D.hom (Fun1.fobj B) (Fun1.fobj A)` by metis_tac[] >>
  `Fun1.fmor A B i IN D.hom (Fun1.fobj A) (Fun1.fobj B)` by metis_tac[] >>
  simp[] >> qexists_tac `Fun1.fmor B A j` >> simp[] >>
  metis_tac[]
QED

(* Claim A.48-c3 p351 l47 | deps: Def A.47, Def A.33 | proof: book *)
Theorem fagt_A_48_c3:
  !(C : ('mC,'oC) cat) (D : ('mD,'oD) cat)
   (Fun1 : ('mC,'mD,'oC,'oD) functor)
   (Fun2 : ('mD,'mC,'oD,'oC) functor) alpha beta.
    is_category C /\ is_category D /\
    is_functor C D Fun1 /\ is_functor D C Fun2 /\
    is_nat_trans C C (fun_comp C Fun1 Fun2) (id_functor C) alpha /\
    is_nat_trans D D (fun_comp D Fun2 Fun1) (id_functor D) beta /\
    (!A. A IN C.obj ==> iso C (Fun2.fobj (Fun1.fobj A)) A (alpha A)) /\
    (!B. B IN D.obj ==> iso D (Fun1.fobj (Fun2.fobj B)) B (beta B)) ==>
    (!A B. A IN C.obj /\ B IN C.obj ==>
       ((?i. iso C A B i) <=> (?i. iso D (Fun1.fobj A) (Fun1.fobj B) i))) /\
    (!X. X IN D.obj ==>
       ?A. A IN C.obj /\ ?i. iso D (Fun1.fobj A) X i) /\
    (!A B. A IN C.obj /\ B IN C.obj ==>
       BIJ (Fun1.fmor A B) (C.hom A B)
           (D.hom (Fun1.fobj A) (Fun1.fobj B)))
Proof
  rpt strip_tac
  >- (eq_tac >> strip_tac
      >- (metis_tac[fagt_A_48_c3_aux_isopres])
      >- (rename1 `iso D _ _ h` >>
          `BIJ (Fun1.fmor A B) (C.hom A B) (D.hom (Fun1.fobj A) (Fun1.fobj B))` by
            metis_tac[fagt_A_48_c3_aux_ff] >>
          `BIJ (Fun1.fmor B A) (C.hom B A) (D.hom (Fun1.fobj B) (Fun1.fobj A))` by
            metis_tac[fagt_A_48_c3_aux_ff] >>
          fs[fagt_A_9_def, BIJ_DEF, SURJ_DEF, INJ_DEF] >>
          rename1 `k IN D.hom (Fun1.fobj B) (Fun1.fobj A)` >>
          `?g. g IN C.hom A B /\ Fun1.fmor A B g = h` by metis_tac[] >>
          `?g'. g' IN C.hom B A /\ Fun1.fmor B A g' = k` by metis_tac[] >>
          qexists_tac `g` >> simp[] >> qexists_tac `g'` >> simp[] >>
          `C.comp B A B g g' IN C.hom B B /\ C.comp A B A g' g IN C.hom A A` by
            metis_tac[fagt_2_10_def] >>
          `C.id B IN C.hom B B /\ C.id A IN C.hom A A` by metis_tac[fagt_2_10_def] >>
          `Fun1.fmor B B (C.comp B A B g g') = Fun1.fmor B B (C.id B)` by
            (`Fun1.fmor B B (C.comp B A B g g') =
              D.comp (Fun1.fobj B) (Fun1.fobj A) (Fun1.fobj B) (Fun1.fmor A B g) (Fun1.fmor B A g')` by
               metis_tac[fagt_A_48_c3_aux_fcomp] >>
             `Fun1.fmor B B (C.id B) = D.id (Fun1.fobj B)` by
               fs[fagt_A_33_def] >>
             gvs[]) >>
          `Fun1.fmor A A (C.comp A B A g' g) = Fun1.fmor A A (C.id A)` by
            (`Fun1.fmor A A (C.comp A B A g' g) =
              D.comp (Fun1.fobj A) (Fun1.fobj B) (Fun1.fobj A) (Fun1.fmor B A g') (Fun1.fmor A B g)` by
               metis_tac[fagt_A_48_c3_aux_fcomp] >>
             `Fun1.fmor A A (C.id A) = D.id (Fun1.fobj A)` by
               fs[fagt_A_33_def] >>
             gvs[]) >>
          conj_tac
          >- (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`alpha`,`B`,`B`,
                `C.comp B A B g g'`,`C.id B`] mp_tac fagt_A_48_c3_aux_faith >> simp[fagt_A_9_def] >> TRY (strip_tac >> first_assum ACCEPT_TAC) >> TRY (metis_tac[]))
          >- (qspecl_then [`C`,`D`,`Fun1`,`Fun2`,`alpha`,`A`,`A`,
                `C.comp A B A g' g`,`C.id A`] mp_tac fagt_A_48_c3_aux_faith >> simp[fagt_A_9_def] >> TRY (strip_tac >> first_assum ACCEPT_TAC) >> TRY (metis_tac[]))))
  >- (qexists_tac `Fun2.fobj X` >> fs[fagt_A_33_def] >>
      metis_tac[])
  >- metis_tac[fagt_A_48_c3_aux_ff]
QED
