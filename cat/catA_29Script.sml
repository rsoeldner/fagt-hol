Theory catA_29

Ancestors catA_1 catA_1b

(* aux for A.29 *)
Theorem fagt_A_29_aux_1:
  !(C : ('o,'m) cat) A B D iA iB X u v.
    is_coproduct C (A,B,D) (iA,iB) /\ X IN C.obj /\
    u IN C.hom D X /\ v IN C.hom D X /\
    C.comp A D X u iA = C.comp A D X v iA /\
    C.comp B D X u iB = C.comp B D X v iB /\
    C.comp A D X v iA IN C.hom A X /\
    C.comp B D X v iB IN C.hom B X ==>
    u = v
Proof
  rpt strip_tac >>
  qpat_x_assum `is_coproduct _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_26_def]) >>
  first_x_assum (qspecl_then
    [`X`, `C.comp A D X v iA`, `C.comp B D X v iB`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum irule >> asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_2:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X u v.
    is_category C /\
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ X IN C.obj /\
    u IN C.hom D X /\ v IN C.hom D X /\
    C.comp B D X u g' = C.comp B D X v g' /\
    C.comp Cc D X u f' = C.comp Cc D X v f' ==>
    u = v
Proof
  rpt strip_tac >>
  qpat_x_assum `is_pushout _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fagt_A_17_def]) >>
  qpat_x_assum `is_category C`
    (strip_assume_tac o REWRITE_RULE [fagt_2_10_def]) >>
  first_x_assum (qspecl_then
    [`X`, `C.comp B D X v g'`, `C.comp Cc D X v f'`] mp_tac) >>
  impl_tac
  >- (`C.comp B D X v g' IN C.hom B X` by
        (first_x_assum irule >> asm_rewrite_tac []) >>
      `C.comp Cc D X v f' IN C.hom Cc X` by
        (first_x_assum irule >> asm_rewrite_tac []) >>
      asm_simp_tac bool_ss []) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  first_x_assum irule >> asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_3:
  !(C : ('o,'m) cat) A B Cc g f.
    is_category C /\ A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
    g IN C.hom B Cc /\ f IN C.hom A B ==>
    C.comp A B Cc g f IN C.hom A Cc
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_2_10_def] >> strip_tac >>
  qpat_x_assum `!A B Cc g f. _ ==> C.comp A B Cc g f IN _` irule >>
  asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_4:
  !(C : ('o,'m) cat) A B Cc D f g h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom B Cc /\ h IN C.hom Cc D ==>
    C.comp A B D (C.comp B Cc D h g) f =
    C.comp A Cc D h (C.comp A B Cc g f)
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_2_10_def] >> strip_tac >>
  qpat_x_assum `!A B Cc D f g h. _` irule >>
  asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_5:
  !(C : ('o,'m) cat) A B Cc D f g f' g'.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') ==>
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ D IN C.obj /\
    f IN C.hom A B /\ g IN C.hom A Cc /\
    f' IN C.hom Cc D /\ g' IN C.hom B D /\
    C.comp A Cc D f' g = C.comp A B D g' f
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_17_def] >> strip_tac >>
  asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_6:
  !(C : ('o,'m) cat) A B Cc D f g f' g' X h k.
    is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ X IN C.obj /\
    h IN C.hom B X /\ k IN C.hom Cc X /\
    C.comp A Cc X k g = C.comp A B X h f ==>
    ?x. x IN C.hom D X /\
        C.comp B D X x g' = h /\
        C.comp Cc D X x f' = k
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_17_def] >> strip_tac >>
  first_x_assum (qspecl_then [`X`, `h`, `k`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qexists_tac `x` >> asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_7:
  !(C : ('o,'m) cat) A B D iA iB.
    is_coproduct C (A,B,D) (iA,iB) ==>
    A IN C.obj /\ B IN C.obj /\ D IN C.obj /\
    iA IN C.hom A D /\ iB IN C.hom B D
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_26_def] >> strip_tac >>
  asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_8:
  !(C : ('o,'m) cat) A B D iA iB X f g.
    is_coproduct C (A,B,D) (iA,iB) /\ X IN C.obj /\
    f IN C.hom A X /\ g IN C.hom B X ==>
    ?h. h IN C.hom D X /\
        C.comp A D X h iA = f /\
        C.comp B D X h iB = g
Proof
  rpt gen_tac >> REWRITE_TAC [fagt_A_26_def] >> strip_tac >>
  first_x_assum (qspecl_then [`X`, `f`, `g`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> strip_tac >>
  qexists_tac `h` >> asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_9:
  !(C : ('o,'m) cat) A B D iA iB X u v.
    is_category C /\
    is_coproduct C (A,B,D) (iA,iB) /\ X IN C.obj /\
    u IN C.hom D X /\ v IN C.hom D X /\
    C.comp A D X u iA = C.comp A D X v iA /\
    C.comp B D X u iB = C.comp B D X v iB ==>
    u = v
Proof
  rpt strip_tac >>
  irule fagt_A_29_aux_1 >>
  drule fagt_A_29_aux_7 >> strip_tac >>
  qexistsl_tac [`A`, `B`, `C`, `D`, `X`, `iA`, `iB`] >>
  asm_rewrite_tac [] >>
  conj_tac >> irule fagt_A_29_aux_3 >> asm_rewrite_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_10:
  !(C : ('o,'m) cat) A B Cc Cc' D x f g k h.
    is_category C /\
    A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\ Cc' IN C.obj /\ D IN C.obj /\
    x IN C.hom A B /\ f IN C.hom B Cc /\ g IN C.hom Cc D /\
    k IN C.hom B Cc' /\ h IN C.hom Cc' D /\
    C.comp B Cc D g f = C.comp B Cc' D h k ==>
    C.comp A Cc D g (C.comp A B Cc f x) =
    C.comp A Cc' D h (C.comp A B Cc' k x)
Proof
  rpt strip_tac >>
  `C.comp A Cc D g (C.comp A B Cc f x) =
   C.comp A B D (C.comp B Cc D g f) x` by
    (irule EQ_SYM >> irule fagt_A_29_aux_4 >> asm_rewrite_tac []) >>
  `C.comp A Cc' D h (C.comp A B Cc' k x) =
   C.comp A B D (C.comp B Cc' D h k) x` by
    (irule EQ_SYM >> irule fagt_A_29_aux_4 >> asm_rewrite_tac []) >>
  asm_rewrite_tac []
QED

fun fagt_A_29_hom_tac g =
  (first_assum ACCEPT_TAC ORELSE
   (irule fagt_A_29_aux_3 >> rpt conj_tac >> fagt_A_29_hom_tac)) g;

val fagt_A_29_side_tac =
  rpt conj_tac >>
  (REFL_TAC ORELSE first_assum (ACCEPT_TAC o SYM) ORELSE fagt_A_29_hom_tac);

fun fagt_A_29_asc (a,b,c,d) (h,g,f) =
  qspecl_then [`C`,a,b,c,d,f,g,h] mp_tac fagt_A_29_aux_4 >>
  impl_tac >- fagt_A_29_side_tac >> strip_tac;

(* aux for A.29 *)
Theorem fagt_A_29_aux_11:
  !(C : ('o,'m) cat) A1 A12 B1 B12 Cc D1 E iA1 iB1 f1 f12 abar ebar
     a1 b1 c1 d1 c.
    is_category C /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    A12 IN C.obj /\ B12 IN C.obj /\ E IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f12 IN C.hom A12 B12 /\ abar IN C.hom A12 Cc /\
    ebar IN C.hom B12 E /\ d1 IN C.hom D1 E /\ c IN C.hom Cc E /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp Cc D1 E d1 c1 = c ==>
    C.comp A1 A12 E (C.comp A12 Cc E c abar) iA1 =
    C.comp A1 A12 E (C.comp A12 B12 E ebar f12) iA1
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  fagt_A_29_asc (`A1`,`A12`,`Cc`,`E`) (`c`,`abar`,`iA1`) >>
  fagt_A_29_asc (`A1`,`Cc`,`D1`,`E`) (`d1`,`c1`,`a1`) >>
  fagt_A_29_asc (`A1`,`B1`,`D1`,`E`) (`d1`,`b1`,`f1`) >>
  fagt_A_29_asc (`A1`,`B1`,`B12`,`E`) (`ebar`,`iB1`,`f1`) >>
  fagt_A_29_asc (`A1`,`A12`,`B12`,`E`) (`ebar`,`f12`,`iA1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_12:
  !(C : ('o,'m) cat) A1 A12 B1 B12 Cc D1 X iA1 iB1 f1 f12 abar
     a1 b1 c1 h k.
    is_category C /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    A12 IN C.obj /\ B12 IN C.obj /\ X IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f12 IN C.hom A12 B12 /\ abar IN C.hom A12 Cc /\
    h IN C.hom B12 X /\ k IN C.hom Cc X /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp A12 Cc X k abar = C.comp A12 B12 X h f12 ==>
    ?x1. x1 IN C.hom D1 X /\
         C.comp B1 D1 X x1 b1 = C.comp B1 B12 X h iB1 /\
         C.comp Cc D1 X x1 c1 = k
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  fagt_A_29_asc (`A1`,`A12`,`Cc`,`X`) (`k`,`abar`,`iA1`) >>
  fagt_A_29_asc (`A1`,`A12`,`B12`,`X`) (`h`,`f12`,`iA1`) >>
  fagt_A_29_asc (`A1`,`B1`,`B12`,`X`) (`h`,`iB1`,`f1`) >>
  `C.comp A1 Cc X k a1 = C.comp A1 B1 X (C.comp B1 B12 X h iB1) f1` by
    metis_tac [] >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`a1`,`c1`,`b1`,`X`,
               `C.comp B1 B12 X h iB1`,`k`] mp_tac fagt_A_29_aux_6 >>
  impl_tac >- fagt_A_29_side_tac >>
  disch_then ACCEPT_TAC
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_13:
  !(C : ('o,'m) cat) B1 B12 D1 E X iB1 ebar b1 d1 x h x1.
    is_category C /\
    B1 IN C.obj /\ B12 IN C.obj /\ D1 IN C.obj /\ E IN C.obj /\
    X IN C.obj /\
    iB1 IN C.hom B1 B12 /\ ebar IN C.hom B12 E /\
    b1 IN C.hom B1 D1 /\ d1 IN C.hom D1 E /\
    x IN C.hom E X /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp D1 E X x d1 = x1 /\
    C.comp B1 D1 X x1 b1 = C.comp B1 B12 X h iB1 ==>
    C.comp B1 B12 X (C.comp B12 E X x ebar) iB1 = C.comp B1 B12 X h iB1
Proof
  rpt strip_tac >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`x`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`x`,`d1`,`b1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_14:
  !(C : ('o,'m) cat) A1 B1 B12 Cc D1 E X iB1 f1 ebar a1 b1 c1 d1 c u v.
    is_category C /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    B12 IN C.obj /\ E IN C.obj /\ X IN C.obj /\
    iB1 IN C.hom B1 B12 /\ ebar IN C.hom B12 E /\
    d1 IN C.hom D1 E /\ c IN C.hom Cc E /\
    u IN C.hom E X /\ v IN C.hom E X /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp B12 E X u ebar = C.comp B12 E X v ebar /\
    C.comp Cc E X u c = C.comp Cc E X v c ==>
    C.comp D1 E X u d1 = C.comp D1 E X v d1
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`u`,`d1`,`b1`) >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`v`,`d1`,`b1`) >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`u`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`v`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`u`,`d1`,`c1`) >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`v`,`d1`,`c1`) >>
  `C.comp B1 D1 X (C.comp D1 E X u d1) b1 =
   C.comp B1 D1 X (C.comp D1 E X v d1) b1` by metis_tac [] >>
  `C.comp Cc D1 X (C.comp D1 E X u d1) c1 =
   C.comp Cc D1 X (C.comp D1 E X v d1) c1` by metis_tac [] >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`a1`,`c1`,`b1`,`X`,
               `C.comp D1 E X u d1`,`C.comp D1 E X v d1`]
    mp_tac fagt_A_29_aux_2 >>
  impl_tac >- fagt_A_29_side_tac >>
  disch_then ACCEPT_TAC
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_15:
  !(C : ('o,'m) cat) A1 B1 B12 Cc D1 E X iB1 f1 ebar a1 b1 c1 d1 c
     x h1 kk.
    is_category C /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    B12 IN C.obj /\ E IN C.obj /\ X IN C.obj /\
    iB1 IN C.hom B1 B12 /\ ebar IN C.hom B12 E /\
    d1 IN C.hom D1 E /\ c IN C.hom Cc E /\
    x IN C.hom E X /\ h1 IN C.hom D1 X /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp B12 E X x ebar = kk /\
    C.comp B1 B12 X kk iB1 = C.comp B1 D1 X h1 b1 /\
    C.comp Cc E X x c = C.comp Cc D1 X h1 c1 ==>
    C.comp D1 E X x d1 = h1
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`x`,`d1`,`b1`) >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`x`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`x`,`d1`,`c1`) >>
  `C.comp B1 D1 X (C.comp D1 E X x d1) b1 = C.comp B1 D1 X h1 b1` by
    metis_tac [] >>
  `C.comp Cc D1 X (C.comp D1 E X x d1) c1 = C.comp Cc D1 X h1 c1` by
    metis_tac [] >>
  qspecl_then [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`a1`,`c1`,`b1`,`X`,
               `C.comp D1 E X x d1`,`h1`] mp_tac fagt_A_29_aux_2 >>
  impl_tac >- fagt_A_29_side_tac >>
  disch_then ACCEPT_TAC
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_16:
  !(C : ('o,'m) cat) B1 B12 D1 E X iB1 ebar b1 d1 u v.
    is_category C /\
    B1 IN C.obj /\ B12 IN C.obj /\ D1 IN C.obj /\ E IN C.obj /\
    X IN C.obj /\
    iB1 IN C.hom B1 B12 /\ ebar IN C.hom B12 E /\
    b1 IN C.hom B1 D1 /\ d1 IN C.hom D1 E /\
    u IN C.hom E X /\ v IN C.hom E X /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp D1 E X u d1 = C.comp D1 E X v d1 ==>
    C.comp B1 B12 X (C.comp B12 E X u ebar) iB1 =
    C.comp B1 B12 X (C.comp B12 E X v ebar) iB1
Proof
  rpt strip_tac >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`u`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`B1`,`B12`,`E`,`X`) (`v`,`ebar`,`iB1`) >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`u`,`d1`,`b1`) >>
  fagt_A_29_asc (`B1`,`D1`,`E`,`X`) (`v`,`d1`,`b1`) >>
  metis_tac []
QED

fun fagt_A_29_use th args =
  qspecl_then args mp_tac th >> impl_tac >- fagt_A_29_side_tac;

(* aux for A.29 *)
Theorem fagt_A_29_aux_17:
  !(C : ('o,'m) cat) Cc D1 E X c1 d1 c x x1 k.
    is_category C /\
    Cc IN C.obj /\ D1 IN C.obj /\ E IN C.obj /\ X IN C.obj /\
    c1 IN C.hom Cc D1 /\ d1 IN C.hom D1 E /\ x IN C.hom E X /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp D1 E X x d1 = x1 /\
    C.comp Cc D1 X x1 c1 = k ==>
    C.comp Cc E X x c = k
Proof
  rpt strip_tac >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`x`,`d1`,`c1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_18:
  !(C : ('o,'m) cat) Cc D1 E X c1 d1 c u v.
    is_category C /\
    Cc IN C.obj /\ D1 IN C.obj /\ E IN C.obj /\ X IN C.obj /\
    c1 IN C.hom Cc D1 /\ d1 IN C.hom D1 E /\
    u IN C.hom E X /\ v IN C.hom E X /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp D1 E X u d1 = C.comp D1 E X v d1 ==>
    C.comp Cc E X u c = C.comp Cc E X v c
Proof
  rpt strip_tac >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`u`,`d1`,`c1`) >>
  fagt_A_29_asc (`Cc`,`D1`,`E`,`X`) (`v`,`d1`,`c1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_19:
  !(C : ('o,'m) cat) A1 A12 B1 B12 Cc E iA1 iB1 f1 f12 abar ebar a1 c.
    is_category C /\
    A1 IN C.obj /\ A12 IN C.obj /\ B1 IN C.obj /\ B12 IN C.obj /\
    Cc IN C.obj /\ E IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f1 IN C.hom A1 B1 /\ f12 IN C.hom A12 B12 /\
    abar IN C.hom A12 Cc /\ ebar IN C.hom B12 E /\ c IN C.hom Cc E /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp A12 Cc E c abar = C.comp A12 B12 E ebar f12 ==>
    C.comp A1 Cc E c a1 =
    C.comp A1 B1 E (C.comp B1 B12 E ebar iB1) f1
Proof
  rpt strip_tac >>
  fagt_A_29_asc (`A1`,`A12`,`Cc`,`E`) (`c`,`abar`,`iA1`) >>
  fagt_A_29_asc (`A1`,`A12`,`B12`,`E`) (`ebar`,`f12`,`iA1`) >>
  fagt_A_29_asc (`A1`,`B1`,`B12`,`E`) (`ebar`,`iB1`,`f1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_20:
  !(C : ('o,'m) cat) A1 A12 B1 B12 Cc D1 X iA1 iB1 f1 f12 abar
     a1 b1 c1 h1 kk kc.
    is_category C /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    A12 IN C.obj /\ B12 IN C.obj /\ X IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f12 IN C.hom A12 B12 /\ abar IN C.hom A12 Cc /\
    h1 IN C.hom D1 X /\ kk IN C.hom B12 X /\ kc IN C.hom Cc X /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp B1 B12 X kk iB1 = C.comp B1 D1 X h1 b1 /\
    C.comp Cc D1 X h1 c1 = kc ==>
    C.comp A1 A12 X (C.comp A12 Cc X kc abar) iA1 =
    C.comp A1 A12 X (C.comp A12 B12 X kk f12) iA1
Proof
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  fagt_A_29_asc (`A1`,`A12`,`Cc`,`X`) (`kc`,`abar`,`iA1`) >>
  fagt_A_29_asc (`A1`,`Cc`,`D1`,`X`) (`h1`,`c1`,`a1`) >>
  fagt_A_29_asc (`A1`,`B1`,`D1`,`X`) (`h1`,`b1`,`f1`) >>
  fagt_A_29_asc (`A1`,`B1`,`B12`,`X`) (`kk`,`iB1`,`f1`) >>
  fagt_A_29_asc (`A1`,`A12`,`B12`,`X`) (`kk`,`f12`,`iA1`) >>
  metis_tac []
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_21:
  !(C : ('o,'m) cat) A1 A2 B1 B2 Cc D1 D2 E A12 B12
     iA1 iA2 iB1 iB2 a1 a2 f1 f2 b1 b2 c1 c2 d1 d2 c f12 abar ebar.
    is_category C /\
    is_coproduct C (A1,A2,A12) (iA1,iA2) /\
    is_coproduct C (B1,B2,B12) (iB1,iB2) /\
    f12 IN C.hom A12 B12 /\ abar IN C.hom A12 Cc /\
    ebar IN C.hom B12 E /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A2 A12 B12 f12 iA2 = C.comp A2 B2 B12 iB2 f2 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp A2 A12 Cc abar iA2 = a2 /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp B2 B12 E ebar iB2 = C.comp B2 D2 E d2 b2 /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    is_pushout C (A2,B2,Cc,D2) (f2,a2) (c2,b2) /\
    is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1) /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp Cc D2 E d2 c2 = c ==>
    is_pushout C (A12,B12,Cc,E) (f12,abar) (c,ebar)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_A_29_aux_5 >> imp_res_tac fagt_A_29_aux_7 >>
  `c IN C.hom Cc E` by
    (qpat_assum `C.comp Cc D1 E d1 c1 = c` (SUBST1_TAC o SYM) >>
     fagt_A_29_hom_tac) >>
  REWRITE_TAC [fagt_A_17_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC)
  >- (fagt_A_29_use fagt_A_29_aux_11
        [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`D1`,`E`,`iA1`,`iB1`,`f1`,`f12`,
         `abar`,`ebar`,`a1`,`b1`,`c1`,`d1`,`c`] >> strip_tac >>
      fagt_A_29_use fagt_A_29_aux_11
        [`C`,`A2`,`A12`,`B2`,`B12`,`Cc`,`D2`,`E`,`iA2`,`iB2`,`f2`,`f12`,
         `abar`,`ebar`,`a2`,`b2`,`c2`,`d2`,`c`] >> strip_tac >>
      fagt_A_29_use fagt_A_29_aux_9
        [`C`,`A1`,`A2`,`A12`,`iA1`,`iA2`,`E`,`C.comp A12 Cc E c abar`,
         `C.comp A12 B12 E ebar f12`] >>
      disch_then ACCEPT_TAC) >>
  qx_genl_tac [`X`,`h`,`k`] >> strip_tac >>
  (* 2 *)
  fagt_A_29_use fagt_A_29_aux_12
    [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`D1`,`X`,`iA1`,`iB1`,`f1`,`f12`,
     `abar`,`a1`,`b1`,`c1`,`h`,`k`] >>
  disch_then (qx_choose_then `x1` strip_assume_tac) >>
  (* 3 *)
  fagt_A_29_use fagt_A_29_aux_12
    [`C`,`A2`,`A12`,`B2`,`B12`,`Cc`,`D2`,`X`,`iA2`,`iB2`,`f2`,`f12`,
     `abar`,`a2`,`b2`,`c2`,`h`,`k`] >>
  disch_then (qx_choose_then `x2` strip_assume_tac) >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- ((* 4 *)
      `C.comp Cc D2 X x2 c2 = C.comp Cc D1 X x1 c1` by
        asm_rewrite_tac [] >>
      fagt_A_29_use fagt_A_29_aux_6
        [`C`,`Cc`,`D1`,`D2`,`E`,`c1`,`c2`,`d2`,`d1`,`X`,`x1`,`x2`] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      (* 5 *)
      fagt_A_29_use fagt_A_29_aux_13
        [`C`,`B1`,`B12`,`D1`,`E`,`X`,`iB1`,`ebar`,`b1`,`d1`,`x`,`h`,`x1`] >>
      strip_tac >>
      fagt_A_29_use fagt_A_29_aux_13
        [`C`,`B2`,`B12`,`D2`,`E`,`X`,`iB2`,`ebar`,`b2`,`d2`,`x`,`h`,`x2`] >>
      strip_tac >>
      fagt_A_29_use fagt_A_29_aux_9
        [`C`,`B1`,`B2`,`B12`,`iB1`,`iB2`,`X`,`C.comp B12 E X x ebar`,`h`] >>
      strip_tac >>
      fagt_A_29_use fagt_A_29_aux_17
        [`C`,`Cc`,`D1`,`E`,`X`,`c1`,`d1`,`c`,`x`,`x1`,`k`] >>
      strip_tac >>
      qexists_tac `x` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  (* 6 *)
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  `C.comp B12 E X u ebar = C.comp B12 E X v ebar` by asm_rewrite_tac [] >>
  `C.comp Cc E X u c = C.comp Cc E X v c` by asm_rewrite_tac [] >>
  fagt_A_29_use fagt_A_29_aux_14
    [`C`,`A1`,`B1`,`B12`,`Cc`,`D1`,`E`,`X`,`iB1`,`f1`,`ebar`,`a1`,`b1`,
     `c1`,`d1`,`c`,`u`,`v`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_14
    [`C`,`A2`,`B2`,`B12`,`Cc`,`D2`,`E`,`X`,`iB2`,`f2`,`ebar`,`a2`,`b2`,
     `c2`,`d2`,`c`,`u`,`v`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_2
    [`C`,`Cc`,`D1`,`D2`,`E`,`c1`,`c2`,`d2`,`d1`,`X`,`u`,`v`] >>
  disch_then ACCEPT_TAC
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_22:
  !(C : ('o,'m) cat) A1 A2 B1 B2 Cc D1 D2 E A12 B12
     iA1 iA2 iB1 iB2 a1 a2 f1 f2 b1 b2 c1 c2 d1 d2 c f12 abar ebar.
    is_category C /\
    is_coproduct C (A1,A2,A12) (iA1,iA2) /\
    is_coproduct C (B1,B2,B12) (iB1,iB2) /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A2 A12 B12 f12 iA2 = C.comp A2 B2 B12 iB2 f2 /\
    C.comp A1 A12 Cc abar iA1 = a1 /\
    C.comp A2 A12 Cc abar iA2 = a2 /\
    d1 IN C.hom D1 E /\ d2 IN C.hom D2 E /\
    C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
    C.comp B2 B12 E ebar iB2 = C.comp B2 D2 E d2 b2 /\
    is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
    is_pushout C (A2,B2,Cc,D2) (f2,a2) (c2,b2) /\
    is_pushout C (A12,B12,Cc,E) (f12,abar) (c,ebar) /\
    C.comp Cc D1 E d1 c1 = c /\
    C.comp Cc D2 E d2 c2 = c ==>
    is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1)
Proof
  rpt strip_tac >>
  imp_res_tac fagt_A_29_aux_5 >> imp_res_tac fagt_A_29_aux_7 >>
  REWRITE_TAC [fagt_A_17_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC)
  >- asm_rewrite_tac [] >>
  qx_genl_tac [`X`,`h1`,`h2`] >> strip_tac >>
  qabbrev_tac `kc = C.comp Cc D1 X h1 c1` >>
  `C.comp Cc D1 X h1 c1 = kc` by simp_tac bool_ss [Abbr `kc`] >>
  `C.comp Cc D2 X h2 c2 = kc` by asm_rewrite_tac [] >>
  `kc IN C.hom Cc X` by
    (qpat_assum `C.comp Cc D1 X h1 c1 = kc` (SUBST1_TAC o SYM) >>
     fagt_A_29_hom_tac) >>
  (* 9 *)
  fagt_A_29_use fagt_A_29_aux_8
    [`C`,`B1`,`B2`,`B12`,`iB1`,`iB2`,`X`,`C.comp B1 D1 X h1 b1`,
     `C.comp B2 D2 X h2 b2`] >>
  disch_then (qx_choose_then `kk` strip_assume_tac) >>
  fagt_A_29_use fagt_A_29_aux_20
    [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`D1`,`X`,`iA1`,`iB1`,`f1`,`f12`,
     `abar`,`a1`,`b1`,`c1`,`h1`,`kk`,`kc`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_20
    [`C`,`A2`,`A12`,`B2`,`B12`,`Cc`,`D2`,`X`,`iA2`,`iB2`,`f2`,`f12`,
     `abar`,`a2`,`b2`,`c2`,`h2`,`kk`,`kc`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_9
    [`C`,`A1`,`A2`,`A12`,`iA1`,`iA2`,`X`,`C.comp A12 Cc X kc abar`,
     `C.comp A12 B12 X kk f12`] >> strip_tac >>
  simp_tac bool_ss [EXISTS_UNIQUE_THM] >> conj_tac
  >- ((* 10 *)
      fagt_A_29_use fagt_A_29_aux_6
        [`C`,`A12`,`B12`,`Cc`,`E`,`f12`,`abar`,`c`,`ebar`,`X`,`kk`,`kc`] >>
      disch_then (qx_choose_then `x` strip_assume_tac) >>
      (* 11 *)
      `C.comp Cc E X x c = C.comp Cc D1 X h1 c1` by asm_rewrite_tac [] >>
      `C.comp Cc E X x c = C.comp Cc D2 X h2 c2` by asm_rewrite_tac [] >>
      fagt_A_29_use fagt_A_29_aux_15
        [`C`,`A1`,`B1`,`B12`,`Cc`,`D1`,`E`,`X`,`iB1`,`f1`,`ebar`,`a1`,
         `b1`,`c1`,`d1`,`c`,`x`,`h1`,`kk`] >> strip_tac >>
      fagt_A_29_use fagt_A_29_aux_15
        [`C`,`A2`,`B2`,`B12`,`Cc`,`D2`,`E`,`X`,`iB2`,`f2`,`ebar`,`a2`,
         `b2`,`c2`,`d2`,`c`,`x`,`h2`,`kk`] >> strip_tac >>
      qexists_tac `x` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  (* 12 *)
  qx_genl_tac [`u`,`v`] >> strip_tac >>
  `C.comp D1 E X u d1 = C.comp D1 E X v d1` by asm_rewrite_tac [] >>
  `C.comp D2 E X u d2 = C.comp D2 E X v d2` by asm_rewrite_tac [] >>
  fagt_A_29_use fagt_A_29_aux_16
    [`C`,`B1`,`B12`,`D1`,`E`,`X`,`iB1`,`ebar`,`b1`,`d1`,`u`,`v`] >>
  strip_tac >>
  fagt_A_29_use fagt_A_29_aux_16
    [`C`,`B2`,`B12`,`D2`,`E`,`X`,`iB2`,`ebar`,`b2`,`d2`,`u`,`v`] >>
  strip_tac >>
  fagt_A_29_use fagt_A_29_aux_9
    [`C`,`B1`,`B2`,`B12`,`iB1`,`iB2`,`X`,`C.comp B12 E X u ebar`,
     `C.comp B12 E X v ebar`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_18
    [`C`,`Cc`,`D1`,`E`,`X`,`c1`,`d1`,`c`,`u`,`v`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_2
    [`C`,`A12`,`B12`,`Cc`,`E`,`f12`,`abar`,`c`,`ebar`,`X`,`u`,`v`] >>
  disch_then ACCEPT_TAC
QED

(* aux for A.29 *)
Theorem fagt_A_29_aux_23:
  !(C : ('o,'m) cat) A1 A12 B1 B12 Cc E iA1 iB1 f1 f12 abar ebar c.
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
      f IN C.hom A B /\ g IN C.hom A Cc ==>
      ?D f' g'. is_pushout C (A,B,Cc,D) (f,g) (f',g')) /\
    A1 IN C.obj /\ A12 IN C.obj /\ B1 IN C.obj /\ B12 IN C.obj /\
    Cc IN C.obj /\ E IN C.obj /\
    iA1 IN C.hom A1 A12 /\ iB1 IN C.hom B1 B12 /\
    f1 IN C.hom A1 B1 /\ f12 IN C.hom A12 B12 /\
    abar IN C.hom A12 Cc /\ ebar IN C.hom B12 E /\ c IN C.hom Cc E /\
    C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
    C.comp A12 Cc E c abar = C.comp A12 B12 E ebar f12 ==>
    ?D1 b1 c1 d1.
      is_pushout C (A1,B1,Cc,D1)
        (f1, C.comp A1 A12 Cc abar iA1) (c1,b1) /\
      d1 IN C.hom D1 E /\
      C.comp B1 D1 E d1 b1 = C.comp B1 B12 E ebar iB1 /\
      C.comp Cc D1 E d1 c1 = c
Proof
  rpt strip_tac >>
  qabbrev_tac `a1 = C.comp A1 A12 Cc abar iA1` >>
  `C.comp A1 A12 Cc abar iA1 = a1` by simp_tac bool_ss [Abbr `a1`] >>
  `a1 IN C.hom A1 Cc` by
    (qpat_assum `C.comp A1 A12 Cc abar iA1 = a1` (SUBST1_TAC o SYM) >>
     fagt_A_29_hom_tac) >>
  (* 7 *)
  first_x_assum (qspecl_then [`A1`,`B1`,`Cc`,`f1`,`a1`] mp_tac) >>
  impl_tac >- fagt_A_29_side_tac >>
  disch_then (qx_choosel_then [`D1`,`c1`,`b1`] assume_tac) >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  (* 8 *)
  fagt_A_29_use fagt_A_29_aux_19
    [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`E`,`iA1`,`iB1`,`f1`,`f12`,`abar`,
     `ebar`,`a1`,`c`] >> strip_tac >>
  fagt_A_29_use fagt_A_29_aux_6
    [`C`,`A1`,`B1`,`Cc`,`D1`,`f1`,`a1`,`c1`,`b1`,`E`,
     `C.comp B1 B12 E ebar iB1`,`c`] >>
  disch_then (qx_choose_then `d1` strip_assume_tac) >>
  qexistsl_tac [`D1`,`b1`,`c1`,`d1`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lem A.29 p342 l35 | deps: Def A.17, Def A.26, Claim A.27-c1, Def A.1 | proof: book *)
Theorem fagt_A_29:
  !(C : ('o,'m) cat).
    is_category C /\
    (!A B Cc f g. A IN C.obj /\ B IN C.obj /\ Cc IN C.obj /\
      f IN C.hom A B /\ g IN C.hom A Cc ==>
      ?D f' g'. is_pushout C (A,B,Cc,D) (f,g) (f',g')) /\
    (!A B. A IN C.obj /\ B IN C.obj ==>
      ?D iA iB. is_coproduct C (A,B,D) (iA,iB)) ==>
    ((!A1 A2 B1 B2 Cc D1 D2 E A12 B12
       iA1 iA2 iB1 iB2 a1 a2 f1 f2 b1 b2 c1 c2 d1 d2 c e1 e2 f12 abar ebar.
      is_coproduct C (A1,A2,A12) (iA1,iA2) /\
      is_coproduct C (B1,B2,B12) (iB1,iB2) /\
      f12 IN C.hom A12 B12 /\ abar IN C.hom A12 Cc /\
      ebar IN C.hom B12 E /\
      C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
      C.comp A2 A12 B12 f12 iA2 = C.comp A2 B2 B12 iB2 f2 /\
      C.comp A1 A12 Cc abar iA1 = a1 /\
      C.comp A2 A12 Cc abar iA2 = a2 /\
      C.comp B1 B12 E ebar iB1 = e1 /\
      C.comp B2 B12 E ebar iB2 = e2 /\
      is_pushout C (A1,B1,Cc,D1) (f1,a1) (c1,b1) /\
      is_pushout C (A2,B2,Cc,D2) (f2,a2) (c2,b2) /\
      is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1) /\
      e1 = C.comp B1 D1 E d1 b1 /\
      e2 = C.comp B2 D2 E d2 b2 /\
      c = C.comp Cc D1 E d1 c1 /\
      c = C.comp Cc D2 E d2 c2 ==>
      is_pushout C (A12,B12,Cc,E) (f12,abar) (c,ebar)) /\
     (!A1 A2 B1 B2 A12 B12 iA1 iA2 iB1 iB2 f1 f2 f12 Cc E
       abar ebar c.
      is_coproduct C (A1,A2,A12) (iA1,iA2) /\
      is_coproduct C (B1,B2,B12) (iB1,iB2) /\
      f1 IN C.hom A1 B1 /\ f2 IN C.hom A2 B2 /\
      f12 IN C.hom A12 B12 /\
      C.comp A1 A12 B12 f12 iA1 = C.comp A1 B1 B12 iB1 f1 /\
      C.comp A2 A12 B12 f12 iA2 = C.comp A2 B2 B12 iB2 f2 /\
      is_pushout C (A12,B12,Cc,E) (f12,abar) (c,ebar) ==>
      ?D1 D2 b1 b2 c1 c2 d1 d2.
        is_pushout C (A1,B1,Cc,D1)
          (f1, C.comp A1 A12 Cc abar iA1) (c1,b1) /\
        is_pushout C (A2,B2,Cc,D2)
          (f2, C.comp A2 A12 Cc abar iA2) (c2,b2) /\
        is_pushout C (Cc,D1,D2,E) (c1,c2) (d2,d1) /\
        C.comp B1 B12 E ebar iB1 = C.comp B1 D1 E d1 b1 /\
        C.comp B2 B12 E ebar iB2 = C.comp B2 D2 E d2 b2 /\
        c = C.comp Cc D1 E d1 c1 /\
        c = C.comp Cc D2 E d2 c2))
Proof
  gen_tac >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qspecl_then [`C`,`A1`,`A2`,`B1`,`B2`,`Cc`,`D1`,`D2`,`E`,`A12`,`B12`,
                   `iA1`,`iA2`,`iB1`,`iB2`,`a1`,`a2`,`f1`,`f2`,`b1`,`b2`,
                   `c1`,`c2`,`d1`,`d2`,`c`,`f12`,`abar`,`ebar`]
        mp_tac fagt_A_29_aux_21 >>
      impl_tac
      >- (rpt conj_tac >>
          TRY (first_assum ACCEPT_TAC) >>
          TRY (first_assum (ACCEPT_TAC o SYM)) >>
          metis_tac []) >>
      disch_then ACCEPT_TAC) >>
  rpt strip_tac >>
  drule fagt_A_29_aux_5 >> strip_tac >>
  imp_res_tac fagt_A_29_aux_7 >>
  fagt_A_29_use fagt_A_29_aux_23
    [`C`,`A1`,`A12`,`B1`,`B12`,`Cc`,`E`,`iA1`,`iB1`,`f1`,`f12`,`abar`,
     `ebar`,`c`] >>
  disch_then (qx_choosel_then [`D1`,`b1`,`c1`,`d1`] strip_assume_tac) >>
  fagt_A_29_use fagt_A_29_aux_23
    [`C`,`A2`,`A12`,`B2`,`B12`,`Cc`,`E`,`iA2`,`iB2`,`f2`,`f12`,`abar`,
     `ebar`,`c`] >>
  disch_then (qx_choosel_then [`D2`,`b2`,`c2`,`d2`] strip_assume_tac) >>
  qexistsl_tac [`D1`,`D2`,`b1`,`b2`,`c1`,`c2`,`d1`,`d2`] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (first_assum (ACCEPT_TAC o SYM)) >>
  qspecl_then [`C`,`A1`,`A2`,`B1`,`B2`,`Cc`,`D1`,`D2`,`E`,`A12`,`B12`,
               `iA1`,`iA2`,`iB1`,`iB2`,`C.comp A1 A12 Cc abar iA1`,
               `C.comp A2 A12 Cc abar iA2`,`f1`,`f2`,`b1`,`b2`,
               `c1`,`c2`,`d1`,`d2`,`c`,`f12`,`abar`,`ebar`]
    mp_tac fagt_A_29_aux_22 >>
  impl_tac
  >- (rpt conj_tac >>
      TRY REFL_TAC >>
      TRY (first_assum ACCEPT_TAC) >>
      first_assum (ACCEPT_TAC o SYM)) >>
  disch_then ACCEPT_TAC
QED
