Theory hlr7_19c1a

Ancestors hlr7_18c1 hlr7_17c3 hlr7_16 hlr7_6 hlr6_5c1 hlr6_4 hlr4_13 catA_48c3 graph2_2b graph2_2 catA_1b catA_1 pred_set

(* aux for 7.19-c1: a pushout stays one when its apex is replaced by an isomorphic one *)
Theorem fagt_7_19_c1_aux_apex:
  !(C : ('o,'m) cat) A A' B Cc D f g f' g' j.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ iso C A' A j ==>
    is_pushout C (A',B,Cc,D) (C.comp A' A B f j, C.comp A' A Cc g j) (f',g')
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `A' IN C.obj /\ j IN C.hom A' A` by fs[fagt_A_9_def] >>
  fs[fagt_2_16_def] >> rpt strip_tac
  >- (`C.comp A' A D (C.comp A Cc D f' g) j = C.comp A' A D (C.comp A B D g' f) j`
        by asm_rewrite_tac[] >>
      rfs[])
  >> first_x_assum irule >> simp[] >>
  irule fagt_A_48_c3_aux_rcancel >> simp[] >> metis_tac[]
QED

(* aux for 7.19-c1: one direction of the transport of a one-branch atom along isos *)
Theorem fagt_7_19_c1_aux_atom_dir:
  !(C : ('o,'m) cat) Mp L Y Y' y y' dY dYi e ei G m i0 Cf Xf Cf' Xf'.
    is_category C /\ mprime_iso_closed C Mp /\
    Y' IN C.obj /\ Cf' i0 IN C.obj /\
    y' IN C.hom L Y' /\ Xf' i0 IN C.hom Y' (Cf' i0) /\
    dY IN C.hom Y Y' /\ dYi IN C.hom Y' Y /\
    e IN C.hom (Cf i0) (Cf' i0) /\ ei IN C.hom (Cf' i0) (Cf i0) /\
    C.comp Y Y' Y dYi dY = C.id Y /\ C.comp Y' Y Y' dY dYi = C.id Y' /\
    C.comp (Cf i0) (Cf' i0) (Cf i0) ei e = C.id (Cf i0) /\
    C.comp (Cf' i0) (Cf i0) (Cf' i0) e ei = C.id (Cf' i0) /\
    C.comp L Y Y' dY y = y' /\
    C.comp Y' (Cf' i0) (Cf i0) ei (Xf' i0) = C.comp Y' Y (Cf i0) (Xf i0) dYi /\
    acon_sat C Mp L G m (acon_atom {i0} Y y Cf Xf) ==>
    acon_sat C Mp L G m (acon_atom {i0} Y' y' Cf' Xf')
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  fs[fagt_7_6_def] >>
  `iso C Y Y' dY /\ iso C (Cf' i0) (Cf i0) ei` by (rw[fagt_A_9_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `C.comp Y Y' G p dY IN C.hom Y G /\ C.comp Y Y' G p dY IN Mp` by
    (fs[mprime_iso_closed_def] >> metis_tac[]) >>
  `C.comp L Y G (C.comp Y Y' G p dY) y = C.comp L Y' G p (C.comp L Y Y' dY y)` by
    metis_tac[] >>
  first_x_assum (qspec_then `C.comp Y Y' G p dY` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `C.comp (Cf' i0) (Cf i0) G q ei` >>
  `C.comp (Cf' i0) (Cf i0) G q ei IN C.hom (Cf' i0) G /\
   C.comp (Cf' i0) (Cf i0) G q ei IN Mp` by
    (fs[mprime_iso_closed_def] >> metis_tac[]) >>
  simp[] >>
  `C.comp Y' (Cf' i0) G (C.comp (Cf' i0) (Cf i0) G q ei) (Xf' i0) =
   C.comp Y' (Cf i0) G q (C.comp Y' (Cf' i0) (Cf i0) ei (Xf' i0))` by metis_tac[] >>
  `C.comp Y' Y G (C.comp Y (Cf i0) G q (Xf i0)) dYi =
   C.comp Y' (Cf i0) G q (C.comp Y' Y (Cf i0) (Xf i0) dYi)` by metis_tac[] >>
  `C.comp Y' Y G (C.comp Y Y' G p dY) dYi = C.comp Y' Y' G p (C.comp Y' Y Y' dY dYi)` by
    metis_tac[] >>
  metis_tac[]
QED

(* aux for 7.19-c1: a pushout stays one when its second leg is moved along an iso *)
Theorem fagt_7_19_c1_aux_side:
  !(C : ('o,'m) cat) A B Cc Cc0 D f g f' g' c g0.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ iso C Cc0 Cc c /\
    g0 IN C.hom A Cc0 /\ C.comp A Cc0 Cc c g0 = g ==>
    is_pushout C (A,B,Cc0,D) (f,g0) (C.comp Cc0 Cc D f' c, g')
Proof
  rpt strip_tac >> drule_all fagt_6_5_c1_aux_inv >> strip_tac >>
  `A IN C.obj /\ Cc IN C.obj /\ Cc0 IN C.obj /\ c IN C.hom Cc0 Cc` by
    fs[fagt_2_16_def, fagt_A_9_def] >>
  `C.comp A Cc Cc0 j g = g0` by
    (qpat_x_assum `_ = g` (SUBST1_TAC o SYM) >>
     `C.comp A Cc0 Cc0 (C.comp Cc0 Cc Cc0 j c) g0 = C.comp A Cc Cc0 j (C.comp A Cc0 Cc c g0)`
       by (irule fagt_7_18_c1_aux_assoc >> simp[]) >>
     pop_assum (SUBST1_TAC o SYM) >> asm_rewrite_tac[] >>
     irule fagt_7_18_c1_aux_idl >> simp[]) >>
  qspecl_then [`C`,`A`,`B`,`Cc`,`Cc0`,`D`,`f`,`g`,`f'`,`g'`,`j`,`c`] mp_tac
    fagt_7_18_c1_aux_po_cong >>
  asm_rewrite_tac[]
QED

(* aux for 7.19-c1: a pushout stays one when its first leg is moved along an iso *)
Theorem fagt_7_19_c1_aux_sideB:
  !(C : ('o,'m) cat) A B B0 Cc D f g f' g' b f0.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\ iso C B0 B b /\
    f0 IN C.hom A B0 /\ C.comp A B0 B b f0 = f ==>
    is_pushout C (A,B0,Cc,D) (f0,g) (f', C.comp B0 B D g' b)
Proof
  rpt strip_tac >> once_rewrite_tac[fagt_2_27_aux_6] >>
  qspecl_then [`C`,`A`,`Cc`,`B`,`B0`,`D`,`g`,`f`,`g'`,`f'`,`b`,`f0`] mp_tac
    fagt_7_19_c1_aux_side >>
  impl_tac >- fs[Once fagt_2_27_aux_6] >> rewrite_tac[]
QED

(* aux for 7.19-c1: a pushout transported to an isomorphic span *)
Theorem fagt_7_19_c1_aux_po_tr:
  !(C : ('o,'m) cat) A B Cc D A0 B0 Cc0 f g f' g' a b c f0 g0.
    is_category C /\ is_pushout C (A,B,Cc,D) (f,g) (f',g') /\
    iso C A0 A a /\ iso C B0 B b /\ iso C Cc0 Cc c /\
    f0 IN C.hom A0 B0 /\ g0 IN C.hom A0 Cc0 /\
    C.comp A0 B0 B b f0 = C.comp A0 A B f a /\
    C.comp A0 Cc0 Cc c g0 = C.comp A0 A Cc g a ==>
    is_pushout C (A0,B0,Cc0,D) (f0,g0) (C.comp Cc0 Cc D f' c, C.comp B0 B D g' b)
Proof
  rpt strip_tac >>
  drule_all fagt_7_19_c1_aux_apex >> strip_tac >>
  `A0 IN C.obj /\ B0 IN C.obj /\ B IN C.obj /\ Cc0 IN C.obj /\ Cc IN C.obj /\
   b IN C.hom B0 B /\ c IN C.hom Cc0 Cc` by fs[fagt_A_9_def] >>
  `C.comp A0 B0 B b f0 IN C.hom A0 B` by metis_tac[fagt_7_18_c1_aux_cmp] >>
  qspecl_then [`C`,`A0`,`B`,`Cc`,`Cc0`,`D`,`C.comp A0 B0 B b f0`,`C.comp A0 A Cc g a`,
               `f'`,`g'`,`c`,`g0`] mp_tac fagt_7_19_c1_aux_side >>
  impl_tac >- rfs[] >> strip_tac >>
  qspecl_then [`C`,`A0`,`B`,`B0`,`Cc0`,`D`,`C.comp A0 B0 B b f0`,`g0`,
               `C.comp Cc0 Cc D f' c`,`g'`,`b`,`f0`] mp_tac fagt_7_19_c1_aux_sideB >>
  impl_tac >- simp[] >> rewrite_tac[]
QED

(* aux for 7.19-c1: d o a = b with d invertible gives d^-1 o b = a *)
Theorem fagt_7_19_c1_aux_inv_l:
  !(C : ('o,'m) cat) X P P' a b d di.
    is_category C /\ X IN C.obj /\ P IN C.obj /\ P' IN C.obj /\
    a IN C.hom X P /\ d IN C.hom P P' /\ di IN C.hom P' P /\
    C.comp P P' P di d = C.id P /\ C.comp X P P' d a = b ==>
    C.comp X P' P di b = a
Proof
  rpt strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  BasicProvers.VAR_EQ_TAC >>
  `C.comp X P' P di (C.comp X P P' d a) = C.comp X P P (C.comp P P' P di d) a` by
    metis_tac[] >>
  metis_tac[]
QED

(* aux for 7.19-c1: b o d = a with d invertible gives a o d^-1 = b *)
Theorem fagt_7_19_c1_aux_inv_r:
  !(C : ('o,'m) cat) P P' Q a b d di.
    is_category C /\ Q IN C.obj /\ P IN C.obj /\ P' IN C.obj /\
    b IN C.hom P' Q /\ d IN C.hom P P' /\ di IN C.hom P' P /\
    C.comp P' P P' d di = C.id P' /\ C.comp P P' Q b d = a ==>
    C.comp P' P Q a di = b
Proof
  rpt strip_tac >> drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  BasicProvers.VAR_EQ_TAC >>
  `C.comp P' P Q (C.comp P P' Q b d) di = C.comp P' P' Q b (C.comp P' P P' d di)` by
    metis_tac[] >>
  metis_tac[]
QED

(* aux for 7.19-c1: L_p of a one-branch atom from given pushouts (1)-(4), up to the choices of Def 7.16 *)
Theorem fagt_7_19_c1_aux_lp:
  !(C : ('o,'m) cat) M Mp L K0 R l r X x Z m rs Y ls y Zi zi Ci ziC xi D zD yi
    (i0 : 'i) Cf Xf Cf' Xf'.
    is_category C /\ is_weak_adhesive_hlr_category C M /\ mprime_iso_closed C Mp /\
    r IN M /\
    is_pushout C (K0,R,Z,X) (r,m) (rs,x) /\
    is_pushout C (K0,L,Z,Y) (l,m) (ls,y) /\
    is_pushout C (Z,X,Zi,Ci) (rs,zi) (ziC,xi) /\
    is_pushout C (Z,Y,Zi,D) (ls,zi) (zD,yi) /\
    Cf i0 = Ci /\ Xf i0 = xi /\ Cf' i0 = D /\ Xf' i0 = yi ==>
    acon_equiv C Mp L (lp_acon C M Mp L K0 R l r (acon_atom {i0} X x Cf Xf))
      (acon_atom {i0} Y y Cf' Xf')
Proof
  rpt strip_tac >>
  drule_then strip_assume_tac fagt_7_18_c1_aux_laws >>
  `lp_pc_ex C K0 R X r x` by (rw[lp_pc_ex_def, fagt_A_20_def] >> metis_tac[]) >>
  drule fagt_7_17_c3_aux_pc >> strip_tac >>
  qabbrev_tac `Z1 = lp_pc_Z C K0 R X r x` >>
  qabbrev_tac `m1 = lp_pc_m C K0 R X r x` >>
  qabbrev_tac `g1 = lp_pc_g C K0 R X r x` >>
  `K0 IN C.obj /\ R IN C.obj /\ Z IN C.obj /\ X IN C.obj /\ Z1 IN C.obj /\ L IN C.obj /\
   Y IN C.obj /\ Zi IN C.obj /\ Ci IN C.obj /\ D IN C.obj /\
   r IN C.hom K0 R /\ m IN C.hom K0 Z /\ rs IN C.hom Z X /\ x IN C.hom R X /\
   m1 IN C.hom K0 Z1 /\ g1 IN C.hom Z1 X /\ l IN C.hom K0 L /\ ls IN C.hom Z Y /\
   y IN C.hom L Y /\ zi IN C.hom Z Zi /\ xi IN C.hom X Ci /\ yi IN C.hom Y D` by
    fs[fagt_2_16_def] >>
  (* the outer complement, up to iso *)
  qspecl_then [`C`,`M`,`K0`,`R`,`Z`,`Z1`,`X`,`r`,`m`,`x`,`rs`,`m1`,`g1`] mp_tac
    fagt_6_4_aux_unique >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
  disch_then (qx_choose_then `iz` strip_assume_tac) >>
  drule_all fagt_6_5_c1_aux_inv >> disch_then (qx_choose_then `jz` strip_assume_tac) >>
  `iz IN C.hom Z Z1` by fs[fagt_A_9_def] >>
  `C.comp K0 Z1 Z jz m1 = m` by (irule fagt_7_19_c1_aux_inv_l >> simp[] >> qexists_tac `iz` >> simp[]) >>
  `C.comp Z1 Z X rs jz = g1` by (irule fagt_7_19_c1_aux_inv_r >> simp[] >> qexists_tac `iz` >> simp[]) >>
  (* pushout (2) over Z1 *)
  `is_pushout C (K0,L,Z1,Y) (l,m1) (C.comp Z1 Z Y ls jz,y)` by
    (qspecl_then [`C`,`K0`,`L`,`Z`,`Z1`,`Y`,`l`,`m`,`ls`,`y`,`jz`,`m1`] mp_tac
       fagt_7_19_c1_aux_side >> simp[]) >>
  qabbrev_tac `Y1 = lp_po2_Y C K0 L Z1 l m1` >>
  qabbrev_tac `ls1 = lp_po2_lstar C K0 L Z1 l m1` >>
  qabbrev_tac `y1 = lp_po2_y C K0 L Z1 l m1` >>
  `is_pushout C (K0,L,Z1,Y1) (l,m1) (ls1,y1)` by
    (qspecl_then [`C`,`K0`,`L`,`Z1`,`l`,`m1`] mp_tac fagt_7_17_c3_aux_po >>
     impl_tac >- metis_tac[] >> simp[Abbr`Y1`,Abbr`ls1`,Abbr`y1`]) >>
  qspecl_then [`C`,`K0`,`L`,`Z1`,`Y`,`Y1`,`l`,`m1`,`C.comp Z1 Z Y ls jz`,`y`,`ls1`,`y1`]
    mp_tac fagt_2_20_aux_3 >> simp[] >>
  disch_then (qx_choose_then `dY` strip_assume_tac) >>
  drule_all fagt_6_5_c1_aux_inv >> disch_then (qx_choose_then `dYi` strip_assume_tac) >>
  `dY IN C.hom Y Y1 /\ Y1 IN C.obj /\ y1 IN C.hom L Y1 /\ ls1 IN C.hom Z1 Y1` by
    fs[fagt_A_9_def, fagt_2_16_def] >>
  (* the inner complement over Z1 *)
  `g1 IN M` by
    (qpat_x_assum `is_weak_adhesive_hlr_category C M` mp_tac >>
     rewrite_tac[fagt_4_13_def] >> strip_tac >>
     first_x_assum (qspecl_then [`K0`,`R`,`Z1`,`X`,`r`,`m1`,`g1`,`x`] mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `C.comp Z1 Z Zi zi jz IN C.hom Z1 Zi` by metis_tac[] >>
  `is_pushout C (Z1,X,Zi,Ci) (g1,C.comp Z1 Z Zi zi jz) (ziC,xi)` by
    (qspecl_then [`C`,`Z`,`Z1`,`X`,`Zi`,`Ci`,`rs`,`zi`,`ziC`,`xi`,`jz`] mp_tac
       fagt_7_19_c1_aux_apex >> simp[]) >>
  `lp_ipc_ex C Z1 X Ci g1 xi` by (rw[lp_ipc_ex_def, fagt_A_20_def] >> metis_tac[]) >>
  drule fagt_7_17_c3_aux_ipcpo >> disch_then (qx_choose_then `ziC1` assume_tac) >>
  qabbrev_tac `Zi1 = lp_ipc_Zi C Z1 X Ci g1 xi` >>
  qabbrev_tac `zi1 = lp_ipc_zi C Z1 X Ci g1 xi` >>
  `Zi1 IN C.obj /\ zi1 IN C.hom Z1 Zi1 /\ ziC1 IN C.hom Zi1 Ci /\ ziC IN C.hom Zi Ci` by
    fs[fagt_2_16_def] >>
  qspecl_then [`C`,`M`,`Z1`,`X`,`Zi`,`Zi1`,`Ci`,`g1`,`C.comp Z1 Z Zi zi jz`,`xi`,`ziC`,
               `zi1`,`ziC1`] mp_tac fagt_6_4_aux_unique >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  drule_all fagt_6_5_c1_aux_inv >> disch_then (qx_choose_then `ui` strip_assume_tac) >>
  `u IN C.hom Zi Zi1` by fs[fagt_A_9_def] >>
  `C.comp Z1 Zi1 Zi ui zi1 = C.comp Z1 Z Zi zi jz` by
    (irule fagt_7_19_c1_aux_inv_l >> simp[] >> qexists_tac `u` >> simp[]) >>
  `C.comp Z1 Y1 Y dYi ls1 = C.comp Z1 Z Y ls jz` by
    (irule fagt_7_19_c1_aux_inv_l >> simp[] >> qexists_tac `dY` >> simp[] >>
     metis_tac[]) >>
  (* pushout (4) over Z1 *)
  `is_pushout C (Z1,Y1,Zi1,D) (ls1,zi1)
     (C.comp Zi1 Zi D zD ui, C.comp Y1 Y D yi dYi)` by
    (irule fagt_7_19_c1_aux_po_tr >> simp[] >> qexistsl_tac [`Z`,`jz`,`ls`,`zi`] >> simp[]) >>
  qabbrev_tac `D1 = lp_po4_D C Z1 Y1 Zi1 ls1 zi1` >>
  qabbrev_tac `yi1 = lp_po4_yi C Z1 Y1 Zi1 ls1 zi1` >>
  `?a4. is_pushout C (Z1,Y1,Zi1,D1) (ls1,zi1) (a4,yi1)` by
    (qspecl_then [`C`,`Z1`,`Y1`,`Zi1`,`ls1`,`zi1`] mp_tac fagt_7_17_c3_aux_po >>
     impl_tac >- metis_tac[] >> simp[Abbr`D1`,Abbr`yi1`]) >>
  qspecl_then [`C`,`Z1`,`Y1`,`Zi1`,`D`,`D1`,`ls1`,`zi1`,`C.comp Zi1 Zi D zD ui`,
               `C.comp Y1 Y D yi dYi`,`a4`,`yi1`] mp_tac fagt_2_20_aux_3 >> simp[] >>
  disch_then (qx_choose_then `e` strip_assume_tac) >>
  drule_all fagt_6_5_c1_aux_inv >> disch_then (qx_choose_then `ei` strip_assume_tac) >>
  `e IN C.hom D D1 /\ D1 IN C.obj /\ yi1 IN C.hom Y1 D1` by fs[fagt_A_9_def, fagt_2_16_def] >>
  (* the computed condition *)
  `{i | i IN {i0} /\ lp_ipc_ex C Z1 X (Cf i) g1 (Xf i)} = {i0}` by
    (rw[EXTENSION] >> eq_tac >> rw[] >> rfs[]) >>
  `lp_acon C M Mp L K0 R l r (acon_atom {i0} X x Cf Xf) =
   acon_atom {i0} Y1 y1 (\i. if i IN {i0} then D1 else ARB)
     (\i. if i IN {i0} then yi1 else ARB)` by
    (rfs[fagt_7_16_def, LET_THM] >>
     simp[FUN_EQ_THM] >> rw[] >> rfs[Abbr`Y1`, Abbr`y1`, Abbr`D1`, Abbr`yi1`, Abbr`Zi1`, Abbr`zi1`,
          Abbr`ls1`]) >>
  pop_assum SUBST1_TAC >>
  `C.comp L Y1 Y dYi y1 = y` by
    (irule fagt_7_19_c1_aux_inv_l >> simp[] >> qexists_tac `dY` >> simp[]) >>
  `C.comp Y Y1 D1 yi1 dY = C.comp Y D D1 e yi` by
    (`C.comp Y1 Y D yi dYi IN C.hom Y1 D` by metis_tac[] >>
     `C.comp Y1 D D1 e (C.comp Y1 Y D yi dYi) = yi1` by metis_tac[] >>
     `C.comp Y Y1 D1 (C.comp Y1 D D1 e (C.comp Y1 Y D yi dYi)) dY =
      C.comp Y D D1 e (C.comp Y Y1 D (C.comp Y1 Y D yi dYi) dY)` by metis_tac[] >>
     `C.comp Y Y1 D (C.comp Y1 Y D yi dYi) dY = C.comp Y Y D yi (C.comp Y Y1 Y dYi dY)` by
       metis_tac[] >>
     `C.comp Y Y D yi (C.id Y) = yi` by metis_tac[] >>
     metis_tac[]) >>
  `C.comp Y1 D1 D ei yi1 = C.comp Y1 Y D yi dYi` by
    (irule fagt_7_19_c1_aux_inv_l >> simp[] >> qexists_tac `e` >> simp[] >> metis_tac[]) >>
  rw[acon_equiv_def] >> eq_tac >> strip_tac
  >- (irule fagt_7_19_c1_aux_atom_dir >> simp[] >>
      qexistsl_tac [`(\i. if i = i0 then D1 else ARB)`,`(\i. if i = i0 then C.comp Y1 (Cf' i0) D1 e (C.comp Y1 Y (Cf' i0) (Xf' i0) dYi) else ARB)`,
                    `Y1`,`dYi`,`dY`,`ei`,`e`,`y1`] >> simp[IN_SING] >> metis_tac[])
  >> irule fagt_7_19_c1_aux_atom_dir >> simp[] >>
  qexistsl_tac [`Cf'`,`Xf'`,`Y`,`dY`,`dYi`,`e`,`ei`,`C.comp L Y1 Y dYi y1`] >> simp[IN_SING] >> metis_tac[]
QED
