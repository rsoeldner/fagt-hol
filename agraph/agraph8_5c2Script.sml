Theory agraph8_5c2

Ancestors algB_7 algB_1 pred_set list

Datatype:
  dsig_sort = DS_char | DS_string | DS_nat | DS_pDK
End

Datatype:
  dsig_op = DS_a | DS_next | DS_empty | DS_concat | DS_ladd | DS_first
          | DS_zero | DS_succ | DS_add | DS_mult
          | DS_in | DS_out | DS_inout | DS_return
End

Datatype:
  pdk = PK_in | PK_out | PK_inout | PK_return
End

Datatype:
  dsig_val = V_char num | V_string (num list) | V_nat num | V_pdk pdk
End

(* Ex 8.5 DSIG = CHAR+STRING+NAT+pDK, p173 l55 | deps: Def 8.1, Ex B.3, Ex B.10, Def B.7 | proof: book *)
Definition dsig_def:
  dsig =
    <| sorts := {DS_char; DS_string; DS_nat; DS_pDK};
       ops := \(w,s).
         if w = [] /\ s = DS_char then {DS_a}
         else if w = [DS_char] /\ s = DS_char then {DS_next}
         else if w = [] /\ s = DS_string then {DS_empty}
         else if w = [DS_string; DS_string] /\ s = DS_string then {DS_concat}
         else if w = [DS_char; DS_string] /\ s = DS_string then {DS_ladd}
         else if w = [DS_string] /\ s = DS_char then {DS_first}
         else if w = [] /\ s = DS_nat then {DS_zero}
         else if w = [DS_nat] /\ s = DS_nat then {DS_succ}
         else if w = [DS_nat; DS_nat] /\ s = DS_nat then {DS_add; DS_mult}
         else if w = [] /\ s = DS_pDK then {DS_in; DS_out; DS_inout; DS_return}
         else EMPTY |>
End

(* the data sorts S'_D of DSIG: all sorts except char *)
Definition dsig_SD_def:
  dsig_SD = {DS_string; DS_nat; DS_pDK}
End

Definition dsig_carrier_def:
  dsig_carrier = (\s. case s of
                         DS_char => {V_char n | n < 62n}
                       | DS_string => {V_string w | EVERY (\n. n < 62n) w}
                       | DS_nat => {V_nat n | T}
                       | DS_pDK => {V_pdk p | T})
End

Definition dsig_opfn_def:
  dsig_opfn op args =
         case (op, args) of
           (DS_a, []) => V_char 26
         | (DS_next, [V_char n]) => V_char ((n + 1) MOD 62)
         | (DS_empty, []) => V_string []
         | (DS_concat, [V_string s; V_string t]) => V_string (s ++ t)
         | (DS_ladd, [V_char x; V_string s]) => V_string (x :: s)
         | (DS_first, [V_string s]) =>
             (case s of [] => V_char 26 | x :: _ => V_char x)
         | (DS_zero, []) => V_nat 0
         | (DS_succ, [V_nat x]) => V_nat (x + 1)
         | (DS_add, [V_nat x; V_nat y]) => V_nat (x + y)
         | (DS_mult, [V_nat x; V_nat y]) => V_nat (x * y)
         | (DS_in, []) => V_pdk PK_in
         | (DS_out, []) => V_pdk PK_out
         | (DS_inout, []) => V_pdk PK_inout
         | (DS_return, []) => V_pdk PK_return
         | _ => ARB
End

(* characters are numbered 0..61 as in Ex B.10; strings are lists of such numbers *)
(* Constr 8.5-c2 p174 l8 | deps: Def B.7, Ex B.10 | proof: book *)
Definition fagt_8_5_c2_def:
  fagt_8_5_c2 =
    <| carrier := dsig_carrier ;
       opfn := (\op args.
         if (?w s. op IN dsig.ops (w, s) /\ LENGTH args = LENGTH w /\
                   (!i. i < LENGTH w ==> EL i args IN dsig_carrier (EL i w)))
         then dsig_opfn op args else ARB) |>
End

Theorem dsig_car[local]:
  (x IN fagt_8_5_c2.carrier DS_char <=> ?n. x = V_char n /\ n < 62) /\
  (x IN fagt_8_5_c2.carrier DS_string <=> ?w. x = V_string w /\ EVERY (\n. n < 62) w) /\
  (x IN fagt_8_5_c2.carrier DS_nat <=> ?n. x = V_nat n) /\
  (x IN fagt_8_5_c2.carrier DS_pDK <=> ?p. x = V_pdk p)
Proof
  simp[fagt_8_5_c2_def, dsig_carrier_def] >> metis_tac[]
QED

Theorem dsig_opfn_closed[local]:
  op IN dsig.ops (w,s) /\ LENGTH args = LENGTH w /\
  (!i. i < LENGTH w ==> EL i args IN dsig_carrier (EL i w)) ==>
  dsig_opfn op args IN dsig_carrier s
Proof
  Cases_on `op` >> simp[dsig_def] >> rw[] >> gvs[] >>
  fs[listTheory.LENGTH_EQ_NUM_compute] >>
  rpt (first_x_assum (fn th => if is_forall (concl th) then
         (mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) else NO_TAC)) >>
  simp[dsig_carrier_def] >> rpt strip_tac >> gvs[dsig_opfn_def] >>
  TRY (Cases_on `w` >> gvs[]) >> TRY (Cases_on `s'` >> gvs[]) >>
  TRY (Cases_on `h` >> gvs[dsig_carrier_def]) >>
  TRY (Cases_on `l` >> gvs[])
QED

(* Constr 8.5-c2 p174 l8 | deps: Def B.1, Def B.7 | proof: own *)
Theorem fagt_8_5_c2:
  wf_sig dsig /\ dsig_SD = {DS_string; DS_nat; DS_pDK} /\
  dsig_SD SUBSET dsig.sorts /\ is_alg dsig fagt_8_5_c2
Proof
  rpt conj_tac
  >- (simp[fagt_B_1_def] >> conj_tac
      >- (rpt gen_tac >> strip_tac >> simp[dsig_def] >> rw[] >>
          fs[pred_setTheory.SUBSET_DEF, dsig_def] >> rw[] >> fs[] >>
          Cases_on `s` >> fs[dsig_def] >>
          rpt (qpat_x_assum `_ = _` mp_tac) >> rw[] >>
          fs[] >> metis_tac[])
      >- (rpt gen_tac >> strip_tac >> simp[dsig_def] >> rw[] >> fs[]))
  >- (simp[dsig_SD_def])
  >- (simp[dsig_SD_def, dsig_def, pred_setTheory.SUBSET_DEF])
  >- (simp[fagt_B_7_def] >> rpt conj_tac
      >- (Cases >> simp[dsig_def])
      >- (rpt gen_tac >> strip_tac >>
          `fagt_8_5_c2.carrier = dsig_carrier` by simp[fagt_8_5_c2_def] >>
          fs[] >>
          `fagt_8_5_c2.opfn op args = dsig_opfn op args` by
            (simp[fagt_8_5_c2_def] >> rw[] >> metis_tac[]) >>
          pop_assum SUBST1_TAC >> simp[fagt_8_5_c2_def] >>
          irule dsig_opfn_closed >> metis_tac[])
      >- (rpt gen_tac >> strip_tac >>
          `fagt_8_5_c2.carrier = dsig_carrier` by simp[fagt_8_5_c2_def] >>
          fs[] >> simp[fagt_8_5_c2_def] >> rw[] >> metis_tac[]))
QED
