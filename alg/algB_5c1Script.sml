Theory algB_5c1

Ancestors algB_1 pred_set list

Datatype:
  str_sort = STR_sort_char | STR_sort_string
End

Datatype:
  str_opn = STR_a | STR_next | STR_empty | STR_concat | STR_ladd | STR_first
End

(* Ex B.3 STRING signature, p354 l39 | deps: Def B.1 | proof: book *)
Definition string_sig_def:
  string_sig =
    <| sorts := {STR_sort_char; STR_sort_string};
       ops := \(w,s).
         if w = [] /\ s = STR_sort_char then {STR_a}
         else if w = [STR_sort_char] /\ s = STR_sort_char then {STR_next}
         else if w = [] /\ s = STR_sort_string then {STR_empty}
         else if w = [STR_sort_string; STR_sort_string] /\ s = STR_sort_string
           then {STR_concat}
         else if w = [STR_sort_char; STR_sort_string] /\ s = STR_sort_string
           then {STR_ladd}
         else if w = [STR_sort_string] /\ s = STR_sort_char then {STR_first}
         else EMPTY |>
End

Definition string_nat_hS_def:
  string_nat_hS (s : str_sort) = NAT_sort_nat
End

Definition string_nat_hOP_def:
  (string_nat_hOP STR_a = NAT_zero) /\
  (string_nat_hOP STR_empty = NAT_zero) /\
  (string_nat_hOP STR_next = NAT_succ) /\
  (string_nat_hOP STR_first = NAT_succ) /\
  (string_nat_hOP STR_concat = NAT_add) /\
  (string_nat_hOP STR_ladd = NAT_add)
End

(* Claim B.5-c1 p354 l39 | deps: Def B.1, Def B.4, Ex B.3 | proof: own *)
Theorem fagt_B_5_c1:
  is_sig_morph string_sig fagt_B_3_u1 string_nat_hS string_nat_hOP
Proof
  rw[fagt_B_4_def, string_nat_hS_def, string_sig_def, fagt_B_3_u1_def,
     fagt_B_1_ops_def]
  >- (Cases_on `s` >> fs[])
  >- (Cases_on `op` >> fs[string_nat_hOP_def] >>
      pop_assum mp_tac >> rw[] >> fs[string_nat_hS_def])
  >- (Cases_on `op`
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_a}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([],STR_sort_char)` mp_tac) >> simp[])
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_next}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([STR_sort_char],STR_sort_char)` mp_tac) >> simp[])
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_empty}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([],STR_sort_string)` mp_tac) >> simp[])
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_concat}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([STR_sort_string; STR_sort_string],STR_sort_string)` mp_tac) >> simp[])
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_ladd}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([STR_sort_char; STR_sort_string],STR_sort_string)` mp_tac) >> simp[])
      >- (qpat_x_assum `!s. _` (qspec_then `{STR_first}` strip_assume_tac) >>
          fs[] >> first_x_assum (qspec_then `([STR_sort_string],STR_sort_char)` mp_tac) >> simp[]))
QED
