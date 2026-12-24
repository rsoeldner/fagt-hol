Theory graph3_35c2e

Ancestors graph3_35c2d graph3_35c2c graph3_35c2b graph3_35c2a graph3_31u1 graph3_6u1 graph3_2 arithmetic relation

(* aux for 3.35-c2: the cycle S =setFlag=> A =setTurn2=> E =enter=> G =exit=> S *)
Theorem fagt_3_35_c2_aux_cycle:
  tgt_direct ME_TG ME_prods (sf_S,sf_tS) (c2_A,c2_tA) /\
  tgt_direct ME_TG ME_prods (c2_A,c2_tA) (c2_A,c2_tE) /\
  tgt_direct ME_TG ME_prods (c2_A,c2_tE) (c2_A,c2_tG) /\
  tgt_direct ME_TG ME_prods (c2_A,c2_tG) (sf_S,sf_tS)
Proof
  rw[tgt_direct_def, ME_prods_def, ME_setFlag_def, ME_setTurn1_def,
     ME_setTurn2_def, ME_enter_def, ME_exit_def] >>
  metis_tac[fagt_3_35_c2_aux_s1_step, fagt_3_35_c2_aux_s2_step,
            fagt_3_35_c2_aux_s3_step, fagt_3_35_c2_aux_s4_step]
QED

(* aux for 3.35-c2: the infinite sequence that runs round the cycle *)
Definition c2_seq_def:
  c2_seq (n:num) =
    if n MOD 4 = 0 then (sf_S,sf_tS) else
    if n MOD 4 = 1 then (c2_A,c2_tA) else
    if n MOD 4 = 2 then (c2_A,c2_tE) else (c2_A,c2_tG)
End

(* aux for 3.35-c2: part (a), an infinite typed transformation sequence from S *)
Theorem fagt_3_35_c2_aux_inf:
  c2_seq 0 = (sf_S,sf_tS) /\
  !n. tgt_direct ME_TG ME_prods (c2_seq n) (c2_seq (SUC n))
Proof
  conj_tac >- simp[c2_seq_def] >>
  gen_tac >>
  `n MOD 4 < 4` by simp[] >>
  `SUC n MOD 4 = SUC (n MOD 4) MOD 4` by simp[SUC_MOD] >>
  `n MOD 4 = 0 \/ n MOD 4 = 1 \/ n MOD 4 = 2 \/ n MOD 4 = 3` by decide_tac >>
  simp[c2_seq_def, fagt_3_35_c2_aux_cycle]
QED

(* aux for 3.35-c2: part (a), MutualExclusion is not terminating (Def 3.31-u1) *)
Theorem fagt_3_35_c2_aux_nonterm:
  ~tgts_terminating ME_TG ME_prods
Proof
  rw[fagt_3_31_u1_typed_def] >> qexists_tac `c2_seq` >>
  simp[fagt_3_35_c2_aux_inf]
QED

(* aux for 3.35-c2: parts (b), (c) on derivable graphs follow from "S is derivable from every derivable graph" *)
Theorem fagt_3_35_c2_aux_red:
  (!XX. tgt_star ME_TG ME_prods (sf_S,sf_tS) XX ==>
        tgt_star ME_TG ME_prods XX (sf_S,sf_tS)) ==>
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_star ME_TG ME_prods XX HH1 /\ tgt_star ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY) /\
  (!XX HH1 HH2.
     tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
     tgt_direct ME_TG ME_prods XX HH1 /\ tgt_direct ME_TG ME_prods XX HH2 ==>
     ?YY. tgt_star ME_TG ME_prods HH1 YY /\ tgt_star ME_TG ME_prods HH2 YY)
Proof
  strip_tac >>
  `!XX HH. tgt_star ME_TG ME_prods (sf_S,sf_tS) XX /\
           tgt_star ME_TG ME_prods XX HH ==>
           tgt_star ME_TG ME_prods HH (sf_S,sf_tS)` by
    (rpt strip_tac >> first_x_assum irule >>
     fs[tgt_star_def] >> metis_tac[RTC_RTC]) >>
  `!XX HH. tgt_direct ME_TG ME_prods XX HH ==> tgt_star ME_TG ME_prods XX HH` by
    (rw[tgt_star_def] >> irule RTC_SINGLE >> simp[]) >>
  metis_tac[]
QED
