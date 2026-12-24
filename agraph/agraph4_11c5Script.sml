Theory agraph4_11c5

Ancestors agraph4_11c10 agraph4_11c9 agraph4_11c8 hlr4_4 agraph8_16 agraph8_14 agraph8_10 agraph8_7 pred_set

(* Claim 4.11-c5 p87 l31 | deps: Def 4.9, Claim 4.11-c8, Claim 4.11-c9, Claim 4.11-c10 | proof: own *)
Theorem fagt_4_11_c5:
  !(SIG : ('o,'s) alg_sig) Sd zc (TG : ('eea,'eg,'ena,'s,'vg) egraph).
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) ==>
    is_adhesive_hlr_category (AGraphs_ATG SIG Sd zc TG) (atg_M SIG Sd zc TG)
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[fagt_4_9_def] >>
  reverse (Cases_on `INJ zc SIG.sorts UNIV`)
  >- (`atg_M SIG Sd zc TG = {}` by
        simp[atg_M_def, EXTENSION, fagt_8_10_typed_def, fagt_8_7_mor_def, fagt_8_7_def,
             fagt_8_7_atg_def] >>
      simp[]) >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] strip_assume_tac fagt_4_11_c8 >>
  pop_assum mp_tac >> asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac fagt_4_11_c9 >>
  asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [`SIG`,`Sd`,`zc`,`TG`] mp_tac (REWRITE_RULE [fagt_8_16_aux_10] fagt_4_11_c10) >>
  asm_rewrite_tac[] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (first_x_assum irule >> asm_rewrite_tac[] >> NO_TAC) >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >> asm_rewrite_tac[] >>
  metis_tac[]
QED
