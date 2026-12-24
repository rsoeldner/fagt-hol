Theory agraph9_13c2

Ancestors agraph9_13c1 agraph9_12 agraph9_11 agraph9_2 agraph9_1 agraph4_11c8 agraph4_11c5 hlr4_13 hlr4_4 agraph8_10 agraph8_8 catA_1

(* aux for 9.13-c2: the pushout complement map f is in M, as pushouts along M keep M *)
Theorem fagt_9_13_c2_aux_fM:
  !(SIG : ('o,'s) alg_sig) Sd (TG : ('eea,'eg,'ena,'s,'vg) egraph) Kt Lt D G lt k f mt.
    INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
    INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\ INFINITE univ(:'s) /\
    lt IN atg_M SIG Sd TG /\
    is_pushout (AGraphs_ATG SIG Sd TG) (Kt,Lt,D,G) (lt,k) (f,mt) ==>
    f IN atg_M SIG Sd TG
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category (AGraphs_ATG SIG Sd TG) (atg_M SIG Sd TG)` by
    metis_tac[fagt_9_11_aux_weak] >>
  qpat_x_assum `is_weak_adhesive_hlr_category _ _`
    (assume_tac o el 7 o CONJUNCTS o REWRITE_RULE [fagt_4_13_def]) >>
  first_x_assum (qspecl_then [`Kt`,`Lt`,`D`,`G`,`lt`,`k`,`f`,`mt`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> simp[]
QED
