Theory hlr4_12c1

Ancestors hlr4_23c2 hlr4_21u1 hlr4_24 hlr4_24a hlr5_12 hlr4_13 hlr4_4 agraph11_11 catA_1

(* aux for 4.12-c1: the Spec half, (tag Spec, injective) is not adhesive HLR, by Fact 4.24 *)
Theorem fagt_4_12_c1_aux_1:
  ~is_adhesive_hlr_category
     (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
     spec_injM
Proof
  strip_tac >> drule fagt_5_12_aux_adh_weak >>
  rewrite_tac[CONJUNCT2 fagt_4_24]
QED

(* Claim 4.12-c1 p87 l38 | deps: Def 4.9, Claim 4.23-c2, Fact 4.24 | proof: own *)
Theorem fagt_4_12_c1:
  ~is_adhesive_hlr_category
     (tag_cat (PTNets : ((pl423,pl423,tr423,tr423) ptmor, (pl423,tr423) ptnet) cat))
     ptnets_M /\
  ~is_adhesive_hlr_category
     (tag_cat (Spec : (('o,'o,'s,'s) sig_mor,
                       ('o,'s) alg_sig # (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set) cat))
     spec_injM
Proof
  rewrite_tac[fagt_4_12_c1_aux_1, fagt_4_23_c2]
QED
