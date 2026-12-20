Theory hlr5_28c1

Ancestors hlr5_27 hlr4_26c13 hlr4_1 hlr4_4 hlr4_13 catA_1b catA_1 pred_set

(* aux for 5.28-c1 *)
Theorem fagt_5_28_c1_aux_vk_weakvk:
  !(C : ('o,'m) cat) M A B Cc D m f g n.
    is_van_kampen_square C A B Cc D m f g n ==>
    is_weak_vk_square C M A B Cc D m f g n
Proof
  rw[fagt_4_13_wvk_def, fagt_4_1_def] >> metis_tac[]
QED

(* aux for 5.28-c1 *)
Theorem fagt_5_28_c1_aux_adh_weak:
  !(C : ('o,'m) cat) M.
    is_adhesive_hlr_category C M ==> is_weak_adhesive_hlr_category C M
Proof
  rpt strip_tac >>
  qpat_x_assum `is_adhesive_hlr_category C M`
    (strip_assume_tac o REWRITE_RULE [fagt_4_9_def]) >>
  PURE_REWRITE_TAC [fagt_4_13_def] >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  metis_tac[fagt_5_28_c1_aux_vk_weakvk]
QED

(* Claim 5.28-c1 p123 l22 | deps: Def 5.27, Thm 4.26 | proof: book *)
Theorem fagt_5_28_c1:
  !(C : ('o,'m) cat) M Mp.
    is_category C /\
    (is_adhesive_hlr_category C M \/
     is_weak_adhesive_hlr_category C M) /\
    (!f. f IN Mp ==> f IN M) ==>
    has_M_Mprime_po_pb_decomp C M Mp
Proof
  rpt strip_tac >>
  `is_weak_adhesive_hlr_category C M`
    by metis_tac[fagt_5_28_c1_aux_adh_weak] >>
  fs[fagt_5_27_def] >>
  rpt gen_tac >> strip_tac >>
  `w IN M` by metis_tac[] >>
  qspecl_then [`C`,`M`,`A`,`B`,`Cc`,`D`,`E`,`F'`,
                `k`,`l`,`s`,`u`,`r`,`v`,`w`]
    mp_tac fagt_4_26_c13 >>
  impl_tac >- (rpt conj_tac >> fs[]) >>
  strip_tac >>
  fs[]
QED
