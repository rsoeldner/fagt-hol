Theory hlr4_22c2

Ancestors hlr4_23c1 hlr4_21b hlr4_21u1 catA_1b catA_1 graph2_2 graph2_1 pred_set

(* aux for 4.22-c2: the net with places X and no transitions *)
Definition pnet_def:
  pnet (X : 'p set) = (<| places := X; trans := {}; pre := (\t p. 0);
                          post := (\t p. 0) |> : ('p,'t) ptnet)
End

(* aux for 4.22-c2: a net morphism out of pnet with place map h *)
Definition pmor_def:
  pmor (h : 'p -> 'p) = (<| fP := h; fT := (\t. ARB) |> : ('p,'p,'t,'t) ptmor)
End

(* aux for 4.22-c2: pmor h is a net morphism out of pnet X when h is a function into Y *)
Theorem fagt_4_22_c2_aux_1:
  !X (N : ('p,'t) ptnet) h.
    h IN Sets.hom X N.places ==> is_ptmor (pnet X) N (pmor h) /\ wf_ptnet (pnet X : ('p,'t) ptnet)
Proof
  rw[Sets_def, fagt_4_21_u1_ptmor_def, pnet_def, pmor_def, fagt_4_21_u1_def]
QED

(* aux for 4.22-c2: composing with pmor *)
Theorem fagt_4_22_c2_aux_2:
  !X (f : ('p,'p,'t,'t) ptmor) h.
    ptmor_comp (pnet X : ('p,'t) ptnet) f (pmor h) =
    <| fP := restrict X (\p. f.fP (h p)); fT := (\t. ARB) |>
Proof
  rw[ptmor_comp_def, pnet_def, pmor_def, restrict_def, FUN_EQ_THM]
QED

(* aux for 4.22-c2: a net morphism out of pnet X is pmor of its place map *)
Theorem fagt_4_22_c2_aux_3:
  !X (N : ('p,'t) ptnet) x. is_ptmor (pnet X) N x ==> x = pmor x.fP
Proof
  rw[fagt_4_21_u1_ptmor_def, pnet_def, pmor_def] >>
  simp[fetch "hlr4_21u1" "ptmor_component_equality", FUN_EQ_THM]
QED

(* aux for 4.22-c2: the place part of a composite out of pnet *)
Theorem fagt_4_22_c2_aux_5:
  !X (A : ('p,'t) ptnet) (B : ('p,'t) ptnet) (f' : ('p,'p,'t,'t) ptmor) x h.
    ptmor_comp (pnet X : ('p,'t) ptnet) f' x = pmor h ==>
    Sets.comp X A.places B.places f'.fP x.fP = h
Proof
  rpt strip_tac >>
  `(ptmor_comp (pnet X : ('p,'t) ptnet) f' x).fP = (pmor h : ('p,'p,'t,'t) ptmor).fP`
    by asm_rewrite_tac[] >>
  pop_assum mp_tac >>
  simp_tac (srw_ss()) [ptmor_comp_def, pmor_def, pnet_def, Sets_def, restrict_def]
QED

(* aux for 4.22-c2: the P-projection preserves pullbacks *)
Theorem fagt_4_22_c2_aux_4:
  !(A : ('p,'t) ptnet) B C D f g f' g'.
     is_pullback PTNets (A,B,C,D) (f,g) (f',g') ==>
     is_pullback Sets (A.places,B.places,C.places,D.places)
       (f.fP,g.fP) (f'.fP,g'.fP)
Proof
  rpt gen_tac >> simp[fagt_A_22_def, fagt_4_21_aux_51] >> strip_tac >>
  `!N1 N2 (m : ('p,'p,'t,'t) ptmor). is_ptmor N1 N2 m ==> m.fP IN Sets.hom N1.places N2.places`
    by simp[Sets_def, fagt_4_21_u1_ptmor_def] >>
  rpt conj_tac >> TRY (simp[Sets_def] >> NO_TAC) >> TRY (res_tac >> NO_TAC)
  >- (`(ptmor_comp A g f').fP = (ptmor_comp A f g').fP` by asm_rewrite_tac[] >>
      pop_assum mp_tac >> rewrite_tac[ptmor_comp_def] >>
      simp_tac (srw_ss()) [Sets_def, restrict_def]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`pnet X`,`pmor h`,`pmor k`] mp_tac) >>
  impl_tac
  >- (imp_res_tac fagt_4_22_c2_aux_1 >> simp[fagt_4_22_c2_aux_2] >>
      qpat_x_assum `Sets.comp _ _ _ _ _ = _` mp_tac >>
      simp[Sets_def, restrict_def]) >>
  simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  `x = pmor x.fP` by metis_tac[fagt_4_22_c2_aux_3] >>
  conj_tac
  >- (qexists_tac `x.fP` >> rpt conj_tac
      >- (`(pnet X : ('p,'t) ptnet).places = X` by simp[pnet_def] >>
          metis_tac[])
      >> metis_tac[fagt_4_22_c2_aux_5]) >>
  rpt strip_tac >>
  `!y. y IN Sets.hom X A.places /\ Sets.comp X A.places B.places f'.fP y = h /\
       Sets.comp X A.places C.places g'.fP y = k ==> pmor y = x` by
    (rpt strip_tac >> first_x_assum irule >>
     imp_res_tac fagt_4_22_c2_aux_1 >> simp[fagt_4_22_c2_aux_2] >>
     rpt (qpat_x_assum `Sets.comp _ _ _ _ _ = _` mp_tac) >>
     simp[pmor_def, Sets_def, restrict_def]) >>
  `pmor x' = x /\ pmor x'' = x` by metis_tac[] >>
  `(pmor x' : ('p,'p,'t,'t) ptmor).fP = (pmor x'' : ('p,'p,'t,'t) ptmor).fP`
    by metis_tac[] >>
  pop_assum mp_tac >> simp_tac (srw_ss()) [pmor_def]
QED

(* Claim 4.22-c2 p93 l6 | deps: Claim 4.22-c1, Fact 4.21, Claim 4.23-c1 | proof: own *)
Theorem fagt_4_22_c2:
  (!(A : ('p,'t) ptnet) B C D f g f' g'.
     is_pullback PTNets (A,B,C,D) (f,g) (f',g') ==>
     is_pullback Sets (A.places,B.places,C.places,D.places)
       (f.fP,g.fP) (f'.fP,g'.fP)) /\
  ~(!(A : (pl423,tr423) ptnet) B C D f g f' g'.
     is_pullback PTNets (A,B,C,D) (f,g) (f',g') ==>
     is_pullback Sets (A.trans,B.trans,C.trans,D.trans)
       (f.fT,g.fT) (f'.fT,g'.fT))
Proof
  conj_tac >- ACCEPT_TAC fagt_4_22_c2_aux_4 >>
  metis_tac[fagt_4_23_c1]
QED
