Theory agraph11_12d

Ancestors agraph11_12b agraph11_12t agraph11_12u1 agraph8_6 agraph8_4 agraph8_1 catA_43c1 catA_4 catA_3 catA_1 algB_9 algB_8 algB_7 algB_1 graph2_2 pred_set pair list

(* aux for 11.12: the objects of ComCat_Id *)
Theorem fagt_11_12_aux_30:
  !(SIG : ('o,'s) alg_sig) Sd (G : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D : ('a,'o,'s) alg) op.
    (G,D,op) IN (ComCat_Id SIG Sd).obj <=>
    wf_egraph G /\ is_alg SIG D /\
    G.VD = {(s,x) | s IN Sd /\ x IN D.carrier s} /\
    op = (\i:num. if i = 1 then (\p. if p IN G.VD then p else ARB) else ARB)
Proof
  rpt gen_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_obj_def,
       fagt_11_12_u1_comma_def, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  eq_tac >> strip_tac >> gvs[]
  >- (simp[FUN_EQ_THM] >> rw[] >> gvs[] >> first_x_assum (qspec_then `i` mp_tac) >> simp[])
  >> rw[]
QED

(* aux for 11.12: the morphisms of ComCat_Id *)
Theorem fagt_11_12_aux_31:
  !(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
     (D1 : ('a,'o,'s) alg) op1 G2 D2 op2 fa fb.
    (G1,D1,op1) IN (ComCat_Id SIG Sd).obj /\ (G2,D2,op2) IN (ComCat_Id SIG Sd).obj ==>
    ((fa,fb) IN (ComCat_Id SIG Sd).hom (G1,D1,op1) (G2,D2,op2) <=>
     is_egmor G1 G2 fa /\ is_hom SIG D1 D2 fb /\
     (!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) = (s, fb s x)))
Proof
  rpt gen_tac >> simp[fagt_11_12_aux_30] >> strip_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_43_c1_aux_hom, fagt_A_43_c1_aux_obj,
       fagt_11_12_u1_V1_def, fagt_11_12_u1_V2_def, fagt_8_3_def, fagt_B_9_def,
       Sets_def] >>
  Cases_on `is_egmor G1 G2 fa` >> simp[] >>
  Cases_on `is_hom SIG D1 D2 fb` >> simp[] >>
  simp[FUN_EQ_THM, FORALL_PROD] >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==> fa.fVD (s,x) IN G2.VD` by
    (rpt strip_tac >> fs[fagt_8_1_egmor_def]) >>
  `!s x. s IN Sd /\ x IN D1.carrier s ==>
         ?s' x'. fa.fVD (s,x) = (s',x') /\ s' IN Sd /\ x' IN D2.carrier s'` by
    (rpt strip_tac >> res_tac >> gvs[]) >>
  simp[] >> eq_tac >> rpt strip_tac >> rw[] >> gvs[] >>
  TRY (first_x_assum (qspecl_then [`s`,`x`] mp_tac) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

(* aux for 11.12: composition and identities of ComCat_Id *)
Theorem fagt_11_12_aux_32:
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1 Y Z ga gb fa fb.
     (ComCat_Id SIG Sd).comp (G1,D1,op1) Y Z (ga,gb) (fa,fb) =
     (egmor_comp G1 ga fa,
      (\s x. if x IN D1.carrier s then gb s (fb s x) else ARB))) /\
  (!(SIG : ('o,'s) alg_sig) Sd (G1 : ('eea,'eg,'ena,'s # 'a,'vg) egraph)
      (D1 : ('a,'o,'s) alg) op1.
     (ComCat_Id SIG Sd).id (G1,D1,op1) =
     (egmor_id G1, (\s x. if x IN D1.carrier s then x else ARB)))
Proof
  conj_tac >> rpt gen_tac >>
  simp[fagt_11_12_u1_def, fagt_11_12_u1_comma_def,
       fagt_A_41_def, fagt_8_3_def, fagt_B_9_def]
QED

(* aux for 11.12: an algebra carried along sortwise injective maps *)
Theorem fagt_11_12_aux_33:
  !(SIG : ('o,'s) alg_sig) (D : ('a,'o,'s) alg) (k : 's -> 'a -> 'a) kinv.
    wf_sig SIG /\ is_alg SIG D /\
    (!s x. x IN D.carrier s ==> kinv s (k s x) = x) ==>
    ?(D' : ('a,'o,'s) alg) h h'.
      is_alg SIG D' /\ (!s. D'.carrier s = IMAGE (k s) (D.carrier s)) /\
      is_hom SIG D D' h /\ is_hom SIG D' D h' /\
      (!s x. x IN D.carrier s ==> h s x = k s x) /\
      (!s y. y IN D'.carrier s ==> h' s y = kinv s y)
Proof
  rpt strip_tac >>
  qabbrev_tac `D' = <| carrier := (\s. IMAGE (k s) (D.carrier s));
     opfn := (\op args.
       if ?w s. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
                !i. i < LENGTH w ==>
                    EL i args IN IMAGE (k (EL i w)) (D.carrier (EL i w))
       then k (SND (@ws. op IN SIG.ops ws))
              (D.opfn op (GENLIST (\i. kinv (EL i (FST (@ws. op IN SIG.ops ws)))
                                            (EL i args))
                                  (LENGTH (FST (@ws. op IN SIG.ops ws)))))
       else ARB) |> : ('a,'o,'s) alg` >>
  qexistsl_tac [`D'`, `\s x. if x IN D.carrier s then k s x else ARB`,
                `\s y. if y IN D'.carrier s then kinv s y else ARB`] >>
  `!s. D'.carrier s = IMAGE (k s) (D.carrier s)` by simp[Abbr `D'`] >>
  `!op w s. op IN SIG.ops (w,s) ==> (@ws. op IN SIG.ops ws) = (w,s)` by
    (rpt strip_tac >> irule SELECT_UNIQUE >> Cases >>
     fs[fagt_B_1_def, IN_DISJOINT] >> metis_tac[]) >>
  `!w s op args. op IN SIG.ops (w,s) /\ LENGTH args = LENGTH w /\
       (!i. i < LENGTH w ==> EL i args IN D'.carrier (EL i w)) ==>
       D'.opfn op args =
       k s (D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w))) /\
       D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w)) IN
         D.carrier s` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (simp[Abbr `D'`] >> res_tac >> simp[] >> rw[] >> gvs[] >> metis_tac[])
     >> fs[fagt_B_7_def] >> first_x_assum irule >> simp[] >>
     qexists_tac `w` >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!i. i < LENGTH w ==> _` drule >> strip_tac >> gvs[]) >>
  `is_alg SIG D'` by
    (simp[fagt_B_7_def] >> rpt conj_tac
     >- fs[fagt_B_7_def]
     >- (rpt strip_tac >> first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >>
         simp[] >> metis_tac[])
     >> rpt strip_tac >> simp[Abbr `D'`] >> rw[] >> gvs[] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (simp[fagt_B_8_def] >> rpt strip_tac >>
      `D.opfn op args IN D.carrier s` by (fs[fagt_B_7_def] >> metis_tac[]) >>
      simp[] >>
      first_x_assum (qspecl_then [`w`,`s`,`op`,
        `GENLIST (\i. if EL i args IN D.carrier (EL i w) then k (EL i w) (EL i args)
                      else ARB) (LENGTH w)`] mp_tac) >>
      simp[] >> disch_then kall_tac >>
      AP_TERM_TAC >> AP_TERM_TAC >> irule LIST_EQ >> simp[])
  >> simp[fagt_B_8_def] >> rpt conj_tac
  >- (rw[] >> gvs[])
  >- (rw[] >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`w`,`s`,`op`,`args`] mp_tac) >>
  impl_tac >- asm_simp_tac std_ss [IN_IMAGE] >> strip_tac >>
  qabbrev_tac `z = D.opfn op (GENLIST (\i. kinv (EL i w) (EL i args)) (LENGTH w))` >>
  `kinv s (k s z) = z` by metis_tac[] >>
  qpat_x_assum `D'.opfn _ _ = _` SUBST1_TAC >>
  IF_CASES_TAC >| [ALL_TAC, metis_tac[]] >>
  pop_assum kall_tac >> asm_rewrite_tac [] >> simp[Abbr `z`] >>
  AP_TERM_TAC >> irule LIST_EQ >> simp[] >> rw[] >> metis_tac[]
QED
