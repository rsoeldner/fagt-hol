Theory hlr7_11

Ancestors hlr7_2 hlr7_6 catA_1 relation

(* aux for 7.11 *)
Definition acc_po_def:
  acc_po (C : ('o,'m) cat) P Cc a S p =
    @r. is_pushout C (P,S,Cc,FST r) (p,a)
          (SND (SND r), FST (SND r))
End

(* aux for 7.11 *)
Definition acc_po_T_def:
  acc_po_T C P Cc a S p = FST (acc_po C P Cc a S p)
End

(* aux for 7.11 *)
Definition acc_po_t_def:
  acc_po_t C P Cc a S p = FST (SND (acc_po C P Cc a S p))
End

(* aux for 7.11 *)
Definition acc_po_q_def:
  acc_po_q C P Cc a S p = SND (SND (acc_po C P Cc a S p))
End

(* aux for 7.11 *)
Definition acc_gluings_def:
  acc_gluings (C : ('o,'m) cat) Mp R P =
    {g | ?S s p. g = (S,s,p) /\
         R IN C.obj /\ P IN C.obj /\ S IN C.obj /\
         s IN C.hom R S /\ p IN C.hom P S /\ p IN Mp /\
         jointly_epi C R P S s p}
End

(* aux for 7.11 *)
Definition acc_quotients_def:
  acc_quotients (C : ('o,'m) cat) Mp S Cc Tobj t q =
    {z | ?Uobj u. z = (Uobj,u,u) /\
         Uobj IN C.obj /\ u IN C.hom Tobj Uobj /\ epi C Tobj Uobj u /\
         C.comp S Tobj Uobj u t IN Mp /\ C.comp Cc Tobj Uobj u q IN Mp}
End

(* aux for 7.11 *)
Definition acc_con_rel_def:
  acc_con_rel = inv_image con_sub (\(C,M,Mp,R,c). c)
End

(* aux for 7.11 *)
Theorem acc_con_rel_wf:
  WF acc_con_rel
Proof
  rw[acc_con_rel_def] >> irule relationTheory.WF_inv_image >> rw[con_sub_wf]
QED

(* Def 7.11 p156 l46 | deps: Def 7.2, Def 7.6, Def 7.8, Fact 7.9, Def A.16, Def A.12, Def A.17, Def 4.9, Def 4.13, Assum 6.29-u1 | proof: book *)
Definition fagt_7_11_def:
  (acc_of_con (C : ('o,'m) cat) M Mp R con_true = acon_true) /\
  (acc_of_con C M Mp R (con_atom P Cc a) =
     acon_conj (IMAGE INR (acc_gluings C Mp R P))
       (\idx. case idx of
          INL i => ARB
        | INR g =>
            if g IN acc_gluings C Mp R P then
              acon_atom
                (IMAGE INR
                  (acc_quotients C Mp (FST g) Cc
                    (acc_po_T C P Cc a (FST g) (SND (SND g)))
                    (acc_po_t C P Cc a (FST g) (SND (SND g)))
                    (acc_po_q C P Cc a (FST g) (SND (SND g)))))
                (FST g) (FST (SND g))
                (\j. case j of
                   INL i => ARB
                 | INR h =>
                     if h IN acc_quotients C Mp (FST g) Cc
                         (acc_po_T C P Cc a (FST g) (SND (SND g)))
                         (acc_po_t C P Cc a (FST g) (SND (SND g)))
                         (acc_po_q C P Cc a (FST g) (SND (SND g)))
                     then FST h else ARB)
                (\j. case j of
                   INL i => ARB
                 | INR h =>
                     if h IN acc_quotients C Mp (FST g) Cc
                         (acc_po_T C P Cc a (FST g) (SND (SND g)))
                         (acc_po_t C P Cc a (FST g) (SND (SND g)))
                         (acc_po_q C P Cc a (FST g) (SND (SND g)))
                     then
                       C.comp (FST g)
                         (acc_po_T C P Cc a (FST g) (SND (SND g)))
                         (FST h) (FST (SND h))
                         (acc_po_t C P Cc a (FST g) (SND (SND g)))
                     else ARB)
            else ARB)) /\
  (acc_of_con C M Mp R (con_neg c) =
     acon_neg (acc_of_con C M Mp R c)) /\
  (acc_of_con C M Mp R (con_conj k) =
     acon_conj (IMAGE INL UNIV)
       (\idx. case idx of
          INL i => acc_of_con C M Mp R (k i)
        | INR g => ARB)) /\
  (acc_of_con C M Mp R (con_disj k) =
     acon_disj (IMAGE INL UNIV)
       (\idx. case idx of
          INL i => acc_of_con C M Mp R (k i)
        | INR g => ARB))
Termination
  WF_REL_TAC `acc_con_rel` >>
  rw[acc_con_rel_wf, acc_con_rel_def, relationTheory.inv_image_thm,
     con_sub_def] >> metis_tac[]
End
