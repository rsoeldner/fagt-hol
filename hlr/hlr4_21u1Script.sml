Theory hlr4_21u1

Ancestors agraph11_11 catA_4 catA_1 graph2_1 pred_set

Datatype:
  ptnet = <| places : 'p set ;
             trans  : 't set ;
             pre    : 't -> 'p -> num ;
             post   : 't -> 'p -> num |>
End

Datatype:
  ptmor = <| fP : 'p1 -> 'p2 ; fT : 't1 -> 't2 |>
End

(* aux for 4.21-u1: f^(+) on multisets, the morphism part of Lem A.40's functor between two place types *)
Definition ms_push_def:
  ms_push (A : 'p1 set) (f : 'p1 -> 'p2) (w : 'p1 -> num) =
    \b. SUM_IMAGE w {a | a IN A /\ w a <> 0 /\ f a = b}
End

(* aux for 4.21-u1: on one place type ms_push is the functor of Lem A.40 *)
Theorem fagt_4_21_u1_aux_1:
  !A B f w. fcm_multiset A w ==> ms_push A f w = fagt_A_40_u1.fmor A B f w
Proof
  rw[ms_push_def, fagt_A_40_u1_def, FUN_EQ_THM] >> AP_THM_TAC >> AP_TERM_TAC >> rw[FUN_EQ_THM]
QED

(* Def 4.21-u1 p92 l6 | deps: Fact 4.21, Lem A.40 | proof: book *)
Definition fagt_4_21_u1_def:
  wf_ptnet (N : ('p, 't) ptnet) <=>
    (!tr. tr IN N.trans ==> fcm_multiset N.places (N.pre tr)) /\
    (!tr. tr IN N.trans ==> fcm_multiset N.places (N.post tr))
End

(* Def 4.21-u1 p92 l9 | deps: Fact 4.21, Lem A.40 | proof: book *)
Definition fagt_4_21_u1_ptmor_def:
  is_ptmor (N1 : ('p1, 't1) ptnet) (N2 : ('p2, 't2) ptnet)
           (f : ('p1, 'p2, 't1, 't2) ptmor) <=>
    (!p. p IN N1.places ==> f.fP p IN N2.places) /\
    (!tr. tr IN N1.trans ==> f.fT tr IN N2.trans) /\
    (!p. p NOTIN N1.places ==> f.fP p = ARB) /\
    (!tr. tr NOTIN N1.trans ==> f.fT tr = ARB) /\
    (!tr. tr IN N1.trans ==>
          N2.pre (f.fT tr) = ms_push N1.places f.fP (N1.pre tr)) /\
    (!tr. tr IN N1.trans ==>
          N2.post (f.fT tr) = ms_push N1.places f.fP (N1.post tr))
End

(* aux for 4.21-u1: identity morphism of a net *)
Definition ptmor_id_def:
  ptmor_id (N : ('p,'t) ptnet) =
    <| fP := restrict N.places (\p. p) ; fT := restrict N.trans (\t. t) |>
End

(* aux for 4.21-u1: composition of net morphisms *)
Definition ptmor_comp_def:
  ptmor_comp (N1 : ('p,'t) ptnet) (g : ('p,'p,'t,'t) ptmor) f =
    <| fP := restrict N1.places (\p. g.fP (f.fP p)) ;
       fT := restrict N1.trans (\t. g.fT (f.fT t)) |>
End

(* Def 4.21-u1 p92 l9 | deps: Fact 4.21, Lem A.40 | proof: book *)
Definition fagt_4_21_u1_cat_def:
  PTNets =
    <| obj := {N : ('p,'t) ptnet | wf_ptnet N} ;
       hom := \N1 N2. {f | is_ptmor N1 N2 f} ;
       id := \N. ptmor_id N ;
       comp := \N1 N2 N3 g f. ptmor_comp N1 g f |>
End

(* Def 4.21-u1 p92 l12 | deps: Fact 4.21, Lem A.40 | proof: book *)
Definition fagt_4_21_u1_inj_def:
  inj_ptmor (N1 : ('p1, 't1) ptnet) (N2 : ('p2, 't2) ptnet)
            (f : ('p1, 'p2, 't1, 't2) ptmor) <=>
    is_ptmor N1 N2 f /\
    (!p1 p2. p1 IN N1.places /\ p2 IN N1.places /\ f.fP p1 = f.fP p2 ==> p1 = p2) /\
    (!t1 t2. t1 IN N1.trans /\ t2 IN N1.trans /\ f.fT t1 = f.fT t2 ==> t1 = t2)
End

(* aux for 4.21-u1: M, the injective morphisms of the tagged category (difference 10) *)
Definition ptnets_M_def:
  ptnets_M =
    {h | ?N1 N2 f. h = (N1,(f,N2)) /\ wf_ptnet N1 /\ wf_ptnet N2 /\
                   inj_ptmor N1 N2 f}
End
