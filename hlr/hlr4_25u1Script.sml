Theory hlr4_25u1

Ancestors hlr4_24u1 hlr4_21u1 algB_14 algB_7 algB_1 catA_4 graph2_1 pred_set

(* aux for 4.25-u1: an AHL net; sp = (sig,eqns,vars), alg the SP-algebra A *)
Datatype:
  ahlnet = <| sig    : ('o,'s) alg_sig ;
              eqns   : (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set ;
              vars   : 's -> 'v set ;
              places : 'p set ;
              trans  : 't set ;
              pre    : 't -> ('o,'s,'v) sigma_term # 'p -> num ;
              post   : 't -> ('o,'s,'v) sigma_term # 'p -> num ;
              cond   : 't -> (('s -> 'v set) # ('o,'s,'v) sigma_term # ('o,'s,'v) sigma_term) set ;
              typ    : 'p -> 's ;
              alg    : ('a,'o,'s) alg |>
End

(* aux for 4.25-u1: T_SIG(X) (x) P, pairs of a place and a term of its type *)
Definition tp_set_def:
  tp_set N = {(tm,p) | p IN N.places /\ tm IN fagt_B_13 N.sig N.vars (N.typ p)}
End

(* aux for 4.25-u1: A satisfies every equation of E under every assignment *)
Definition spec_alg_def:
  spec_alg SIG E A <=>
    is_alg SIG A /\
    !X L R asg. (X,L,R) IN E /\ (!s x. x IN X s ==> asg s x IN A.carrier s) ==>
                ext_asg A asg L = ext_asg A asg R
End

(* Def 4.25-u1 p95 l42 | deps: Def 4.24-u1, Def 4.21-u1, Def B.15 | proof: book *)
Definition fagt_4_25_u1_def:
  wf_ahlnet N <=>
    is_spec (N.sig, N.eqns) /\
    (!s. s NOTIN N.sig.sorts ==> N.vars s = EMPTY) /\
    (!s1 s2. s1 <> s2 ==> DISJOINT (N.vars s1) (N.vars s2)) /\
    (!p. p IN N.places ==> N.typ p IN N.sig.sorts) /\
    (!tr. tr IN N.trans ==>
          fcm_multiset (tp_set N) (N.pre tr) /\
          fcm_multiset (tp_set N) (N.post tr) /\
          FINITE (N.cond tr) /\
          (!e. e IN N.cond tr ==> FST e = N.vars /\ is_eqn N.sig e)) /\
    spec_alg N.sig N.eqns N.alg
End

(* aux for 4.25-u1: id (x) f_P on T_SIG(X) (x) P *)
Definition tp_map_def:
  tp_map (f : ('p1,'p2,'t1,'t2) ptmor) = \(tm,p). (tm, f.fP p)
End

(* Def 4.25-u1 p96 l1 | deps: Def 4.24-u1, Def 4.21-u1, Def B.15 | proof: book *)
Definition fagt_4_25_u1_mor_def:
  is_ahlmor N1 N2 (f : ('p1,'p2,'t1,'t2) ptmor) <=>
    N2.sig = N1.sig /\ N2.eqns = N1.eqns /\ N2.vars = N1.vars /\ N2.alg = N1.alg /\
    (!p. p IN N1.places ==> f.fP p IN N2.places /\ N2.typ (f.fP p) = N1.typ p) /\
    (!tr. tr IN N1.trans ==>
          f.fT tr IN N2.trans /\ N2.cond (f.fT tr) = N1.cond tr /\
          N2.pre (f.fT tr) = ms_push (tp_set N1) (tp_map f) (N1.pre tr) /\
          N2.post (f.fT tr) = ms_push (tp_set N1) (tp_map f) (N1.post tr)) /\
    (!p. p NOTIN N1.places ==> f.fP p = ARB) /\
    (!tr. tr NOTIN N1.trans ==> f.fT tr = ARB)
End

(* Def 4.25-u1 p96 l8 | deps: Def 4.24-u1, Def 4.21-u1, Def B.15 | proof: book *)
Definition fagt_4_25_u1_inj_def:
  inj_ahlmor N1 N2 (f : ('p1,'p2,'t1,'t2) ptmor) <=>
    is_ahlmor N1 N2 f /\
    (!p1 p2. p1 IN N1.places /\ p2 IN N1.places /\ f.fP p1 = f.fP p2 ==> p1 = p2) /\
    (!t1 t2. t1 IN N1.trans /\ t2 IN N1.trans /\ f.fT t1 = f.fT t2 ==> t1 = t2)
End

(* aux for 4.25-u1: identity morphism of an AHL net *)
Definition ahlmor_id_def:
  ahlmor_id N = <| fP := restrict N.places (\p. p) ; fT := restrict N.trans (\t. t) |>
End

(* aux for 4.25-u1: composition of AHL net morphisms *)
Definition ahlmor_comp_def:
  ahlmor_comp N1 (g : ('p,'p,'t,'t) ptmor) f =
    <| fP := restrict N1.places (\p. g.fP (f.fP p)) ;
       fT := restrict N1.trans (\t. g.fT (f.fT t)) |>
End

(* Def 4.25-u1 p96 l1 | deps: Def 4.24-u1, Def 4.21-u1, Def B.15 | proof: book *)
Definition fagt_4_25_u1_cat_def:
  AHLNets SP A =
    <| obj := {N |
                 wf_ahlnet N /\ (N.sig, N.eqns, N.vars) = SP /\ N.alg = A} ;
       hom := \N1 N2. {f | is_ahlmor N1 N2 f} ;
       id := \N. ahlmor_id N ;
       comp := \N1 N2 N3 g f. ahlmor_comp N1 g f |>
End

(* aux for 4.25-u1: M, the injective morphisms of the tagged category (difference 10) *)
Definition ahlnets_M_def:
  ahlnets_M =
    {h | ?N1 N2 f. h = (N1,(f,N2)) /\ wf_ahlnet N1 /\ wf_ahlnet N2 /\
                   inj_ahlmor N1 N2 f}
End

(* aux for 4.25-u1: pushing a multiset along a map fixing its base set changes nothing *)
Theorem fagt_4_25_u1_aux_0:
  !A f w. fcm_multiset A w /\ (!x. x IN A ==> f x = x) ==> ms_push A f w = w
Proof
  rw[ms_push_def, FUN_EQ_THM] >>
  `{a | a IN A /\ w a <> 0 /\ f a = x} = if x IN A /\ w x <> 0 then {x} else {}`
    by (rw[EXTENSION] >> metis_tac[]) >>
  rw[SUM_IMAGE_SING, SUM_IMAGE_THM] >> fs[fcm_multiset_def] >> metis_tac[]
QED

(* aux for 4.25-u1: the identity is an injective AHL net morphism *)
Theorem fagt_4_25_u1_aux_1:
  !N. wf_ahlnet N ==> inj_ahlmor N N (ahlmor_id N)
Proof
  rw[fagt_4_25_u1_inj_def, fagt_4_25_u1_mor_def, ahlmor_id_def, restrict_def] >>
  fs[fagt_4_25_u1_def] >> res_tac >>
  rpt strip_tac >>
  TRY (irule EQ_SYM >> irule fagt_4_25_u1_aux_0 >>
       simp[tp_set_def, tp_map_def, pairTheory.FORALL_PROD] >> NO_TAC) >>
  metis_tac[]
QED
