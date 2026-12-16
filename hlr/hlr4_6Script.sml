Theory hlr4_6

Ancestors pred_set list

Datatype:
  hgraph = <| V : 'v set ;
              E : 'e set ;
              s : 'e -> 'v list ;
              t : 'e -> 'v list |>
End

Datatype:
  hmor = <| fV : 'v1 -> 'v2 ; fE : 'e1 -> 'e2 |>
End

(* Def 4.17-u1 p90 l19 | deps: Fact 4.17 | proof: book *)
Definition fagt_4_17_u1_def:
  wf_hgraph (G : ('v, 'e) hgraph) <=>
    (!e. e IN G.E ==> set (G.s e) SUBSET G.V) /\
    (!e. e IN G.E ==> set (G.t e) SUBSET G.V)
End

Definition fagt_4_17_u1_hmor_def:
  is_hmor (G1 : ('v1, 'e1) hgraph) (G2 : ('v2, 'e2) hgraph)
          (f : ('v1, 'v2, 'e1, 'e2) hmor) <=>
    (!v. v IN G1.V ==> f.fV v IN G2.V) /\
    (!e. e IN G1.E ==> f.fE e IN G2.E) /\
    (!v. v NOTIN G1.V ==> f.fV v = ARB) /\
    (!e. e NOTIN G1.E ==> f.fE e = ARB) /\
    (!e. e IN G1.E ==> MAP f.fV (G1.s e) = G2.s (f.fE e)) /\
    (!e. e IN G1.E ==> MAP f.fV (G1.t e) = G2.t (f.fE e))
End

Definition fagt_4_17_u1_inj_def:
  inj_hmor (G1 : ('v1, 'e1) hgraph) (G2 : ('v2, 'e2) hgraph)
           (f : ('v1, 'v2, 'e1, 'e2) hmor) <=>
    is_hmor G1 G2 f /\
    (!v1 v2. v1 IN G1.V /\ v2 IN G1.V /\ f.fV v1 = f.fV v2 ==> v1 = v2) /\
    (!e1 e2. e1 IN G1.E /\ e2 IN G1.E /\ f.fE e1 = f.fE e2 ==> e1 = e2)
End


Datatype:
  enet = <| places : 'p set ;
             trans  : 't set ;
             pre    : 't -> 'p set ;
             post   : 't -> 'p set |>
End

Datatype:
  enmor = <| fP : 'p1 -> 'p2 ; fT : 't1 -> 't2 |>
End

(* Def 4.20-u1 p91 l29 | deps: Fact 4.20 | proof: book *)
Definition fagt_4_20_u1_def:
  wf_enet (N : ('p, 't) enet) <=>
    (!tr. tr IN N.trans ==> N.pre tr SUBSET N.places) /\
    (!tr. tr IN N.trans ==> N.post tr SUBSET N.places)
End

Definition fagt_4_20_u1_enmor_def:
  is_enmor (N1 : ('p1, 't1) enet) (N2 : ('p2, 't2) enet)
           (f : ('p1, 'p2, 't1, 't2) enmor) <=>
    (!p. p IN N1.places ==> f.fP p IN N2.places) /\
    (!tr. tr IN N1.trans ==> f.fT tr IN N2.trans) /\
    (!p. p NOTIN N1.places ==> f.fP p = ARB) /\
    (!tr. tr NOTIN N1.trans ==> f.fT tr = ARB) /\
    (!tr. tr IN N1.trans ==> IMAGE f.fP (N1.pre tr) = N2.pre (f.fT tr)) /\
    (!tr. tr IN N1.trans ==> IMAGE f.fP (N1.post tr) = N2.post (f.fT tr))
End

Definition fagt_4_20_u1_inj_def:
  inj_enmor (N1 : ('p1, 't1) enet) (N2 : ('p2, 't2) enet)
            (f : ('p1, 'p2, 't1, 't2) enmor) <=>
    is_enmor N1 N2 f /\
    (!p1 p2. p1 IN N1.places /\ p2 IN N1.places /\ f.fP p1 = f.fP p2 ==> p1 = p2) /\
    (!t1 t2. t1 IN N1.trans /\ t2 IN N1.trans /\ f.fT t1 = f.fT t2 ==> t1 = t2)
End
