Theory hlr6_27c1

Ancestors hlr6_26 hlr6_27c2 hlr6_27c3 hlr6_27c4 hlr6_27c5

(* Claim 6.27-c1 p145 l46 | deps: Def 6.26, Ex 6.21, Claim 6.27-c2, Claim 6.27-c3, Claim 6.27-c4, Claim 6.27-c5 | proof: book *)
Theorem fagt_6_27_c1:
  is_pullback Graphs (e6_s1,e57_L2,e6_s1,e57_L2)
    (e57_incl e6_s1,e57_incl e57_L2)
    (e57_incl e6_s1,e57_incl e6_s1) /\
  derived_span Graphs e57_M [] e57_R2 e57_R2 e57_R2
    (e57_incl e57_R2) (e57_incl e57_R2) /\
  derived_span Graphs e57_M [e627_addV_i;e627_addE]
    e6_s1 e6_s1 e57_R2 (e57_incl e6_s1) (e57_incl e6_s1) /\
  e57_incl e6_s1 IN Graphs.hom e6_s1 e57_R2 /\
  e57_incl e6_s1 IN Graphs.hom e6_s1 e6_s1 /\
  Graphs.comp e6_s1 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e6_s1) /\
  Graphs.comp e6_s1 e6_s1 e6_s1 (e57_incl e6_s1) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e6_s1 e6_s1 (e57_incl e6_s1) (e57_incl e6_s1) /\
  Graphs.comp e6_s1 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e6_s1) =
    Graphs.comp e6_s1 e6_s1 e57_R2 (e57_incl e6_s1) (e57_incl e6_s1) /\
  is_pullback Graphs (e511_L3,e57_L2,e511_L3,e57_L2)
    (e57_incl e511_L3,e57_incl e57_L2)
    (e57_incl e511_L3,e57_incl e511_L3) /\
  derived_span Graphs e57_M [e627_addV_ii;e627_addE]
    e511_L3 e511_L3 e57_R2 (e57_incl e511_L3) (e57_incl e511_L3) /\
  e57_incl e511_L3 IN Graphs.hom e511_L3 e57_R2 /\
  e57_incl e511_L3 IN Graphs.hom e511_L3 e511_L3 /\
  Graphs.comp e511_L3 e57_L2 e57_R2 (e57_incl e57_L2) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e511_L3) /\
  Graphs.comp e511_L3 e511_L3 e511_L3 (e57_incl e511_L3) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e511_L3 e511_L3 (e57_incl e511_L3) (e57_incl e511_L3) /\
  Graphs.comp e511_L3 e57_R2 e57_R2 (e57_incl e57_R2) (e57_incl e511_L3) =
    Graphs.comp e511_L3 e511_L3 e57_R2 (e57_incl e511_L3) (e57_incl e511_L3) /\
  critical_pair
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3 e511_K3 e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_L3
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    (e57_incl e511_L3) e511_K3 (e57_incl e511_K3) (e57_incl e511_K3)
    e511_K3 (e57_incl e511_K3) (e57_incl e511_K3) /\
  (?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [] e511_K3 N3 K' v3 w3 /\
    derived_span Graphs e57_M [] e511_K3 N4 K' v4 w4 /\
    is_pullback Graphs (N,e511_K3,e511_K3,e511_L3)
      (e57_incl e511_K3,e57_incl e511_K3) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e511_K3 e511_K3 (e57_incl e511_K3) z1 =
      Graphs.comp N N3 e511_K3 v3 z3 /\
    Graphs.comp N e511_K3 e511_K3 (e57_incl e511_K3) z2 =
      Graphs.comp N N4 e511_K3 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4) /\
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4) /\
  (?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [] e57_K4 N3 K' v3 w3 /\
    derived_span Graphs e57_M [] e57_K4 N4 K' v4 w4 /\
    is_pullback Graphs (N,e57_K4,e57_K4,e57_L4)
      (e57_incl e57_K4,e57_incl e57_K4) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z1 =
      Graphs.comp N N3 e57_K4 v3 z3 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z2 =
      Graphs.comp N N4 e57_K4 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4) /\
  critical_pair
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4 e57_K4 e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_L4
    (e57_incl e57_L4) e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e57_K4 (e57_incl e57_K4) (e57_incl e57_K4)
    e6_swap e6_e1 e6_k4_to_e1 (e57_incl e6_e1) e6_e1
    e6_k4_to_e1 (e57_incl e6_e1) /\
  (?K' N3 N4 v3 w3 v4 w4 N z1 z2 z3 z4.
    K' IN Graphs.obj /\
    derived_span Graphs e57_M [e627_addE_p1] e57_K4 N3 K' v3 w3 /\
    derived_span Graphs e57_M [e627_addE_p2] e6_e1 N4 K' v4 w4 /\
    is_pullback Graphs (N,e57_K4,e6_e1,e57_L4)
      (e57_incl e6_e1,e57_incl e57_K4) (z1,z2) /\
    z3 IN Graphs.hom N N3 /\ z4 IN Graphs.hom N N4 /\
    Graphs.comp N e57_K4 e57_K4 (e57_incl e57_K4) z1 =
      Graphs.comp N N3 e57_K4 v3 z3 /\
    Graphs.comp N e6_e1 e6_e1 (e57_incl e6_e1) z2 =
      Graphs.comp N N4 e6_e1 v4 z4 /\
    Graphs.comp N N3 K' w3 z3 =
      Graphs.comp N N4 K' w4 z4)
Proof
  rw[fagt_6_27_c2, fagt_6_27_c3, fagt_6_27_c4, fagt_6_27_c5]
QED
