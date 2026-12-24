Theory graph3_37

Ancestors graph2_1 graph2_2 graph3_1 graph3_2 graph3_36u1

(* aux for 3.37: G => H by a production of layer k, injective match m, m |= NACs *)
Definition g337_step_def:
  g337_step TG P pl NACp k (G,tG) (H,tH) <=>
    ?L tL K tK R tR l r m D tD kk f n g.
      ((L,tL),(K,tK),(R,tR),l,r) IN P /\
      pl ((L,tL),(K,tK),(R,tR),l,r) = k /\
      tdpo_step TG L tL K tK R tR l r G tG m D tD kk f H tH n g /\
      gmor_inj L G m /\
      !N tN x. (N,tN,x) IN NACp ((L,tL),(K,tK),(R,tR),l,r) ==>
        ~(?q. gmor_inj N G q /\ is_typed_gmor TG N tN G tG q /\
              gmor_comp L q x = m)
End

(* aux for 3.37: an infinite layer-ordered sequence of steps from G0 *)
Definition g337_inf_seq_def:
  g337_inf_seq TG P pl NACp k0 G0 seq lay <=>
    seq 0 = G0 /\
    (!k. k < lay 0 ==> !H. ~g337_step TG P pl NACp k G0 H) /\
    (!i. g337_step TG P pl NACp (lay i) (seq i) (seq (SUC i)) /\
         lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\
         !k. lay i <= k /\ k < lay (SUC i) ==>
             !H. ~g337_step TG P pl NACp k (seq (SUC i)) H)
End

(* Thm 3.37 p63 l26 | deps: Def 3.36-u1, Def 3.4, Def 3.47, Def 12.15, Thm 12.26 | proof: book *)
Theorem fagt_3_37:
  !TG P S tS pl k0 NACp cl dl del.
    fagt_3_36_u1 (TG,P,S,tS) pl k0 NACp cl dl del ==>
    ~?seq lay. g337_inf_seq TG P pl NACp k0 (S,tS) seq lay
Proof
  cheat
QED
