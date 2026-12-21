Theory hlr7_16

Ancestors hlr7_6 hlr7_10 hlr6_29u1 catA_1b relation

(* aux for 7.16 *)
Definition lp_pc_def:
  lp_pc (C : ('o,'m) cat) K R X r x =
    @t. is_pushout_complement C K R (FST t) X r x
          (FST (SND t)) (SND (SND t))
End

(* aux for 7.16 *)
Definition lp_pc_ex_def:
  lp_pc_ex C K R X r x <=>
    ?Z m g. is_pushout_complement C K R Z X r x m g
End

(* aux for 7.16 *)
Definition lp_pc_Z_def:
  lp_pc_Z C K R X r x = FST (lp_pc C K R X r x)
End

(* aux for 7.16 *)
Definition lp_pc_m_def:
  lp_pc_m C K R X r x = FST (SND (lp_pc C K R X r x))
End

(* aux for 7.16 *)
Definition lp_pc_g_def:
  lp_pc_g C K R X r x = SND (SND (lp_pc C K R X r x))
End

(* aux for 7.16 *)
Definition lp_po2_def:
  lp_po2 C K L Z l m =
    @t. is_pushout C (K,L,Z,FST t) (l,m)
          (FST (SND t), SND (SND t))
End

(* aux for 7.16 *)
Definition lp_po2_Y_def:
  lp_po2_Y C K L Z l m = FST (lp_po2 C K L Z l m)
End

(* aux for 7.16 *)
Definition lp_po2_lstar_def:
  lp_po2_lstar C K L Z l m = FST (SND (lp_po2 C K L Z l m))
End

(* aux for 7.16 *)
Definition lp_po2_y_def:
  lp_po2_y C K L Z l m = SND (SND (lp_po2 C K L Z l m))
End

(* aux for 7.16 *)
Definition lp_ipc_def:
  lp_ipc C Z X Ci rstar xi =
    @t. is_pushout_complement C Z X (FST t) Ci rstar xi
          (FST (SND t)) (SND (SND t))
End

(* aux for 7.16 *)
Definition lp_ipc_ex_def:
  lp_ipc_ex C Z X Ci rstar xi <=>
    ?Zi zi ziC. is_pushout_complement C Z X Zi Ci rstar xi zi ziC
End

(* aux for 7.16 *)
Definition lp_ipc_Zi_def:
  lp_ipc_Zi C Z X Ci rstar xi = FST (lp_ipc C Z X Ci rstar xi)
End

(* aux for 7.16 *)
Definition lp_ipc_zi_def:
  lp_ipc_zi C Z X Ci rstar xi =
    FST (SND (lp_ipc C Z X Ci rstar xi))
End

(* aux for 7.16 *)
Definition lp_po4_def:
  lp_po4 C Z Y Zi lstar zi =
    @t. is_pushout C (Z,Y,Zi,FST t) (lstar,zi)
          (FST (SND t), SND (SND t))
End

(* aux for 7.16 *)
Definition lp_po4_D_def:
  lp_po4_D C Z Y Zi lstar zi = FST (lp_po4 C Z Y Zi lstar zi)
End

(* aux for 7.16 *)
Definition lp_po4_yi_def:
  lp_po4_yi C Z Y Zi lstar zi =
    SND (SND (lp_po4 C Z Y Zi lstar zi))
End

(* aux for 7.16 *)
Definition lp_rel_def:
  lp_rel = inv_image acon_sub (\(C,M,Mp,L,K,R,l,r,c). c)
End

(* aux for 7.16 *)
Theorem lp_rel_wf:
  WF lp_rel
Proof
  rw[lp_rel_def] >> irule relationTheory.WF_inv_image >> rw[acon_sub_wf]
QED

(* Def 7.16 p160 l31 | deps: Def 7.6, Def 7.8, Fact 7.9, Def 7.10, Def 5.1, Def A.17, Def A.20, Thm 4.26, Def 4.9, Def 4.13, Assum 6.29-u1 | proof: book *)
Definition fagt_7_16_def:
  (lp_acon (C : ('o,'m) cat) M Mp L K R l r acon_true = acon_true) /\
  (lp_acon C M Mp L K R l r (acon_atom I X x Cf xif) =
     if ~lp_pc_ex C K R X r x then acon_true
     else
       let Z = lp_pc_Z C K R X r x in
       let m = lp_pc_m C K R X r x in
       let rstar = lp_pc_g C K R X r x in
       let Y = lp_po2_Y C K L Z l m in
       let lstar = lp_po2_lstar C K L Z l m in
       let y = lp_po2_y C K L Z l m in
       let Iset = {i | i IN I /\ lp_ipc_ex C Z X (Cf i) rstar (xif i)} in
       acon_atom Iset Y y
         (\i. if i IN Iset then
                lp_po4_D C Z Y
                  (lp_ipc_Zi C Z X (Cf i) rstar (xif i))
                  lstar (lp_ipc_zi C Z X (Cf i) rstar (xif i))
              else ARB)
         (\i. if i IN Iset then
                lp_po4_yi C Z Y
                  (lp_ipc_Zi C Z X (Cf i) rstar (xif i))
                  lstar (lp_ipc_zi C Z X (Cf i) rstar (xif i))
              else ARB)) /\
  (lp_acon C M Mp L K R l r (acon_neg c) =
     acon_neg (lp_acon C M Mp L K R l r c)) /\
  (lp_acon C M Mp L K R l r (acon_conj I k) =
     acon_conj I (\i. lp_acon C M Mp L K R l r (k i))) /\
  (lp_acon C M Mp L K R l r (acon_disj I k) =
     acon_disj I (\i. lp_acon C M Mp L K R l r (k i)))
Termination
  WF_REL_TAC `lp_rel` >>
  rw[lp_rel_wf, lp_rel_def, relationTheory.inv_image_thm,
     acon_sub_def] >> metis_tac[]
End
