Theory agraph12_21

Ancestors agraph12_15 pred_set

(* aux for 12.21: an infinite layer-ordered transformation sequence G0 = seq 0 => seq 1 => ... *)
Definition f1221_inf_seq_def:
  f1221_inf_seq DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay <=>
    seq 0 = G0 /\
    (!k. k < lay 0 ==> !H. ~f1215_step DSIG Sd zc TG Mp P pl NACp k G0 H) /\
    (!i. f1215_step DSIG Sd zc TG Mp P pl NACp (lay i) (seq i) (seq (SUC i)) /\
         lay i <= lay (SUC i) /\ lay (SUC i) <= k0 /\
         !k. lay i <= k /\ k < lay (SUC i) ==>
             !H. ~f1215_step DSIG Sd zc TG Mp P pl NACp k (seq (SUC i)) H)
End

(* Def 12.21 p253 l44 | deps: Def 12.15, Def 9.4, Assum 12.14-u1 | proof: book *)
Definition fagt_12_21_def:
  layered_terminates ((DSIG,Sd,zc,TG,P),G0) Mp pl k0 NACp <=>
    ~?seq lay. f1221_inf_seq DSIG Sd zc TG Mp P pl NACp k0 G0 seq lay
End

(* aux for 12.21: a grammar without productions terminates *)
Theorem fagt_12_21_aux_empty:
  !DSIG Sd zc TG G0 Mp pl k0 NACp.
    layered_terminates ((DSIG,Sd,zc,TG,{}),G0) Mp pl k0 NACp
Proof
  rw[fagt_12_21_def, f1221_inf_seq_def, f1215_step_def]
QED
