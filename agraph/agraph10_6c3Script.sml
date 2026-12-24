Theory agraph10_6c3

Ancestors agraph10_7 agraph10_5u1 agraph10_5 agraph11_11 pred_set

(* Claim 10.6-c3 p212 l50 | deps: Def 10.5, Def 6.1, Fact 10.7 | proof: own *)
Theorem fagt_10_6_c3:
  !(SIG : ('o,'s) alg_sig) Sd zc TG (G : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tG
     (H : ('eea,'eg,'ena,'s,'vg) egraph # ('s,'o,'s) alg) tH
     (f : ('eea,'vg,'eea,'eg,'eg,'ena,'ena,'s,'s,'vg) egmor # ('s -> 's -> 's)) tB tC.
     INFINITE univ(:'vg) /\ INFINITE univ(:'eg) /\
     INFINITE univ(:'ena) /\ INFINITE univ(:'eea) /\
     is_typed_attr_gmor SIG Sd zc TG G tG H tH f /\
     tB = (AGraphs SIG Sd).comp (bc_boundary G H f) G (TG,final_alg_on zc SIG) tG (bc_b G H f) /\
     tC = (AGraphs SIG Sd).comp (bc_context G H f) H (TG,final_alg_on zc SIG) tH (bc_c G H f) ==>
     is_bc_diagram_typed SIG Sd zc TG G tG H tH f (bc_boundary G H f) (bc_context G H f)
       (bc_b G H f) (bc_g G H f) (bc_c G H f) /\
     is_initial_pushout (AGraphs_ATG SIG Sd zc TG) (agraphs_atg_M SIG Sd zc TG) (G,tG) (H,tH)
       ((G,tG),(f,(H,tH))) (bc_boundary G H f,tB) (bc_context G H f,tC)
       ((bc_boundary G H f,tB),(bc_b G H f,(G,tG)))
       ((bc_boundary G H f,tB),(bc_g G H f,(bc_context G H f,tC)))
       ((bc_context G H f,tC),(bc_c G H f,(H,tH)))
Proof
  rpt gen_tac >> strip_tac >> mp_tac fagt_10_7 >>
  rewrite_tac[fagt_11_11_aux_33] >> strip_tac >>
  first_x_assum (qspecl_then [`SIG`,`Sd`,`zc`,`TG`,`G`,`tG`,`H`,`tH`,`f`,`tB`,`tC`] mp_tac) >>
  asm_rewrite_tac[] >> simp[]
QED
