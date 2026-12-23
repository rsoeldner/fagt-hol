Theory agraph10_5

Ancestors agraph8_10 agraph8_8 agraph8_7 agraph8_6 agraph8_4 catA_1b catA_1 graph2_2 pred_set

(* Def 10.5(1) p210 l41 | deps: Def 8.4, Def 8.6, Def 8.10, Def 6.1 | proof: book *)
Definition fagt_10_5_def:
  is_bc_diagram SIG Sd G H f B Cc b g c <=>
    G IN (AGraphs SIG Sd).obj /\ H IN (AGraphs SIG Sd).obj /\
    B IN (AGraphs SIG Sd).obj /\ Cc IN (AGraphs SIG Sd).obj /\
    f IN (AGraphs SIG Sd).hom G H /\
    b IN (AGraphs SIG Sd).hom B G /\ g IN (AGraphs SIG Sd).hom B Cc /\
    c IN (AGraphs SIG Sd).hom Cc H /\
    is_M_attr_mor SIG Sd B G b /\ is_M_attr_mor SIG Sd Cc H c /\
    (AGraphs SIG Sd).comp B G H f b = (AGraphs SIG Sd).comp B Cc H c g /\
    is_pushout (AGraphs SIG Sd) (B,G,Cc,H) (b,g) (c,f)
End

(* Def 10.5(2) p211 l1 | deps: Def 10.5(1), Def 8.7, Def 8.8, Def 8.10 | proof: book *)
Definition fagt_10_5_typed_def:
  is_bc_diagram_typed SIG Sd zc TG G tG H tH f B Cc b g c <=>
    is_typed_attr_gmor SIG Sd zc TG G tG H tH f /\
    is_bc_diagram SIG Sd G H f B Cc b g c /\
    let tB = (AGraphs SIG Sd).comp B G (TG, final_alg_on zc SIG) tG b;
        tC = (AGraphs SIG Sd).comp Cc H (TG, final_alg_on zc SIG) tH c
    in
      is_typed_attr_gmor SIG Sd zc TG B tB G tG b /\
      is_typed_attr_gmor SIG Sd zc TG Cc tC H tH c /\
      is_typed_attr_gmor SIG Sd zc TG B tB Cc tC g /\
      is_M_typed_mor SIG Sd zc TG B tB G tG b /\
      is_M_typed_mor SIG Sd zc TG Cc tC H tH c /\
      is_pushout (AGraphs_ATG SIG Sd zc TG)
        ((B,tB),(G,tG),(Cc,tC),(H,tH))
        (((B,tB),(b,(G,tG))), ((B,tB),(g,(Cc,tC))))
        (((Cc,tC),(c,(H,tH))), ((G,tG),(f,(H,tH))))
End
