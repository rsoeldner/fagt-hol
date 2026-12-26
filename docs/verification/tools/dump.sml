(* Dump, for every project theory, its theorems and definitions with the
   constants they use, oracle tags and hypotheses, and its datatypes.
   Run by docs/verification/tools/gen.py; output on stdout, one record per line. *)
open HolKernel Parse boolLib;
val thys = String.tokens Char.isSpace (TextIO.inputAll (TextIO.openIn (OS.Process.getEnv "FAGT_THYS" |> valOf)));
val _ = List.app (fn t => load (t ^ "Theory")) thys;
fun out s = TextIO.output (TextIO.stdOut, s ^ "\n");
fun cname c = let val {Name,Thy,...} = dest_thy_const c in Thy ^ "$" ^ Name end;
fun tyops ty =
  if is_vartype ty then []
  else let val {Thy,Tyop,Args} = dest_thy_type ty
       in (Thy ^ "$" ^ Tyop) :: List.concat (map tyops Args) end;
fun consts tm = Lib.mk_set (map cname (find_terms is_const tm));
fun types tm = Lib.mk_set (List.concat (map (tyops o type_of) (find_terms (fn t => is_const t orelse is_var t) tm)));
fun defhead th =
  let fun head c =
        let val c' = snd (strip_forall c)
            val c'' = if is_imp c' then snd (dest_imp c') else c'
            val c3 = if is_eq c'' then lhs c'' else c''
            val (f,_) = strip_comb c3
        in if is_const f then [cname f] else [] end
      fun heads c =
        let val c' = snd (strip_forall c)
        in if is_conj c' then List.concat (map heads (strip_conj c')) else head c end
  in Lib.mk_set (heads (concl th)) handle _ => [] end;
val _ = Globals.linewidth := 76;
val _ = HOLFlags.set_trace "PP.Greek-tyvars" 0;
fun esc s = String.translate (fn #"\n" => "\\n" | #"\t" => " " | #"\\" => "\\\\" | c => str c) s;
fun tystr ty = let val s = type_to_string ty in
  if String.isPrefix ":" s then String.extract (s, 1, NONE) else s end;
fun bvars tm =
  let val vs = Lib.mk_set (map dest_var (find_terms is_var tm))
  in String.concatWith "; " (map (fn (n,ty) => n ^ " : " ^ tystr ty) vs) end;
fun dump kind thy (name, th) =
  let val (ors,axs) = Tag.dest_tag (Thm.tag th)
      val tags = ors @ map (fn a => "AXIOM:" ^ a) axs
      val tm = list_mk_imp (hyp th, concl th) in
  out (String.concatWith "\t"
    [kind, thy, name, Int.toString (length (hyp th)), String.concatWith " " tags,
     String.concatWith " " (consts tm), String.concatWith " " (types tm),
     String.concatWith " " (defhead th),
     esc (thm_to_string th), esc (bvars (concl th))])
  end;
fun dumpthy t =
  (List.app (dump "D" t) (DB.definitions t);
   List.app (dump "T" t) (DB.theorems t);
   List.app (dump "A" t) (DB.axioms t);
   List.app (fn (n,_) =>
     (let val ti = valOf (TypeBase.read {Thy=t,Tyop=n})
          val cs = map cname (TypeBasePure.constructors_of ti)
          val fs = map (fn (_,{accessor,...}) => cname accessor) (TypeBasePure.fields_of ti)
          val ty = TypeBasePure.ty_of ti
          val fts = map (fn (f,{ty=fty,...}) => f ^ " : " ^ tystr fty) (TypeBasePure.fields_of ti)
          val cts = map (fn c => fst (dest_const c) ^ " : " ^ tystr (type_of c)) (TypeBasePure.constructors_of ti)
      in out (String.concatWith "\t" ["Y", t, n, String.concatWith " " (cs @ fs), tystr ty,
                                      String.concatWith "; " (if null fts then cts else fts)]) end
      handle _ => out (String.concatWith "\t" ["Y", t, n, ""]))) (Theory.types t));
val _ = List.app dumpthy thys;
val _ = out "END";
