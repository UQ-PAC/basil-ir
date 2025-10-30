theory SmallStep
  imports "../IR/Procedure" ExprEval "HOL-IMP.Star"
begin

text \<open>Convenience structure, represent current program structure\<close>
datatype Command =
  CurBlock "stmt list" "jump" |
  Failure |
  Magic

record ProgramState = EvalState +
  cur_proc :: "proc"


inductive small_step :: "Command * ProgramState \<Rightarrow> Command * ProgramState \<Rightarrow> bool"(infix \<open>\<rightarrow>\<close> 55)
  where
    (* Assign *)
    "\<lbrakk> s = Assign (LRegister reg _) e _ ;
       \<sigma>' = \<sigma>\<lparr> registers := ((registers \<sigma>)(reg := eval_expr \<sigma> e))\<rparr>\<rbrakk> \<Longrightarrow> 
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>')" |
    (* Load *)
    "\<lbrakk> s = Load (LRegister reg _) m e _ _ ;
       \<sigma>' = \<sigma>\<lparr> registers := ((registers \<sigma>)(reg := eval_expr \<sigma> (MapLoad m e _ _)) )\<rparr>\<rbrakk> \<Longrightarrow>
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>')" | 
    (* Store *)
    "\<lbrakk> s = Store m e (Register reg _) _ _ ;
       i = (eval_expr \<sigma> e);
       \<sigma>' =  \<sigma>\<lparr> mems := ((mems \<sigma>) (m := \<lambda> i. (eval_expr \<sigma> (Register reg _))))\<rparr>\<rbrakk> \<Longrightarrow> 
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>')" | 
    (* Assert *)
    "\<lbrakk>  s = (Assert e _) ; opt_is_true (eval_expr \<sigma> e) \<rbrakk> \<Longrightarrow>
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>)" |
    "\<lbrakk> s = (Assert e _) ; opt_is_false (eval_expr \<sigma> e) \<rbrakk> \<Longrightarrow> 
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> (Failure, \<sigma>)" |
    (* Assume *)
    "\<lbrakk> s = (Assume e _) ; opt_is_true (eval_expr \<sigma> e) \<rbrakk> \<Longrightarrow> 
             ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>)" |
    "\<lbrakk> s = (Assume e _) ; opt_is_false (eval_expr \<sigma> e) \<rbrakk> \<Longrightarrow> 
              ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> (Magic, \<sigma>)" |
    (* Nop *)
    "\<lbrakk>  s = Nop _  \<rbrakk> \<Longrightarrow>
              ((CurBlock (s#rs) j), \<sigma>) \<rightarrow> ((CurBlock rs j), \<sigma>)" |
    (* GoTo *)
    "\<lbrakk>  j = GoTo tgs _ ; 
        t \<in> set tgs ;
        bl = flow (cur_proc \<sigma>) t \<rbrakk> \<Longrightarrow>
               ((CurBlock [] j), \<sigma>) \<rightarrow> ((CurBlock (statements bl) (jump bl)), \<sigma>)" 
(* |
    (* DirectCall *) (*requires extending the EvalState into a stack *)
   |
    (* IndirectCall *)
*)


abbreviation
  small_steps :: "Command * ProgramState \<Rightarrow> Command * ProgramState \<Rightarrow> bool" (infix \<open>\<rightarrow>*\<close> 55)
  where "x \<rightarrow>* y == star small_step x y"


lemmas small_step_induct = small_step.induct[split_format(complete)]

declare small_step.intros[simp,intro]

text\<open>Rule inversion:\<close>
inductive_cases AssignE: "((CurBlock ((Assign (LRegister reg r) e l)#rs) j), \<sigma>) \<rightarrow> cs"
thm AssignE
inductive_cases LoadE: "((CurBlock ((Load (LRegister reg r) m e sz l)#rs) j), \<sigma>) \<rightarrow> cs"
thm LoadE
inductive_cases StoreE: "((CurBlock ((Store m e (Register reg r) sz l)#rs) j), \<sigma>) \<rightarrow> cs"
thm StoreE
inductive_cases AssertE: "((CurBlock ((Assert e l)#rs) j), \<sigma>) \<rightarrow> cs"
thm AssertE
inductive_cases AssumeE: "((CurBlock ((Assume e l)#rs) j), \<sigma>) \<rightarrow> cs"
thm AssumeE
inductive_cases NopE: "((CurBlock ((Nop l)#rs) j), \<sigma>) \<rightarrow> cs"
thm NopE
inductive_cases GoToE: "((CurBlock [] j), \<sigma>) \<rightarrow> cs"
thm GoToE


lemma deterministic:
  "(c, s) \<rightarrow> (c', s') \<Longrightarrow> (c, s) \<rightarrow> (c', s'') \<Longrightarrow> s' = s''"
  apply(induction arbitrary: s'' rule: small_step.induct)
  sorry


definition "final c \<longleftrightarrow> \<not>(\<exists>s c' s' . (c,s)\<rightarrow> (c',s'))"


(* final state of procedure *)
lemma "final c = (\<exists>l r . c = (CurBlock [] (Return r l))) \<or> c = Failure \<or> c = Magic"
  apply (simp add: final_def)
  apply (induction c)
  sorry

end
