theory Procedure
  imports Block Cfg Spec
begin

section \<open>Immutable Procedure\<close>

datatype proc =
  Procedure (name: string)
            (blocks: "block set")
            (flow: "cfg")
            (specs: "spec") 
            
end           




(*  Procedure (name: string)
            (address: "nat option")             (* label *)
            (entryBlock: "block option")
            (returnBlock: "block option")
            (flow: "nat \<Rightarrow> block")     (* edges from blocklabel to next block *)
*)           
