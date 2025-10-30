theory Procedure
  imports Block
begin

section \<open>Immutable Procedure\<close>

datatype proc =
  Procedure (name: string)
            (address: "nat option")             (* label *)
            (entryBlock: "block option")
            (returnBlock: "block option")
            (flow: "nat \<Rightarrow> block")     (* edges from blocklabel to next block *)
           

end