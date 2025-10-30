theory Block
  imports Jump
begin 

section \<open>Immutable Block\<close>

datatype block =
  Block (label: string) 
        (statements: "stmt list") 



definition lbldBlock :: "string \<Rightarrow> block" 
  where "lbldBlock  \<equiv> inv block.label"


(*some edges in the cfg might be labelled with an empty block*)

definition emptyBlock :: "block \<Rightarrow> bool" 
  where "emptyBlock b \<equiv> label(b) = [] \<and> statements(b) = []"



end

(*
datatype block =
  Block (label: string) 
        (address: "nat option") 
        (statements: "stmt list") 
        (jump: "jump")
        (incomingJumps: "jump set")
        (fallthrough: "jump option")
*)