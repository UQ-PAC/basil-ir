theory Cfg
  imports Block
begin
  
datatype node = Entry | Exit | Return | Bbegin | Bend 

type_synonym blockLbl= string

type_synonym edge = "node \<times> blockLbl \<times> node"


(* 
   Edges Entry/Bbegin and Bend/Exit are labelled with an emptyBlock
   Edge Bend/Return is labelled with a return block
   Edges Bbegin/Bend are labelled with the corresponding block label
*)

datatype cfg =
  Cfg (nodes: "node set")
      (entry: node)
      (exit: node)
      (edges: "edge set")


end