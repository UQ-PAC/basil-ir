theory Spec 
  imports Expr
begin

datatype spec =
  Spec (req: "string")
       (ensures: "string")
       (mod: "mem set")


end