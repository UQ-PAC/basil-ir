theory Stmt
  imports LExpr
begin

section \<open>Immutable Statement\<close>

text \<open>
BASIL currently implements statements as mutable classes.
Such structures are difficult to model in Isabelle, so we first start
with an ADT capturing the same information.

Consider:
\<bullet> Making statements immutable in general
\<bullet> Moving MapStore into an expression
\<bullet> Collapsing Nop into a trivial Assert/Assume
\<close>
 
(*
datatype stmt =
  Assign (lhs: lexpr) (rhs: expr) (lbl: label)
  | MapStore (mem: mem) (index: expr) (val: expr) (endian: endian) (size: nat) (lbl: label) 
  | Nop (lbl: label)
  | Assert (body: expr) (cmt: label) (lbl: label) 
  | Assume (body: expr) (cmt: label) (lbl: label) (sec: bool)
*)


datatype stmt =
  Assign (lhs: lexpr) (rhs: expr) (lbl: label)                (* R_L:=e *)
  | Load (lhs: lexpr) (mem: mem) (index: expr) (size: nat) (lbl: label)  (* R_L:=mem(e):sz *)
  | Store (mem: mem) (index: expr) (val: expr) (size: nat) (lbl: label)  (* mem(e):sz:=R_R *)
  | Assert (body: expr) (lbl: label) 
  | Assume (body: expr) (lbl: label) 
  | Nop (lbl: label)
  | Call (lhs: lexpr) (proc: nat) (args: "expr list")  (lbl: label)


end