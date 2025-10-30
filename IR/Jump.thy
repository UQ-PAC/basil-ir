theory Jump
  imports Stmt 
begin

section \<open>Immutable Jump\<close>

datatype jump =
  GoTo (targets: "nat list") (label: label)         (* targets=list of block_addrs *)
  | DirectCall (proc: nat) (returnTarget: "nat option") (label: label)
  | IndirectCall (target: expr) (returnTarget: "nat option") (label: label)
  | Return (ret: expr) (lbl: label)

end