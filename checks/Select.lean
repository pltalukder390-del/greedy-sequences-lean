import Conjectures.Index.Select

/-! Query one-based terms for the vector (1,-2,2,1). See Greedy.Index.term_eq. -/

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "Usage: lake env lean --run checks/Select.lean n [n ...]")
  IO.println "n,a"
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError "Invalid index")
    if n = 0 then throw (IO.userError "Require n >= 1")
    IO.println s!"{n},{Greedy.Index.term n}"
