import Conjectures

/-! Evaluate the certified first-return algorithm for each requested p. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "Usage: lake env lean --run checks/Orbit.lean p [p ...]")
  IO.println "p,gap_period,span"
  for input in args do
    let some p := input.toNat? | throw (IO.userError "Invalid coefficient")
    if p < 2 then throw (IO.userError "Require p >= 2")
    let (length,span) := Greedy.Orbit.periodSpan p
    IO.println s!"{p},{length},{span}"
