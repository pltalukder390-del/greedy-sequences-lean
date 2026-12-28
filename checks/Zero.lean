import Conjectures.Nonpositive.Prefix

/-!
Runtime cross-check of the Python census. Every supplied prefix is checked,
including the skipped trials, with verifyCycle or verifyDeath.
-/

open Greedy

private def parse (s : String) : IO Form := do
  let some xs := (s.splitOn " ").mapM String.toInt? | throw (IO.userError "Bad coefficients")
  let some l := xs.getLast? | throw (IO.userError "Empty list")
  if hl : l ≠ 0 then
    let F : Form := ⟨xs.length-1,fun i => xs[i]?.getD 0,l,hl⟩
    if F.slope ≠ 0 || F.c 0 == 0 then throw (IO.userError "Invalid form")
    return F
  else throw (IO.userError "Zero last coefficient")

private def checkRow (line : String) : IO Bool := do
  let [data,tag,left,right,height,terms] := line.splitOn "," | throw (IO.userError "Bad CSV row")
  let F ← parse data
  let some m := right.toNat? | throw (IO.userError "Invalid m")
  let some a := (terms.splitOn " ").mapM String.toInt? | throw (IO.userError "Invalid terms")
  let xs := a.toArray
  if tag == "cycle" then
    let some n := left.toNat? | throw (IO.userError "Invalid n")
    let some v := height.toInt? | throw (IO.userError "Invalid span")
    unless F.verifyCycle xs n m do throw (IO.userError s!"Invalid cycle {line}")
    unless Form.lookup xs m - Form.lookup xs n == v do throw (IO.userError s!"Wrong span {line}")
    return true
  if tag == "death" then
    unless F.verifyDeath xs m do
      throw (IO.userError s!"Invalid fatal window {line}")
    return false
  throw (IO.userError "Unhandled certificate")

def main : IO Unit := do
  let data ← IO.FS.readFile "checks/zero-cases.csv"
  let mut cycles := 0
  let mut deaths := 0
  for row in (data.splitOn "\n").drop 1 do
    let line := row.trimAscii.toString
    if !line.isEmpty then
      if ← checkRow line then cycles := cycles+1
      else deaths := deaths+1
  IO.println "cycles,deaths"
  IO.println s!"{cycles},{deaths}"
