import Conjectures.Traps.Certificate

/-!
Read the small positive certificates found in check_traps.py. Command-line
arguments, if supplied, are paths to CSV files with the same six columns.
-/

open Greedy Greedy.Trap

private def ints (v : String) : IO (List ℤ) := do
  let some xs := (v.splitOn " ").mapM String.toInt? | throw (IO.userError s!"Invalid list {v}")
  return xs

private def checkRow (line : String) : IO Unit := do
  let [data,a,b,c,d,terms] := line.splitOn "," | throw (IO.userError "Expected six fields")
  let coeff ← ints data
  let some l := coeff.getLast? | throw (IO.userError "Missing coefficients")
  if hl : l ≠ 0 then
    let F : Form := ⟨coeff.length-1,fun i => coeff[i]?.getD 0,l,hl⟩
    let some j := a.toNat? | throw (IO.userError "Invalid j")
    let some h := b.toNat? | throw (IO.userError "Invalid h")
    let some q := c.toInt? | throw (IO.userError "Invalid q")
    let some M := d.toNat? | throw (IO.userError "Invalid M")
    let xs ← ints terms
    if xs.length != j+h || F.c 0 == 0 then throw (IO.userError s!"Invalid witness {line}")
    let w : Witness := ⟨xs,j,h,q,M⟩
    unless w.check F do throw (IO.userError s!"Invalid certificate {line}")
  else throw (IO.userError "Zero last coefficient")

def main (args : List String) : IO Unit := do
  let files := if args.isEmpty then ["checks/trap-cases.csv"] else args
  let mut count := 0
  for file in files do
    let data ← IO.FS.readFile file
    let some head := (data.splitOn "\n").head? | throw (IO.userError "Missing header")
    unless head.trimAscii.toString == "c,j,h,q,M,terms" do throw (IO.userError "Unexpected header")
    for row in (data.splitOn "\n").drop 1 do
      let line := row.trimAscii.toString
      if !line.isEmpty then
        checkRow line
        count := count+1
  IO.println "periodic"
  IO.println count
