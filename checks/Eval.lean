import Conjectures

/-!
Query the one-based term, index correction and forbidden sum error.
Run with lake env lean --run checks/Eval.lean 2 36 1000000000000000000000000000000
Multiple triples are allowed. The proof of correctness is in Automatic.lean.
-/

open Greedy.AP

private def query (s d n : ℕ) (hs : 2 ≤ s) (hd : 0 < d) : IO Unit := do
  let P : Shape := ⟨s,d,hs,hd⟩
  let v := P.machine.eval (P.digits n)
  let correction := P.output v
  let bias := P.biasOutput v
  let term := (((s : ℤ)+1)*n-1)/(s : ℤ) - correction
  IO.println s!"{s},{d},{n},{term},{correction},{bias}"

private def queries : List String → IO Unit
  | [] => pure ()
  | a::b::c::xs => do
    let some s := a.toNat? | throw (IO.userError "Invalid s")
    let some d := b.toNat? | throw (IO.userError "Invalid d")
    let some n := c.toNat? | throw (IO.userError "Invalid n")
    if hs : 2 ≤ s then
      if hd : 0 < d then
        if n = 0 then throw (IO.userError "Require n >= 1")
        query s d n hs hd
        queries xs
      else throw (IO.userError "Require d >= 1")
    else throw (IO.userError "Require s >= 2")
  | _ => throw (IO.userError "Arguments must be triples (s,d,n)")

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "Usage: lake env lean --run checks/Eval.lean s d n [s d n ...]")
  IO.println "s,d,n,a,Delta,Lambda"
  queries args
