import FollowUp.UpperAsymptotic
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

/-!
# Paper B13. Regenerate the three finite refutations in Lean

After building the library, run
  lake -f Proofs.lean env lean --run checks/Upper.lean

Pass low, middle or high to check just one window. The DIMACS input and
the untrimmed LRAT output live in a temporary directory for the duration
of one test. Use the CaDiCaL executable included in the Lean toolchain.

Each input clause is obtained from the rule in the proof library. The
result is decoded and checked against that rule again by Recipe.accepts.
The implication from successful checking to Local is Recipe.sound.
The solver, variable order and trimming algorithm need not be trusted.
This executable performs a finite evaluation, separate from the proof of
the implication. It adds no assumptions to the imported library.
-/

open Greedy.Upper
open Std.Tactic.BVDecide

namespace WindowCheck

deriving instance Hashable for Greedy.Upper.Label

structure Builder where
  ids : Std.HashMap Label Nat := {}
  labels : Array Label := #[]
  entries : Array Entry := #[]

abbrev Build := StateM Builder

def number (x : Label) : Build Nat := modifyGet fun b =>
  match b.ids[x]? with
  | some i => (i, b)
  | none =>
    let i := b.labels.size
    (i, { b with ids := b.ids.insert x i, labels := b.labels.push x })

def add (c : Test) (rule : Rule) : Build Unit := do
  let clause ← (rule.line c).mapM fun (x,t) => do return (← number x, t)
  modify fun b => { b with entries := b.entries.push ⟨rule,clause⟩ }

def rows : List Nat := [1,2,3,4,6,8,12,24]

def lo (r : Nat) := 8*r - 6
def hi (c : Test) (r : Nat) := 8*r + r*c.width/2 + 6

def sites (c : Test) : Build Unit := do
  for r in rows do
    for j in [lo r : hi c r] do
      let _ ← number (.mem r j)
      if r%2 == 0 then
        add c (.pair (.disjoint r j))
        if [1,3,4,12].contains (r/2) then add c (.pair (.missing r j))
        if j%2 == 0 then add c (.pair (.near (r/2) j (j/2)))

def pairs (c : Test) : Build Unit := do
  for v in rows do
    if v%2 != 0 then continue
    let r := v/2
    for s in [lo v : hi c v] do
      for d in [s%2 : 9 : 2] do
        let a := (s-d)/2
        let b := (s+d)/2
        if d > 0 then
          add c (.pair (.point r s d a))
          add c (.pair (.point r s d b))
          for i in [a+1:b] do add c (.pair (.point r s d i))
        add c (.pair (.near r s a))
        if d > 0 then add c (.pair (.near r s b))
      for d in [1:9] do
        for t in [s+d,s-d] do
          if lo v ≤ t ∧ t < hi c v then add c (.pair (.close r s t))

def blocks (c : Test) : Build Unit := do
  let sizes : List (Nat × Nat × Nat) :=
    [(1,8,96), (2,6,100), (3,8,12), (4,6,14), (6,4,12), (8,3,9), (12,2,9)]
  for (r,size,excess) in sizes do
    for j in [lo r : hi c r] do
      for k in [1 : min size (j-lo r+1) + 1] do
        let spare := j-lo r+1-k
        for x in [:min excess (k*spare)+1] do
          let v := k*j-k*(k-1)/2-x
          if x ≤ (k-1)*spare then
            if k < size then add c (.block (.extend r (j-1) (k-1) (v-j)))
            if 2 ≤ k ∧ k*r ∈ rows ∧ lo (k*r) ≤ v ∧ v < hi c (k*r) then
              add c (.block (.useSum r (j-1) (k-1) (v-j)))
          if k < size ∧ k ≤ x then add c (.block (.skip r (j-1) k v))

def thresholds (c : Test) : Build Unit := do
  let mut last := 0
  let mut count := 0
  for i in [:20*c.width] do
    let w := 2*(i/40+1)
    let cap := (c.numerator*w+c.denominator-1)/c.denominator
    let wt := price c i
    let size := min (count+wt) (cap-1)
    for j in [1:size+1] do
      let _ ← number (.count (i+1) j)
    if wt ≥ cap then
      add c (.count (.overflow 0 0 i w))
      continue
    for k in [:wt] do add c (.count (.increment 0 0 i (k+1)))
    for b in [1:min count size + 1] do add c (.count (.keep last b (i+1)))
    for b in [1:min count (size-wt) + 1] do
      add c (.count (.increment last b i (b+wt)))
    if count + wt ≥ cap then add c (.count (.overflow last (cap-wt) i w))
    last := i+1
    count := size

def make (c : Test) : Recipe :=
  let b := ((sites c *> pairs c *> blocks c *> thresholds c).run {}).2
  ⟨b.labels, b.entries⟩

def dimacs (d : Recipe) : String := Id.run do
  let mut s := s!"p cnf {d.labels.size} {d.entries.size}\n"
  for e in d.entries do
    for (i,t) in e.clause do
      if !t then s := s.push '-'
      s := (s ++ toString (i+1)).push ' '
    s := s ++ "0\n"
  return s

def checkWindow (name : String) (c : Test) : IO Unit := IO.FS.withTempDir fun dir => do
  let data := make c
  let input := dir / "window.cnf"
  let proof := dir / "window.lrat"
  IO.FS.writeBinFile input (dimacs data).toUTF8
  IO.println s!"{name}: {data.labels.size} variables, {data.entries.size} clauses"
  (← IO.getStdout).flush
  let solver := ((← IO.appPath).parent.get! / "cadical").withExtension System.FilePath.exeExtension
  let run ← IO.Process.output {
    cmd := solver.toString, args := #["-q", "--lrat", input.toString, proof.toString] }
  unless run.exitCode == 20 do
    throw (IO.userError s!"{name}: solver exited with {run.exitCode}. {run.stderr}")
  let .ok actions := LRAT.parseLRATProof (← IO.FS.readBinFile proof)
    | throw (IO.userError s!"{name}: invalid LRAT")
  let .ok core := Lean.Meta.Tactic.BVDecide.LRAT.trim actions
    | throw (IO.userError s!"{name}: LRAT trimming failed")
  unless data.accepts c core do
    throw (IO.userError s!"{name}: proof rejected")
  IO.println s!"{name}: accepted by Greedy.Upper.Recipe.accepts"

end WindowCheck

def main (args : List String) : IO Unit := do
  let names := if args.isEmpty then ["low","middle","high"] else args
  for name in names do
    let c ← match name with
      | "low" => pure lower
      | "middle" => pure central
      | "high" => pure higher
      | _ => throw (IO.userError "expected low, middle or high")
    WindowCheck.checkWindow name c
