import LeanExport.Basic

/-!
# Replay one series with the independent checkers

Build both libraries first with lake -f Proofs.lean build. From the root run

    lake -f Proofs.lean env lean --run checks/Replay.lean A
    lake -f Proofs.lean env lean --run checks/Replay.lean B

A selects the 170 declarations in checks/Audit.lean. B selects the 2,538
declarations in checks/FollowUp.lean. The Lean exporter follows their
dependencies, including proofs. All intermediate files are temporary.

To run a subset, append one or more checker names from the list below.
The separate option "export" writes only the uncompressed NDJSON to stdout.
The executable checks for papers B13 and B14 lie outside both exports.
-/

open Lean

namespace Replay

-- Include the primitive operations expected by the standalone kernels.
def primitives : List String :=
  ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble " ++
   "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat " ++
   "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam " ++
   "Quot Quot.mk Quot.lift Quot.ind").splitOn " "

structure Series where
  moduleName : Name
  selection : System.FilePath
  count : Nat

def series (label : String) : IO Series := do
  match label with
  | "A" => return ⟨`Conjectures, "checks/Audit.lean", 170⟩
  | "B" => return ⟨`FollowUp, "checks/FollowUp.lean", 2538⟩
  | _ => throw (IO.userError "Select A or B.")

def roots (s : Series) : IO (List Name) := do
  let lines ← IO.FS.lines s.selection
  let mut selected : Array String := #[]
  for line in lines do
    if line.startsWith "#print axioms " then
      selected := selected.push ((line.drop "#print axioms ".length).trimAscii.toString)
  let items := selected.toList
  unless items.length == s.count && items.eraseDups.length == s.count do
    throw (IO.userError s!"Expected {s.count} distinct declarations in {s.selection}.")
  (primitives ++ items).mapM fun item => do
    let some n := Syntax.decodeNameLit ("`" ++ item)
      | throw (IO.userError s!"Bad declaration name {item}")
    return n

def dump (s : Series) : IO Unit := do
  let names ← roots s
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := s.moduleName }] {}
  for n in names do
    unless env.contains n do
      throw (IO.userError s!"Missing declaration {n} in {s.moduleName}.")
  LeanExport.dumpEnv env (some names)

def jobs : List (String × Array String) :=
  [("leanchecker", #["--from-export", "proof.ndjson"]),
   ("leanchecker-paranoid", #["--from-export", "proof.ndjson"]),
   ("lean4lean", #["--import", "proof.ndjson"]),
   ("nanoda_bin", #["nanoda.json"]),
   ("con-leche", #["proof.ndjson"]),
   ("con-ron", #["proof.ndjson"])]

def options : Json := Json.mkObj [
  ("use_stdin", toJson false),
  ("export_file_path", toJson "proof.ndjson"),
  ("permitted_axioms", toJson ["Classical.choice", "Quot.sound", "propext"]),
  ("unpermitted_axiom_hard_error", toJson true),
  ("num_threads", toJson (2 : Nat)),
  ("nat_extension", toJson true),
  ("string_extension", toJson true)]

def run (s : Series) (wanted : List String) : IO Unit := do
  for name in wanted do
    unless (jobs.map Prod.fst).contains name do
      throw (IO.userError s!"Unknown checker {name}.")
  let bin := (← IO.appPath).parent.get!
  IO.FS.withTempDir fun dir => do
    IO.println s!"Exporting {s.count} declarations from {s.moduleName} with dependencies."
    (← IO.getStdout).flush
    IO.FS.withFile (dir / "proof.ndjson") .write fun h => do
      IO.withStdout (IO.FS.Stream.ofHandle h) (dump s)
      h.flush
    IO.FS.writeFile (dir / "nanoda.json") options.compress
    for (name, args) in jobs do
      if wanted.isEmpty || wanted.contains name then
        let exe := (bin / name).withExtension System.FilePath.exeExtension
        IO.println s!"Running {name}."
        (← IO.getStdout).flush
        let result ← IO.Process.output { cmd := exe.toString, args, cwd := some dir }
        IO.print result.stdout
        IO.eprint result.stderr
        unless result.exitCode == 0 do
          throw (IO.userError s!"{name} exited with status {result.exitCode}.")
        IO.println s!"Accepted by {name}."

end Replay

def main (args : List String) : IO Unit := do
  let label :: rest := args
    | throw (IO.userError "Usage: Replay.lean A|B [export | checker ...]")
  let s ← Replay.series label
  if rest == ["export"] then Replay.dump s else Replay.run s rest
