module

public import FollowUp.UpperCertificate
public import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Data input and a checked finite test
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Upper
open Finset Bands

open Std.Tactic.BVDecide

namespace Binary

/-- Decode unsigned little-endian words. Bounds are checked before reading a record. -/
def word (b : ByteArray) (i : ℕ) : ℕ :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

def rawLabel (t a b c d : ℕ) : Option Label :=
  match t with
  | 0 => some (.mem a b)
  | 1 => some (.force a b)
  | 2 => some (.hole a b)
  | 3 => some (.gap a b c)
  | 4 => some (.trail a b c d)
  | 5 => some (.count a b)
  | _ => none

def rawRule (t a b c d : ℕ) : Option Rule :=
  match t with
  | 0 => some (.pair (.disjoint a b))
  | 1 => some (.pair (.missing a b))
  | 2 => some (.pair (.point a b c d))
  | 3 => some (.pair (.near a b c))
  | 4 => some (.pair (.close a b c))
  | 5 => some (.block (.skip a b c d))
  | 6 => some (.block (.extend a b c d))
  | 7 => some (.block (.useSum a b c d))
  | 8 => some (.count (.keep a b c))
  | 9 => some (.count (.increment a b c d))
  | 10 => some (.count (.overflow a b c d))
  | _ => none

def readRecord {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → Option α)
    (b : ByteArray) (i : ℕ) : Option α :=
  if i+20 ≤ b.size then
    f (word b i) (word b (i+4)) (word b (i+8)) (word b (i+12)) (word b (i+16))
  else none

def parse (b : ByteArray) : Option Recipe := do
  guard (8 ≤ b.size)
  let nv := word b 0
  let nc := word b 4
  guard (8+20*nv+24*nc ≤ b.size)
  let mut p := 8
  let mut labels := Array.emptyWithCapacity nv
  for _ in [0:nv] do
    let v ← readRecord rawLabel b p
    labels := labels.push v
    p := p+20
  let mut entries := Array.emptyWithCapacity nc
  for _ in [0:nc] do
    let r ← readRecord rawRule b p
    guard (p+24 ≤ b.size)
    let n := word b (p+20)
    p := p+24
    guard (p+4*n ≤ b.size)
    let mut literals := []
    for _ in [0:n] do
      let lit := word b p
      guard (2 ≤ lit ∧ lit/2 ≤ nv)
      literals := (lit/2-1,lit%2 == 0) :: literals
      p := p+4
    entries := entries.push ⟨r,literals.reverse⟩
  guard (p = b.size)
  return ⟨labels,entries⟩

def accepts (c : Test) (b proof : ByteArray) : Bool :=
  match parse b, LRAT.parseLRATProof proof with
  | some d, .ok actions => d.accepts c actions
  | _, _ => false

theorem sound {c : Test} {b proof : ByteArray} (h : accepts c b proof) : Local c := by
  unfold accepts at h
  split at h
  · exact Recipe.sound h
  · contradiction

end Binary

end Greedy.Upper
