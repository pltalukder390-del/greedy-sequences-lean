module

public import FollowUp.MixedBoard

/-!
# Packed lookup tables for the gap-nine certificate
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Mixed.Exact
open Finset Several

/-- Three arrays of pages. State records use 104 bits, blocks of cached
codes use 198 bits and relation records use 128 bits. The proof checks
the decoded objects, with no assumption on the encoding algorithm. -/
structure Pages where
  states : ℕ → ℕ
  chunks : ℕ → ℕ
  rows : ℕ → ℕ

namespace Pages
variable (P : Pages)

def state (i : ℕ) := P.states (i/64) >>> (104*(i%64))
def chunk (i : ℕ) := P.chunks (i/32) >>> (198*(i%32))
def record (i : ℕ) := P.rows (i/64) >>> (128*(i%64))

def board (start blocks size : ℕ) : Board where
  start := start
  mask i := P.state i % 134217728
  len i := (P.state i >>> 27) % 16
  degree i := (P.state i >>> 31) % 8
  toState i j := (P.state i >>> (34+14*j)) % 16384
  blocks := blocks
  code i j := if j≤10 then (P.chunk i >>> (18*j)) % 262144 else 0
  size := size
  parent i := P.record i % 16384
  slot i := (P.record i >>> 14) % 16384
  next i j := (P.record i >>> (28+19*j)) % 524288

end Pages

end Greedy.Mixed.Exact
