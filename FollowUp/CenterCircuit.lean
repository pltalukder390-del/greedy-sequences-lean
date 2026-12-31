module

public import FollowUp.BitColumns

/-!
# Simultaneous tests for short centred sequences

Each bit stands for one candidate. The numerical comparisons use seven
columns per quantity. We shift every integer being compared by three
times the distance of the left endpoint from zero. This makes all
quantities nonnegative and at most 90 for the grids in question.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Columns

def zero : Bits := [0,0,0,0,0,0,0]
def one (m : ℕ) : Bits := [full (4*m),0,0,0,0,0,0]
def plus (s t : Bits) := add s t 0

def input (m j : ℕ) : Bits :=
  plus [column (4*m) (2*j),column (4*m) (2*j+1),0,0,0,0,0] (one m)

def offset (m : ℕ) : ℕ → Bits
  | 0 => zero
  | i+1 => plus (offset m i) (input m i)

def center (m : ℕ) := plus (offset m (m-1)) (input m (2*m-1))
def row (m i : ℕ) := plus (offset m i) (plus (center m) (center m))
def outF (m d i : ℕ) := plus (plus (offset m i) (offset m (i+d))) (center m)
def outG (m e j i : ℕ) := plus (plus (offset m i) (offset m (i+j))) (offset m (i+e))

def every (m : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => full (4*m)
  | i+1 => every m p i &&& p i

def someAt (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => someAt p i ||| p i

def equal (m : ℕ) (x y : Bits) := full (4*m) ^^^ different x y

def next (m : ℕ) (x : Bits) := plus x (one m)

def bigger (m : ℕ) (x y : Bits) :=
  equal m x (next m y) ||| equal m x (next m (next m y)) |||
    equal m x (next m (next m (next m y)))

def clearAt (m d e j i : ℕ) :=
  every m (fun k => different (outF m d k) (row m i)) (2*m-d) &&&
  every m (fun k => different (outG m e j k) (row m i)) (2*m-e)

def hit (m d e j : ℕ) (x : Bits) :=
  someAt (fun k => equal m (outF m d k) x) (2*m-d) |||
  someAt (fun k => equal m (outG m e j k) x) (2*m-e)

/-- Stop at the next term. Otherwise the intervening integer must have
a source, and the same test continues for the next integer. -/
def fill (m d e j : ℕ) (y : Bits) : ℕ → Bits → ℕ
  | 0, x => equal m x y
  | n+1, x => equal m x y ||| (hit m d e j x &&& fill m d e j y n (next m x))

def allowed (m d e j : ℕ) :=
  bigger m (input m (m-1)) (input m (2*m-1)) &&&
  every m (clearAt m d e j) (2*m) &&&
  every m (fun i => fill m d e j (row m (i+1)) 3 (next m (row m i))) (2*m-1)

end Greedy.Columns
