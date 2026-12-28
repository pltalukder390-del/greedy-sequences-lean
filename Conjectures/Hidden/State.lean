module

public import Conjectures.Greedy.Automatic

/-!
# The fifteen-state base-five machine

Rows are packed as hexadecimal digits, low nibble first. The state
sequence Q is the fixed point of the five-uniform transition rule.
A short closed list covers every factor of length four.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Hidden

abbrev State := Fin 15

/-- The first row (0,1,1,2,3) is the rightmost hexadecimal group. -/
def packed : ℕ :=
  0x65edb87a39764cb8764c5edb8765edb8764cb8764cb87a398764cb87a398765433333332110

def go (s : State) (r : ℕ) : State :=
  ⟨(packed / 16^(5*s.val+r) % 16) % 15, Nat.mod_lt _ (by decide)⟩

def lit (s : State) : Bool := !(s == 0 || s == 8)

def machine : DFA (Fin 5) State where
  start := 0
  step s r := go s r.val
  accept := {s | lit s}

def Q (n : ℕ) : State :=
  if h : n = 0 then 0 else go (Q (n/5)) (n%5)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem Q_zero : Q 0 = 0 := by rw [Q]; simp

theorem digit (n r : ℕ) (hr : r < 5) :
    Q (5*n+r) = go (Q n) r := by
  rw [Q]
  split
  · rw [show n = 0 by omega,show r = 0 by omega,Q_zero]
    decide
  rw [show (5*n+r)/5 = n by omega,show (5*n+r)%5 = r by omega]

theorem eval (ds : List (Fin 5)) : machine.eval ds = Q (readDigits ds) := by
  induction ds using List.reverseRecOn with
  | nil => exact Q_zero.symm
  | append_singleton ds r ih =>
    rw [DFA.eval_append_singleton,ih,readDigits_append,digit _ _ r.isLt]
    rfl

abbrev Quad := State × State × State × State

def words : List Quad :=
  [(0,1,1,2), (1,1,2,3), (1,2,3,3), (2,3,3,3),
   (3,3,3,3), (3,3,3,4), (3,3,4,5), (3,4,5,6), (3,10,7,8),
   (4,5,6,7), (4,6,7,8), (5,6,7,8), (6,7,8,9), (6,7,8,11),
   (7,8,9,3), (7,8,11,12), (7,8,11,13), (8,9,3,10), (8,11,12,4),
   (8,11,13,14), (9,3,10,7), (10,7,8,9), (10,7,8,11), (11,12,4,6),
   (11,13,14,5), (12,4,6,7), (13,14,5,6), (14,5,6,7)]

def pick (w : Quad) (k : ℕ) : State :=
  if k = 0 then w.1 else if k = 1 then w.2.1 else if k = 2 then w.2.2.1 else w.2.2.2

def child (w : Quad) (r j : ℕ) : State :=
  go (pick w ((r+j)/5)) ((r+j)%5)

def take4 (v : ℕ → State) : Quad := (v 0,v 1,v 2,v 3)

def atPos (n : ℕ) : Quad := take4 (fun j => Q (n+j))

theorem pick_at (n k : ℕ) (hk : k < 4) : pick (atPos n) k = Q (n+k) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;> rfl

theorem shift (n r j : ℕ) (hr : r < 5) (hj : j ≤ 15) :
    child (atPos n) r j = Q (5*n+r+j) := by
  unfold child
  rw [pick_at n _ (by omega),← digit _ _ (by omega)]
  congr 1
  omega

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem closed : ∀ w ∈ words, ∀ r : Fin 5, take4 (child w r.val) ∈ words := by
  have test : words.all (fun w => (List.range 5).all fun r =>
      words.contains (take4 (child w r))) = true := by decide +kernel
  intro w hw r
  have good := List.all_eq_true.mp (List.all_eq_true.mp test w hw) r.val
    (List.mem_range.mpr r.isLt)
  simpa using good

theorem cover (n : ℕ) : atPos n ∈ words := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      have eq : atPos 0 = (0,1,1,2) := by
        have aux (r : ℕ) (hr : r < 5) : Q r = go 0 r := by
          simpa only [Nat.mul_zero,Nat.zero_add,Q_zero] using digit 0 r hr
        change (Q 0,Q 1,Q 2,Q 3) = _
        rw [Q_zero,aux 1 (by decide),aux 2 (by decide),aux 3 (by decide)]
        decide
      rw [eq]
      decide
    let r : Fin 5 := ⟨n%5,by omega⟩
    have h := closed _ (ih (n/5) (by omega)) r
    unfold take4 at h
    rw [shift _ _ _ r.isLt (by decide),shift _ _ _ r.isLt (by decide),
      shift _ _ _ r.isLt (by decide),shift _ _ _ r.isLt (by decide),
      show 5*(n/5)+r.val = n by dsimp [r]; omega] at h
    exact h

end Greedy.Hidden
