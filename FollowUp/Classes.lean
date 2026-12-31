module

public import FollowUp.ResidueCriterion
public import FollowUp.Nineteen

/-!
# Classification of the full dyadic classes of (1,1) and (1,3)

Taking a tail makes a difference for the first time modulo 256.
The class 9 modulo 256 misses exactly one term.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary.ST

variable {a : ℕ → ℤ} {k r : ℕ}

theorem recurrent : machine.Recurs := by
  refine ⟨fun i => ⟨witness i,reachable i⟩,?_,⟨2,0,by decide,by decide,rfl⟩⟩
  decide +kernel

theorem all_criterion (h : Process a) (lt : r < 2^k) :
    Full (fun n => Occurs a n) k r ↔ machine.TestFull k r :=
  recurrent.full (correct h) lt

theorem tail_criterion (h : Process a) (lt : r < 2^k) :
    Tail (fun n => Occurs a n) k r ↔ machine.TestTail k r :=
  recurrent.tail (correct h) lt

def classes : ℕ → List ℕ
  | 5 => [28]
  | 6 => [28,56,60]
  | 7 => [12,20,28,56,60,92,112,120,124]
  | 8 => [12,20,24,28,40,56,60,76,92,112,120,124,140,148,156,184,188,219,220,
    224,228,240,248,252]
  | _ => []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem tables : ∀ j : Fin 9, ∀ i : Fin (2^j.val),
    (machine.TestFull j.val i.val ↔ i.val ∈ classes j.val) ∧
    (machine.TestTail j.val i.val ↔ i.val ∈ classes j.val ∨ (j.val = 8 ∧ i.val = 9)) := by
  decide +kernel

theorem observation_9_8 (h : Process a) (small : k ≤ 8) (lt : r < 2^k) :
    (Full (fun n => Occurs a n) k r ↔ r ∈ classes k) ∧
    (Tail (fun n => Occurs a n) k r ↔ r ∈ classes k ∨ (k = 8 ∧ r = 9)) := by
  rw [all_criterion h lt,tail_criterion h lt]
  exact tables ⟨k,by omega⟩ ⟨r,lt⟩

theorem nine_exception (h : Process a) (n : ℕ) : Occurs a ↑(256*n+9) ↔ 0 < n := by
  constructor
  · intro yes
    by_contra! nz
    rw [show n = 0 by omega,correct h] at yes
    exact (by decide +kernel : ¬ machine.word (256*0+9) = true) yes
  have t := (observation_9_8 (k := 8) (r := 9) h (by decide) (by decide)).2.mpr
    (Or.inr ⟨rfl,rfl⟩)
  exact recurrent.exception (correct h) (by decide) t n

end Greedy.Binary.ST
