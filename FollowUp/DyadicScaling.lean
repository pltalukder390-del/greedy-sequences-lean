module

public import FollowUp.TwentyEight
public import FollowUp.Nineteen

/-!
# Doubling on the multiples of four, and the first failure at 108
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Binary
variable {a : ℕ → ℤ} {x : ℤ}

theorem scaling (h : Process a) (p : 0 < x) :
    Occurs a (8*x) ↔ Occurs a (4*x) := by
  apply not_iff_not.mp
  rw [show 8*x=4*(2*x) by omega,miss_four h (by omega),show 2*(2*x)=4*x by omega]
  exact ⟨fun u => u.2.1,four_isolated h p⟩

theorem repeated_scaling (h : Process a) (p : 0 < x) (t : ℕ) :
    Occurs a (2^t*(4*x)) ↔ Occurs a (4*x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := scaling h (show 0 < (2:ℤ)^t*x by positivity)
    rw [show (2:ℤ)^(t+1)*(4*x)=8*(2^t*x) by ring,e,show 4*(2^t*x)=2^t*(4*x) by ring]
    exact ih

theorem scaled_class (h : Process a) (t j : ℕ) : Occurs a (2^t*(32*(j:ℤ)+28)) := by
  have v := repeated_scaling h (show 0 < 8*(j:ℤ)+7 by omega) t
  rw [show 4*(8*(j:ℤ)+7)=32*j+28 by omega] at v
  exact v.mpr (twenty_eight h j)

theorem first_four (h : Process a) :
    (∀ j : ℕ, 0 < j → j < 27 → Occurs a ↑(4*j)) ∧ ¬ Occurs a 108 := by
  have table : ∀ j : Fin 27, 0 < j.val → ST.machine.word (4*j.val) = true := by
    decide +kernel
  exact ⟨fun j pos lt => (ST.correct h _).mpr (table ⟨j,lt⟩ pos),
    mt (ST.correct h 108).mp (by decide +kernel)⟩

theorem scaled_hole (h : Process a) (t : ℕ) : ¬ Occurs a (2^t*108) :=
  mt (repeated_scaling h (show (0:ℤ)<27 by decide) t).mp (first_four h).2

end Greedy.Binary
