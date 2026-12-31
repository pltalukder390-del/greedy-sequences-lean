module

public import FollowUp.SaturationPatterns

/-!
# Encoding two and three coefficients at their actual window lengths
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Saturation
open Finset Several Many Spacing

def two (u v : ℕ) (p : 0 < v := by decide) := weights u v p

def three (u v w : ℕ) (p : 0 < w := by decide) : Form where
  d := 2
  c j := if j = 0 then u else v
  last := w
  last_ne := by omega

theorem two_pos (u v : ℕ) (p : 0 < v) (h : 0 < u) :
    Positive (two u v p) :=
  ⟨by simp [two,weights],by simp [two,weights,h],by simp [two,weights,p],
    fun _ _ => by simp [two,weights]⟩

theorem three_pos (u v w : ℕ) (p : 0 < w) (h : 0 < u) :
    Positive (three u v w p) := by
  refine ⟨by simp [three],by simp [three,h],by simp [three,p],?_⟩
  intro j _
  simp [three]
  split <;> omega

theorem two_value (u v : ℕ) (p : 0 < v) (a : ℕ → ℤ) (k : ℕ) :
    (two u v p).value a k = u*a k+v*a (k+1) := by
  simp [Form.value,Form.trial,two,weights]

theorem three_value (u v w : ℕ) (p : 0 < w) (a : ℕ → ℤ) (k : ℕ) :
    (three u v w p).value a k = u*a k+v*a (k+1)+w*a (k+2) := by
  simp [Form.value,Form.trial,three,sum_range_succ]

def case691 : List Form := [three 1 0 2, three 1 1 2, three 3 0 1, two 2 4]

theorem verified691 : Verified case691 12 9 := by
  unfold case691
  apply checked3446
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact three_pos _ _ _ _ (by decide)
  · exact two_pos _ _ _ (by decide)
  all_goals decide +kernel

end Greedy.Saturation
