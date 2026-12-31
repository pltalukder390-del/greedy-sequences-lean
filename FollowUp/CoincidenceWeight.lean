module

public import FollowUp.CoincidenceHead

/-!
# The second positive image cannot cover the second hole
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Coincidence
open Finset Several Mirror

/-- Equality of the entries that are actually read by a form. -/
def Partners (F : Form) : Prop :=
  (F.d = 1 ∧ F.c 0 = 2 ∧ F.last = 1) ∨
  (F.d = 2 ∧ F.c 0 = 1 ∧ F.c 1 = 0 ∧ F.last = 1)

variable {F : Form} {a : ℕ → ℤ} {i j h : ℕ} {hh : 0 < h}

theorem stride (p : Positive F) (s : StrictMono a) (lt : i < j) :
    F.value a i + F.slope ≤ F.value a j := by
  have more (u : ℕ) : a (i+u)+1 ≤ a (j+u) := s (by omega)
  have c := sum_le_sum (s := range F.d) fun u hu =>
    mul_le_mul_of_nonneg_left (more u) (p.nonneg u (mem_range.mp hu))
  have last := mul_le_mul_of_nonneg_left (more F.d) p.last.le
  simp only [mul_add,mul_one,sum_add_distrib] at c last
  unfold Form.value Form.trial Form.slope
  linarith

theorem endpoints (p : Positive F) (s : F.slope = 2) (a : ℕ → ℤ) (i : ℕ) :
    F.value a i = a i+a (i+F.d) := by
  rw [p.split_slope] at s
  unfold Positive.mass at s
  have nn : ∀ u ∈ Positive.others F, 0 ≤ F.c u :=
    fun u hu => p.nonneg _ (Positive.member hu).2
  have n := sum_nonneg nn
  have f := p.first
  have l := p.last
  have eq := (sum_eq_zero_iff_of_nonneg nn).mp
    (show (∑ u ∈ Positive.others F, F.c u) = 0 by omega)
  rw [Form.value,p.split,show F.c 0 = 1 by omega,show F.last = 1 by omega,
    sum_eq_zero (fun u hu => by rw [eq u hu,zero_mul])]
  simp

/-- Even at slope two the second output increases by at least three,
because the second window crosses the missing integer h+2. -/
theorem stride_three (p : Positive F) (s : (Target h hh).Run a)
    (fst : F.value a 0 = (h : ℤ)+2) (hi : 0 < i) : (h : ℤ)+5 ≤ F.value a i := by
  by_cases two : F.slope = 2
  · rw [endpoints p two,back_start s,Nat.zero_add] at fst
    have eq := initial s (le_refl h)
    have d : F.d = h := s.inc.injective (by omega)
    rw [endpoints p two,d]
    have lo := s.growth i
    have t := s.inc.monotone (show h+1 ≤ i+h by omega)
    have e := first_jump s
    omega
  have := stride p s.inc hi
  have := p.large
  omega

theorem identify (p : Positive F) (s : (Target 2 (by decide)).Run a)
    (fst : F.value a 0 = 4) : Partners F := by
  have high := p.above s.pos 0 (s.pos (0+F.d))
  change a (0+F.d) < F.value a 0 at high
  have lo := s.growth (0+F.d)
  have w := p.wide
  have f := p.first
  have l := p.last
  have a0 := back_start s
  have a1 : a 1 = 2 := by simpa using initial s (i := 1) (by omega)
  have a2 : a 2 = 3 := by simpa using initial s (i := 2) (by omega)
  rcases (show F.d = 1 ∨ F.d = 2 by omega) with d|d
  · simp [Form.value,Form.trial,d,a0,a1] at fst
    exact Or.inl ⟨d,by omega,by omega⟩
  have := p.nonneg 1 (by omega)
  simp [Form.value,Form.trial,d,sum_range_succ,a0,a1,a2] at fst
  exact Or.inr ⟨d,by omega,by omega,by omega⟩

theorem pair_output (p : Partners F) (a : ℕ → ℤ) (j : ℕ) :
    (F.d = 1 ∧ F.value a j = 2*a j+a (j+1)) ∨
    (F.d = 2 ∧ F.value a j = a j+a (j+2)) := by
  rcases p with ⟨d,f,l⟩|⟨d,f,z,l⟩
  · exact Or.inl ⟨d,by simp [Form.value,Form.trial,d,f,l]⟩
  exact Or.inr ⟨d,by simp [Form.value,Form.trial,d,f,z,l,sum_range_succ]⟩

end Greedy.Coincidence
