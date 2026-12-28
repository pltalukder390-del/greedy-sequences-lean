module

public import Conjectures.Positive.Backward

/-!
# A missing predecessor forces dominance by the first coefficient

If a pure shift of h terms has span q, the previous hole before
f(0)+S*q cannot be greater than S*q. But it is at least
S*q - c(0) + (sum of the other coefficients) + (d-1)*last.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace Greedy.Positive
open Trap

variable {F : Form} {a : ℕ → ℤ} {h : ℕ} {q : ℤ}

theorem before (p : Positive F) (run : F.Run a) (hh : 0 < h)
    (s : Shift a 0 h q) (hq : 0 < q) :
    F.value a (h-1) ≤ F.slope*q := by
  by_contra! large
  have first := s.outputs F 0 le_rfl
  rw [zero_add] at first
  let x := F.value a (h-1)-F.slope*q
  have hx : a 0 ≤ x := by rw [p.first_term run]; unfold x; omega
  obtain ⟨i,hi⟩ := (p.shifted_holes run s hq hx).mpr ⟨h-1,by unfold x; omega⟩
  have high := p.ordered run (show h-1 < h by omega)
  have low := (p.ordered run).monotone (Nat.zero_le i)
  unfold x at hi
  omega

theorem dominates (p : Positive F) (run : F.Run a) (hh : 0 < h)
    (s : Shift a 0 h q) (hq : 0 < q) :
    mass F + ((F.d:ℤ)-1)*F.last ≤ F.c 0 := by
  have cross (i : ℕ) (hi : 0 < i) : q+i ≤ a (h-1+i) := by
    rw [show h-1+i = i-1+h by omega,s _ (Nat.zero_le _)]
    have := run.growth (i-1)
    omega
  have init := s 0 le_rfl
  rw [zero_add,p.first_term run] at init
  have gap := p.gap run (h-1)
  rw [Nat.sub_add_cancel hh] at gap
  have first := mul_le_mul_of_nonneg_left (show q-1 ≤ a (h-1) by omega) p.first.le
  have last := mul_le_mul_of_nonneg_left (cross F.d p.wide) p.last.le
  have rest : (∑ i ∈ others F, F.c i)*(q+1) ≤ ∑ i ∈ others F, F.c i*a (h-1+i) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,lt⟩ := member hi
    exact mul_le_mul_of_nonneg_left (by have := cross i lo; omega) (p.nonneg i lt)
  have le := p.before run hh s hq
  unfold Form.value at le
  rw [p.split,p.split_slope,mass] at le
  unfold mass
  linarith

theorem mass_bound (p : Positive F) (run : F.Run a) (hh : 0 < h)
    (s : Shift a 0 h q) (hq : 0 < q) :
    mass F < F.c 0 ∨ (F.d = 1 ∧ F.c 0 = F.last) := by
  have main := p.dominates run hh s hq
  have wd := p.wide
  have lt := p.last
  by_cases one : F.d = 1
  · have eq : mass F = F.last := by simp [mass,others,one]
    rw [one,eq] at main
    omega
  have := mul_pos (show 0 < (F.d:ℤ)-1 by omega) lt
  omega

def gapAt (a : ℕ → ℤ) (i : ℕ) := a (i+1)-a i

theorem gap_bounds (p : Positive F) (run : F.Run a) (i : ℕ) :
    1 ≤ gapAt a i ∧ gapAt a i ≤ 2 :=
  ⟨by unfold gapAt; have := run.inc (show i < i+1 by omega); omega,p.gap run i⟩

theorem gap_value (F : Form) (a : ℕ → ℤ) (i : ℕ) :
    gapAt (F.value a) i = F.value (gapAt a) i := by
  simp only [gapAt,Form.value,Form.trial,mul_sub,sum_sub_distrib]
  have eq (j : ℕ) : i+1+j = i+j+1 := by omega
  simp only [eq]
  ring

private theorem dominant_le (p : Positive F) (run : F.Run a)
    (dom : mass F < F.c 0) {i j : ℕ} (eq : gapAt (F.value a) i = gapAt (F.value a) j) :
    gapAt a i ≤ gapAt a j := by
  by_contra! gt
  have first := mul_le_mul_of_nonneg_left (show gapAt a j+1 ≤ gapAt a i by omega) p.first.le
  have diff (t : ℕ) : gapAt a (j+t) ≤ gapAt a (i+t)+1 := by
    have := p.gap_bounds run (j+t)
    have := p.gap_bounds run (i+t)
    omega
  have endTerm := mul_le_mul_of_nonneg_left (diff F.d) p.last.le
  have rest := sum_le_sum (s := others F) fun t ht =>
    mul_le_mul_of_nonneg_left (diff t) (p.nonneg _ (member ht).2)
  simp only [mul_add,mul_one,sum_add_distrib] at rest
  rw [gap_value,gap_value,Form.value,Form.value,p.split,p.split] at eq
  unfold mass at dom
  linarith

theorem dominant_equal (p : Positive F) (run : F.Run a)
    (dom : mass F < F.c 0) {i j : ℕ} (eq : gapAt (F.value a) i = gapAt (F.value a) j) :
    gapAt a i = gapAt a j :=
  le_antisymm (p.dominant_le run dom eq) (p.dominant_le run dom eq.symm)

end Greedy.Positive
