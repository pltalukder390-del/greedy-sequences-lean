module

public import Conjectures.Progressions.Many
public import Conjectures.Progressions.Two

/-!
# The two exact maxima for arbitrary spacing

If P is the sum of the occupied offsets, the largest output bias is
P-1, attained at index 1. The largest index bias is floor((P+s-2)/s),
attained at the book's index P+s-1, immediately before the first hole.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.AP.Shape

def sigma (P : Shape) (a : ℕ → ℤ) (n : ℕ) : ℤ := n - (P.s : ℤ)*eta a n

/-- The deviation at the book's positive index n, extended by zero at n = 0. -/
def delta (P : Shape) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => P.sigma a n / (P.s : ℤ)

def cap (P : Shape) : ℤ := P.moment + P.s - 2

variable {P : Shape} {a : ℕ → ℤ}

theorem two_moment (hs : P.s = 2) : P.moment = (P.d : ℤ) := by
  simp [moment,hs,sum_range_succ]

theorem cap_pos (P : Shape) : 0 < P.cap := by
  have hd := P.hd
  have hs := P.hs
  unfold cap
  by_cases ht : P.s = 2
  · rw [two_moment ht]
    omega
  · have := moment_ge (show 3 ≤ P.s by omega)
    omega

theorem sharp_deviation (h : P.form.Run a) (k : ℕ) :
    0 ≤ P.deviation a k ∧ P.deviation a k ≤ P.moment-1 := by
  have hs := P.hs
  have hd := P.hd
  by_cases he : P.s = 2
  · obtain ⟨hl,hu⟩ := two_deviation he h k
    rw [two_moment he]
    omega
  · obtain ⟨hl,hu⟩ := many_deviation (show 3 ≤ P.s by omega) h k
    have := mul_nonneg (show 0 ≤ (P.s : ℤ)-1 by omega)
      (show 0 ≤ (P.d : ℤ)-1 by omega)
    omega

theorem sharp_sigma (h : P.form.Run a) (n : ℕ) :
    0 ≤ P.sigma a n ∧ P.sigma a n ≤ P.cap := by
  have eq (i : ℕ) : P.rank a i = (P.s : ℤ)*((i : ℤ)+1)+P.deviation a i := by
    rw [rank,deviation]; ring
  unfold sigma cap
  constructor
  · by_cases he : eta a n = 0
    · rw [he,Nat.cast_zero,mul_zero]; omega
    have hl := (inverse h n (eta a n-1)).mp (by omega)
    rw [eq,Nat.cast_sub (by omega : 1 ≤ eta a n), Nat.cast_one, sub_add_cancel] at hl
    have := (sharp_deviation h (eta a n-1)).1
    omega
  · have hu : (n : ℤ) < P.rank a (eta a n) := by
      have := inverse h n (eta a n)
      omega
    rw [eq, mul_add,mul_one] at hu
    have := (sharp_deviation h (eta a n)).2
    omega

theorem sharp_delta (h : P.form.Run a) (n : ℕ) :
    0 ≤ P.delta a n ∧ P.delta a n ≤ P.cap / (P.s : ℤ) := by
  have hpos : 0 < (P.s : ℤ) := by have := P.hs; omega
  cases n with
  | zero => exact ⟨le_rfl, Int.ediv_nonneg P.cap_pos.le hpos.le⟩
  | succ n =>
    obtain ⟨hl, hu⟩ := sharp_sigma h n
    exact ⟨Int.ediv_nonneg hl hpos.le, Int.ediv_le_ediv hpos hu⟩

theorem maxima (h : P.form.Run a) :
    P.deviation a 0 = P.moment-1 ∧
    P.delta a (P.cap.toNat+1) = P.cap / (P.s : ℤ) := by
  constructor
  · have := (sharp_deviation h 0).2
    rw [lambda_eq h] at *
    have hz : 0 ≤ ∑ j ∈ range P.s, (eta a (0+j*P.d) : ℤ) :=
      sum_nonneg fun _ _ => Int.natCast_nonneg _
    omega
  · have hn := Int.toNat_of_nonneg P.cap_pos.le
    rw [delta,sigma,eta_before h (by rw [hn,cap]; omega),
      Nat.cast_zero,mul_zero,sub_zero,hn]

theorem two_delta (hs : P.s = 2) (h : P.form.Run a) (n : ℕ) :
    0 ≤ P.delta a n ∧ P.delta a n ≤ (P.d : ℤ)/2 := by
  have hp : P.cap = (P.d : ℤ) := by rw [cap,two_moment hs,hs]; omega
  simpa only [hp, hs, Nat.cast_ofNat] using sharp_delta h n

end Greedy.AP.Shape
