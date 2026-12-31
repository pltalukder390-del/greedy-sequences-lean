module

public import FollowUp.LocalStates

/-!
# Distances between a window output and each scaled input

The first and last positive coefficients each contribute a full copy
of their endpoint. This improves the common radius by a factor of two.
The weaker bound allows an initial zero coefficient.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.LocalFactors
open Finset Several

variable {F : Form} {a : ℕ → ℤ} {R : ℕ}

def Controlled (F : Form) (a : ℕ → ℤ) (R : ℕ) : Prop :=
  ∀ i j : ℕ, j ≤ F.d →
    |F.value a i - F.slope*a (i+j)| ≤ (F.slope-1)*(R:ℤ)

theorem extremes (f : Rule F) (inc : StrictMono a) (i : ℕ) :
    F.slope*a i ≤ F.value a i ∧ F.value a i ≤ F.slope*a (i+F.d) := by
  have lo := sum_le_sum (s := range F.d) fun j hj =>
    mul_le_mul_of_nonneg_left (inc.monotone (show i ≤ i+j by omega))
      (f.nonnegative j (mem_range.mp hj))
  have hi := sum_le_sum (s := range F.d) fun j hj =>
    mul_le_mul_of_nonneg_left (inc.monotone (show i+j ≤ i+F.d by have := mem_range.mp hj; omega))
      (f.nonnegative j (mem_range.mp hj))
  have last := mul_le_mul_of_nonneg_left (inc.monotone (show i ≤ i+F.d by omega)) f.last.le
  unfold Form.value Form.trial Form.slope
  rw [add_mul,add_mul,sum_mul,sum_mul]
  exact ⟨add_le_add lo last, add_le_add_left hi _⟩

theorem endpoints (f : Rule F) (first : 0 < F.c 0) (inc : StrictMono a) (i : ℕ) :
    (F.slope-1)*a i+a (i+F.d) ≤ F.value a i ∧
    F.value a i ≤ (F.slope-1)*a (i+F.d)+a i := by
  have le := inc.monotone (show i ≤ i+F.d by omega)
  have lo := sum_le_sum (s := range F.d) fun j hj =>
    mul_le_mul_of_nonneg_left (inc.monotone (show i ≤ i+j by omega))
      (f.nonnegative j (mem_range.mp hj))
  rw [← sum_mul] at lo
  have last := mul_nonneg (show 0 ≤ F.last-1 by have := f.last; omega) (sub_nonneg.mpr le)
  have one := mul_nonneg (show 0 ≤ F.c 0-1 by omega) (sub_nonneg.mpr le)
  have hi := sum_le_sum (s := (range F.d).erase 0) fun j hj =>
    mul_le_mul_of_nonneg_left
      (inc.monotone (show i+j ≤ i+F.d by have := mem_range.mp (mem_of_mem_erase hj); omega))
      (f.nonnegative j (mem_range.mp (mem_of_mem_erase hj)))
  rw [← sum_mul] at hi
  unfold Form.value Form.trial Form.slope
  constructor
  · linarith only [lo,last]
  have z : 0 ∈ range F.d := mem_range.mpr f.wide
  rw [← sum_erase_add _ (fun j => F.c j * a (i+j)) z,← sum_erase_add _ F.c z,Nat.add_zero]
  linarith only [hi,one]

theorem narrow (f : Rule F) (first : 0 < F.c 0) (inc : StrictMono a)
    (bound : ∀ i, a (i+F.d)-a i ≤ R) : Controlled F a R := by
  intro i j hj
  obtain ⟨l,r⟩ := endpoints f first inc i
  have lo := mul_le_mul_of_nonneg_left (inc.monotone (show i ≤ i+j by omega))
    (show 0 ≤ F.slope by have := f.large; omega)
  have hi := mul_le_mul_of_nonneg_left (inc.monotone (show i+j ≤ i+F.d by omega))
    (show 0 ≤ F.slope by have := f.large; omega)
  have width := mul_le_mul_of_nonneg_left (bound i)
    (show 0 ≤ F.slope-1 by have := f.large; omega)
  apply abs_le.mpr
  constructor
  · linarith only [hi,l,width]
  linarith only [lo,r,width]

theorem wide (f : Rule F) (inc : StrictMono a)
    (bound : ∀ i, 2*(a (i+F.d)-a i) ≤ R) : Controlled F a R := by
  intro i j hj
  obtain ⟨l,r⟩ := extremes f inc i
  have lo := mul_le_mul_of_nonneg_left (inc.monotone (show i ≤ i+j by omega))
    (show 0 ≤ F.slope by have := f.large; omega)
  have hi := mul_le_mul_of_nonneg_left (inc.monotone (show i+j ≤ i+F.d by omega))
    (show 0 ≤ F.slope by have := f.large; omega)
  have width := mul_le_mul_of_nonneg_left (bound i)
    (show 0 ≤ F.slope-1 by have := f.large; omega)
  have extra := mul_nonneg (show 0 ≤ F.slope-2 by have := f.large; omega)
    (sub_nonneg.mpr (inc.monotone (show i ≤ i+F.d by omega)))
  apply abs_le.mpr
  constructor
  · linarith only [hi,l,width,extra]
  linarith only [lo,r,width,extra]

end Greedy.LocalFactors
