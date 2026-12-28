module

public import Conjectures.Unit.Residue

/-!
# Future obstacles at slope one

For an old output still to be used, its window must reach the current
point even though its starting point is in the past. Pack short spans
by their starting term, long spans by the sum of the first d terms.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace Greedy.Form

def unitWidth (F : Form) : ℤ := 2*F.tolerance+1

def unitThreshold (F : Form) : ℤ :=
  2*F.unitWidth*(F.cost*(F.d : ℤ)^2+1)

def unitGap (F : Form) : ℤ :=
  2*F.unitWidth*(F.cost*F.unitThreshold+5)

def active (F : Form) (a : ℕ → ℤ) (k : ℕ) (p : ℤ) : Finset ℕ :=
  (range k).filter (fun i => p < F.value a i)

theorem unitWidth_pos (F : Form) : 0 < F.unitWidth := by
  have := F.tolerance_nonneg
  unfold unitWidth
  omega

theorem unitThreshold_pos (F : Form) : 0 < F.unitThreshold := by
  have := F.unitWidth_pos
  have := F.cost_nonneg
  unfold unitThreshold
  positivity

theorem unitGap_pos (F : Form) : 0 < F.unitGap := by
  have := F.unitWidth_pos
  have := F.unitThreshold_pos
  have := F.cost_nonneg
  unfold unitGap
  positivity

variable {F : Form} {a : ℕ → ℤ} {n k : ℕ}

/-- Only old outputs greater than the current term can be used by (R1).
There are fewer of them than blocks in the trial interval, even after
reserving room for a fixed point and for the two end margins. -/
theorem active_bound (h : F.Run a) (hs : F.slope = 1)
    (hk : k+F.d = n+1) (past : ∀ i < n, a (i+1)-a i ≤ F.unitGap) :
    ((F.active a k (a n)).card : ℤ) + 1 ≤ 2*(F.cost*F.unitThreshold+5)-2 := by
  let I := F.active a k (a n)
  let R := F.unitThreshold
  let G := F.unitGap
  let C := F.cost
  let d := (F.d : ℤ)
  let W := F.unitWidth
  let short := fun i => a (i+F.d)-a i ≤ R
  have hc : 0 ≤ C := F.cost_nonneg
  have hr : 0 < R := F.unitThreshold_pos
  have hg : 0 < G := F.unitGap_pos
  have hd : 0 ≤ d := Int.natCast_nonneg _
  have hw : 0 < W := F.unitWidth_pos
  have props (i : ℕ) (hi : i ∈ I) :
      i+F.d ≤ n ∧ a n < a i+C*(a (i+F.d)-a i) := by
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
    have ht := mem_range.mp hi₁
    have he := (abs_le.mp (value_error (F := F) h.inc i)).2
    rw [hs,one_mul] at he
    exact ⟨by omega,by unfold C; omega⟩
  have hu (i : ℕ) (hi : i ∈ I) : a i ≤ a n :=
    h.inc.monotone (by have := (props i hi).1; omega)
  have small : ((I.filter short).card : ℤ)-1 ≤ C*R := by
    rw [← mul_one (((I.filter short).card : ℤ)-1)]
    apply packing _ a _ _ (by decide) (by positivity)
    · intro i _ j _ hij
      have := h.inc hij
      omega
    · intro i hi j hj
      obtain ⟨hi,hs'⟩ := mem_filter.mp hi
      have := hu j (mem_filter.mp hj).1
      have := (props i hi).2
      have := mul_le_mul_of_nonneg_left (show a (i+F.d)-a i ≤ R from hs') hc
      omega
  have big : (((I.filter (fun i => ¬ short i)).card : ℤ)-1)*R ≤ C*d^2*G := by
    apply packing _ (potential F.d a) _ _ hr.le (by positivity)
    · intro i hi j _ hij
      have hx : ¬a (i+F.d)-a i ≤ R := (mem_filter.mp hi).2
      have hy := potential_mono h.inc F.d (show i+1 ≤ j by omega)
      have hz := potential_step F.d a i
      omega
    · intro i hi j hj
      have h1 := props i (mem_filter.mp hi).1
      have h2 := props j (mem_filter.mp hj).1
      have ht : a (i+F.d)-a i ≤ d*G :=
        rise (p := a) (x := i) (B := G) F.d (fun r _ hr' => past r (by omega))
      have hb := mul_le_mul_of_nonneg_left ht hc
      have hsum : (∑ l ∈ range F.d, (a (j+l)-a (i+l))) ≤
          ∑ _l ∈ range F.d, C*(d*G) := by
        refine sum_le_sum (fun l hl => ?_)
        have := mem_range.mp hl
        have := h.inc.monotone (show j+l ≤ n by omega)
        have := h.inc.monotone (show i ≤ i+l by omega)
        omega
      rw [sum_const,card_range,Int.nsmul_eq_mul] at hsum
      unfold potential
      rw [← sum_sub_distrib]
      exact hsum.trans (by unfold d; exact le_of_eq (by ring))
  have eqR : R = 2*W*(C*d^2+1) := rfl
  have eqG : G = 2*W*(C*R+5) := rfl
  have hbig : ((I.filter (fun i => ¬ short i)).card : ℤ)-1 ≤ C*R+5 := by
    apply le_of_mul_le_mul_right _ hr
    refine big.trans ?_
    rw [eqG]
    have hpos : 0 ≤ 2*W*(C*R+5) := by positivity
    calc
      _ ≤ (C*d^2+1)*(2*W*(C*R+5)) := mul_le_mul_of_nonneg_right (by omega) hpos
      _ = (C*R+5)*R := by rw [eqR]; ring
  have := card_filter_add_card_filter_not (s := I) short
  change (I.card : ℤ) + 1 ≤ 2*(C*R+5)-2
  omega

end Greedy.Form
