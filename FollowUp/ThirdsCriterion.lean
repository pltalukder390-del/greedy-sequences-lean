module

public import FollowUp.Thirds

/-!
# All additional rules preserving the modulo-three sequence

For a positive coefficient sum the alternating sum criterion is
necessary and sufficient, even when individual coefficients are negative.
For a nonpositive sum, only the first two output values need testing.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open ShortGaps Several

variable {F : Form} {a : ℕ → ℤ}

theorem step_dvd (F : Form) (t : ℕ) : 3 ∣ F.slope*(3*(t:ℤ)) :=
  ⟨F.slope*t,by ring⟩

theorem all_dvd (e : 3 ∣ alternating F) (j : ℕ) : 3 ∣ F.value seq j := by
  have z := residue F
  have o := opposite F
  have low : 3 ∣ F.value seq (j%2) := by
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h <;> rw [h] <;> omega
  have u := dvd_add low (step_dvd F (j/2))
  rw [← shift,Nat.mod_add_div] at u
  exact u

theorem positive_iff (hd : 0 < F.d) (pos : 0 < F.slope) :
    Run S F seq ↔ 3 ∣ alternating F := by
  rw [concurrent hd]
  refine ⟨?_,fun e j => Or.inr (all_dvd e j)⟩
  intro h
  let t := (1-F.value seq 0).toNat
  have lim : 1-F.value seq 0 ≤ (t:ℤ) := by unfold t; omega
  have big := mul_le_mul_of_nonneg_right (show 1 ≤ F.slope by omega)
    (show 0 ≤ 3*(t:ℤ) by positivity)
  have u := h (0+2*t)
  unfold Safe at u
  rw [shift] at u
  have := step_dvd F t
  have := residue F
  omega

theorem nonpositive_iff (hd : 0 < F.d) (down : F.slope ≤ 0) :
    Run S F seq ↔ Safe F 0 ∧ Safe F 1 := by
  rw [concurrent hd]
  refine ⟨fun h => ⟨h 0,h 1⟩,?_⟩
  rintro ⟨l,r⟩ j
  have u : Safe F (j%2) := by
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with e|e
    · rwa [e]
    rwa [e]
  have dec := mul_nonpos_of_nonpos_of_nonneg down (show 0 ≤ 3*(↑(j/2:ℕ):ℤ) by positivity)
  have next : Safe F (j%2+2*(j/2)) := by
    unfold Safe at u ⊢
    rw [shift]
    have := step_dvd F (j/2)
    omega
  rwa [Nat.mod_add_div] at next

theorem equal_iff (h : Run S F a) (hd : 0 < F.d) (pos : 0 < F.slope) :
    a=seq ↔ 3 ∣ alternating F := by
  rw [← positive_iff hd pos]
  exact ⟨fun e => e ▸ h,h.unique⟩

theorem retain (hd : 0 < F.d) (pos : 0 < F.slope) (cond : 3 ∣ alternating F) :
    (∃! a, Run S F a) ∧ ∀ a, Run S F a → ∀ x : ℤ, Occurs a x ↔ 0 < x ∧ ¬ 3 ∣ x := by
  have v := (positive_iff hd pos).mpr cond
  refine ⟨⟨seq,v,fun _ h => h.unique v⟩,?_⟩
  intro a h x
  rw [h.unique v,occurs]

end Greedy.Thirds
