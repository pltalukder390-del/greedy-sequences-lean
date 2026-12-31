module

public import FollowUp.ShortGaps
public import Conjectures.Positive.Theorem

/-!
# The sequence of positive integers not divisible by three

Throughout this directory index zero denotes the first term. We use
the simultaneous definition, in which each rule starts at its own
length. This matters when one of the two windows is much longer.
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Thirds
open ShortGaps Several Finset

def seq (i : ℕ) : ℤ := (3*(i:ℤ)+2)/2

theorem formula (j : ℕ) : seq (2*j) = 3*(j:ℤ)+1 ∧ seq (2*j+1) = 3*(j:ℤ)+2 := by
  unfold seq
  omega

theorem occurs (x : ℤ) : Occurs seq x ↔ 0 < x ∧ ¬ 3 ∣ x := by
  constructor
  · rintro ⟨i,rfl⟩
    unfold seq
    omega
  intro hx
  exact ⟨(2*(x/3)+(x%3-1)).toNat,by unfold seq; omega⟩

theorem base : S.Run seq := by
  have p : Positive S := ⟨Nat.zero_lt_one,by decide,by decide,fun _ _ => Int.natCast_nonneg _⟩
  have e : S.compute = seq := funext (Positive.ones_formula ⟨rfl,rfl,rfl⟩ p.survives)
  exact e ▸ p.survives

theorem shift (F : Form) (j t : ℕ) :
    F.value seq (j+2*t) = F.value seq j + F.slope*(3*(t:ℤ)) := by
  apply Form.translate_value
  intro i _
  unfold seq
  omega

def Safe (F : Form) (j : ℕ) := F.value seq j ≤ 0 ∨ 3 ∣ F.value seq j

theorem concurrent {F : Form} (hd : 0 < F.d) :
    Run S F seq ↔ ∀ j, Safe F j := by
  constructor
  · intro h j
    have no : ¬ Occurs seq (F.value seq j) := by
      rintro ⟨i,e⟩
      exact h.swap.avoids hd j i e.symm
    rw [occurs] at no
    unfold Safe
    omega
  intro safe
  have avoid (k i : ℕ) : F.value seq k ≠ seq i := by
    intro eq
    have s := safe k
    unfold Safe at s
    rw [eq] at s
    have := (occurs (seq i)).mp ⟨i,rfl⟩
    omega
  apply (inherit_iff (F := S) rfl base).mpr
  intro i k e
  rw [← e]
  exact ⟨fun j _ => avoid j _,avoid k _,fun j _ => avoid k j⟩

def sign (i : ℕ) : ℤ := if i%2 = 0 then 1 else -1

def alternating (F : Form) : ℤ :=
  (∑ i ∈ range F.d, F.c i*sign i)+F.last*sign F.d

theorem residue (F : Form) : 3 ∣ F.value seq 0 - alternating F := by
  unfold Form.value Form.trial alternating
  simp only [zero_add,add_sub_add_comm,← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro i _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    unfold seq sign
    split <;> omega
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  unfold seq sign
  split <;> omega

theorem opposite (F : Form) : 3 ∣ F.value seq 0 + F.value seq 1 := by
  unfold Form.value Form.trial
  rw [add_add_add_comm,← sum_add_distrib]
  apply dvd_add
  · apply dvd_sum
    intro i _
    rw [← mul_add]
    apply dvd_mul_of_dvd_right
    exact ⟨(i:ℤ)+1,by unfold seq; omega⟩
  rw [← mul_add]
  apply dvd_mul_of_dvd_right
  exact ⟨(F.d:ℤ)+1,by unfold seq; omega⟩

end Greedy.Thirds
