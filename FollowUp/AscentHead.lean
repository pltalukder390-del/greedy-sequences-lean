module

public import FollowUp.AscentVisits

/-!
# The first forbidden sum and the two earliest phases
-/

@[expose] public section
set_option autoImplicit false
namespace Greedy.Stair
open Finset

variable {s d h i r t : ℕ} {a b : ℕ → ℕ}

theorem two_weight (l : r < s) (m : t < s) (ne : t ≠ r) (b : ℕ → ℕ) :
    b r+b t ≤ weight s b := by
  have h : ({r,t} : Finset ℕ) ⊆ range s := by
    intro j v
    simp only [mem_insert,mem_singleton] at v
    exact mem_range.mpr (by omega)
  simpa [weight,Ne.symm ne] using sum_le_sum_of_subset (f := b) h

theorem critical_upper (sz : 2 ≤ s) (d : ℕ) : critical s d ≤ 2*d+2 := by
  have h := Nat.mul_le_mul_right d (show s ≤ 2*(s-1) by omega)
  have v : s*d ≤ (s-1)*(2*d) := h.trans_eq (by ring)
  exact Nat.add_le_add_right (Nat.div_le_of_le_mul v) 2

theorem Run.first_index (p : Run s d h b a) (o : a 0 = h) (pos : 0 < h) :
    ∃ I, weight s b+(s-2) ≤ I ∧ holes s b a 0 = h+I+1 ∧ Block a 0 I := by
  have lo := p.start_lower
  rw [o] at lo
  have sz := p.size
  have v := Nat.le_mul_of_pos_right (s-1) pos
  rw [Nat.sub_mul,one_mul] at v
  let I := holes s b a 0-h-1
  exact ⟨I,by unfold I; omega,by unfold I; omega,p.initial o _ (by unfold I; omega)⟩

theorem other_min (sz : 2 ≤ s) (r : ℕ) (f : ℕ → ℕ) :
    ∃ t < s, t ≠ r ∧ ∀ v < s, v ≠ r → f t ≤ f v := by
  have exist : ((range s).erase r).Nonempty := by
    refine ⟨if r=0 then 1 else 0,mem_erase.mpr ⟨?_,mem_range.mpr ?_⟩⟩ <;> split <;> omega
  obtain ⟨t,l,lo⟩ := exists_min_image _ f exist
  have u := mem_erase.mp l
  exact ⟨t,mem_range.mp u.2,u.1,fun v m n => lo v (mem_erase.mpr ⟨n,mem_range.mpr m⟩)⟩

end Greedy.Stair
